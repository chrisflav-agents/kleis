import Kleis.Model.Request
import Kleis.Util.Base64
import Kleis.WebAuthn.Assertion
import Kleis.WebAuthn.Registration

/-!
# What a tap approves

A grant's `approve if` holds a request until a person says yes to it, and the yes is a
WebAuthn assertion — a tap on a hardware key — whose challenge is computed from the request.
This module is that binding, and nothing else: which bytes a request is, the challenge an
approval or a denial of them signs, and the evidence a verified assertion leaves behind.

## The bytes

`canonical` writes a request as one unambiguous byte string: a domain tag, then every part of
the request that is sent upstream — method, scheme, host, port, the origin-form target, every
header in order, and the whole body — each prefixed by its length, so that no two requests
write the same bytes.  `digest` is its SHA-256.  What the page shows is rendered from the same
stored request, and what is sent after the tap is the request whose digest is checked against
the one the tap signed (`Policy.PendingRequest.release`).

## The challenge

`SHA-256("kleis approval v1" ‖ action ‖ id ‖ digest)`, written with the same length prefixes.
The approval id makes a challenge unique to one held request, so an assertion cannot be
replayed for another one with the same bytes (a second identical mail); the action keeps a
denial from being replayed as an approval; and the digest is what makes the tap about these
bytes.  An assertion over request A therefore does not verify as an approval of request B:
B's digest gives another challenge, and the authenticator signed A's.

## The evidence

`Confirmed` has a private constructor, and `confirm` — which runs every check of
`WebAuthn.verifyAssertion` against a registered key — is the only thing that makes one.  The
authorizer's `PendingRequest.release` takes a `Confirmed`, so forwarding a held request without
a verified tap over its digest is, like forwarding a request without a decision, a program that
does not compile.
-/

namespace Kleis
namespace Approval

open LeanBiscuit

/-- A number as eight big-endian bytes. -/
def u64be (n : Nat) : Bytes :=
  ⟨(List.range 8).reverse.map (fun k => UInt8.ofNat ((n >>> (8 * k)) % 256)) |>.toArray⟩

/-- A length-prefixed field. -/
def field (b : Bytes) : Bytes := u64be b.size ++ b

/-- A length-prefixed string. -/
def fieldStr (s : String) : Bytes := field (Bytes.ofString s)

/-- The bytes of a request, as a held request is identified by them.

The body is the whole body: a request is only held once all of it has been read
(`Proxy.readRest`), and `bodyComplete` is written too, so that a prefix could never be mistaken
for the request it began. -/
def canonical (r : Model.Request) : Bytes := Id.run do
  let mut out := fieldStr "kleis held request v1"
  out := out ++ fieldStr r.method ++ fieldStr r.scheme ++ fieldStr r.host
    ++ fieldStr (toString r.port) ++ fieldStr r.originTarget
  out := out ++ u64be r.headers.size
  for (name, value) in r.headers do
    out := out ++ fieldStr name ++ fieldStr value
  out := out ++ field r.bodyPrefix ++ ByteArray.mk #[if r.bodyComplete then 1 else 0]
  return out

/-- The SHA-256 of `canonical`. -/
def digest (r : Model.Request) : Bytes := Sha256.hash (canonical r)

/-- What a tap says about a held request. -/
inductive Action where
  /-- Send it. -/
  | approve
  /-- Do not. -/
  | deny
  deriving BEq, Repr, Inhabited

/-- The action's name, as the page posts it and the audit log records it. -/
def Action.name : Action → String
  | .approve => "approve"
  | .deny => "deny"

/-- Read an action's name. -/
def Action.ofName? : String → Option Action
  | "approve" => some .approve
  | "deny" => some .deny
  | _ => none

/-- The WebAuthn challenge for an action on a held request: the approval id, the action and
the request's digest, under a domain tag. -/
def challenge (id : String) (action : Action) (requestDigest : Bytes) : Bytes :=
  Sha256.hash (fieldStr "kleis approval v1" ++ fieldStr action.name ++ fieldStr id
    ++ field requestDigest)

/-- The WebAuthn challenge for an enrolment: the enrolment code, under a domain tag.  The code
is single-use and secret, so the challenge is too. -/
def enrolChallenge (code : String) : Bytes :=
  Sha256.hash (fieldStr "kleis enrol v1" ++ fieldStr code)

/-- A key registered to approve held requests. -/
structure Approver where
  /-- Who it is, as the operator named the key when enrolling it: what the audit log records
  as having approved or denied. -/
  name : String
  /-- The WebAuthn credential id. -/
  credentialId : Bytes
  /-- Its public key. -/
  publicKey : WebAuthn.PublicKey
  /-- The signature counter last seen. -/
  signCount : UInt32
  /-- Whether it was backup-eligible when registered. -/
  backupEligible : Bool
  /-- The user handle it was created with. -/
  userHandle : Bytes
  /-- When it was enrolled, seconds since the epoch. -/
  created : Nat
  deriving Inhabited

/-- The credential id, hex, for logs and listings. -/
def Approver.idHex (a : Approver) : String := Bytes.toHex a.credentialId

/-- The form `WebAuthn.verifyAssertion` takes. -/
def Approver.toStored (a : Approver) : WebAuthn.StoredCredential :=
  { id := a.credentialId, userHandle := a.userHandle, publicKey := a.publicKey
    signCount := a.signCount, backupEligible := a.backupEligible }

/-- Write an approver as JSON. -/
def Approver.toJson (a : Approver) : Json :=
  .obj [("name", .str a.name),
        ("credential_id", .str (Base64.encodeUrl a.credentialId)),
        ("algorithm", .str (match a.publicKey.algorithm with
          | .es256 => "es256" | .edDsa => "eddsa")),
        ("public_key", .str (Base64.encodeUrl a.publicKey.bytes)),
        ("sign_count", .num (toString a.signCount.toNat)),
        ("backup_eligible", .bool a.backupEligible),
        ("user_handle", .str (Base64.encodeUrl a.userHandle)),
        ("created", .num (toString a.created))]

/-- Read an approver back. -/
def Approver.ofJson (j : Json) : Except String Approver := do
  let some name := j.str? "name" | throw "an approver needs a `name`"
  let bytes (k : String) : Except String Bytes :=
    match j.str? k >>= Base64.decodeUrl? with
    | some b => pure b
    | none => throw s!"an approver's `{k}` is not base64url"
  let credentialId ← bytes "credential_id"
  let algorithm ← match j.str? "algorithm" with
    | some "es256" => pure WebAuthn.CoseAlgorithm.es256
    | some "eddsa" => pure .edDsa
    | _ => throw "an approver's `algorithm` is `es256` or `eddsa`"
  let key ← bytes "public_key"
  let userHandle ← bytes "user_handle"
  pure { name, credentialId, publicKey := { algorithm, bytes := key }
         signCount := ((j.int? "sign_count").getD 0).toNat.toUInt32
         backupEligible := (j.bool? "backup_eligible").getD false
         userHandle, created := ((j.int? "created").getD 0).toNat }

/-- Why an assertion was refused, in words. -/
def describeAssertionError : WebAuthn.AssertionError → String
  | .credentialMismatch => "the assertion names another key"
  | .credentialNotAllowed => "the key is not registered to approve"
  | .userHandleMissing => "the assertion carries no user handle"
  | .userHandleMismatch => "the user handle is not the key's"
  | .clientData r => s!"the client data does not read: {r}"
  | .wrongType => "the client data is not from an assertion"
  | .challengeMismatch =>
    "the assertion signs another challenge: it is for another request, another action, \
    or a request whose bytes have changed"
  | .originMismatch => "the page that asked is not this kleis's approval page"
  | .crossOrigin => "the page was framed by another origin"
  | .authenticatorData r => s!"the authenticator data does not read: {r}"
  | .rpIdHashMismatch => "the key is scoped to another relying party"
  | .userNotPresent => "the key was not touched"
  | .userNotVerified => "the key did not verify its user, and the configuration requires it"
  | .backupEligibilityChanged => "the key's backup eligibility changed since it was enrolled"
  | .badSignature => "the signature does not verify"
  | .possiblyCloned => "the key's signature counter did not increase; it may have been cloned"

/-- What a verified tap establishes: that the approver `approver`, with the key
`credentialId`, said `action` to the held request `id` whose bytes have the digest `digest`.

Only `confirm` makes one. -/
structure Confirmed where
  private mk ::
  /-- The held request. -/
  id : String
  /-- What was said. -/
  action : Action
  /-- The digest of the request the tap was over. -/
  digest : Bytes
  /-- The approver's name. -/
  approver : String
  /-- The key's credential id. -/
  credentialId : Bytes
  /-- Whether the key verified its user as well as seeing them. -/
  userVerified : Bool

/-- Verify a tap: the assertion must be from a registered key, over the challenge for `action`
on the held request `id` with digest `requestDigest`, and pass every check of
`WebAuthn.verifyAssertion` — the origin, the relying party, user presence, the signature, the
counter.

Returns the evidence and the approver with its counter moved on, to be stored. -/
def confirm (rp : WebAuthn.RelyingParty) (approvers : List Approver) (id : String)
    (action : Action) (requestDigest : Bytes) (r : WebAuthn.AssertionResponse) :
    Except String (Confirmed × Approver) := do
  let some a := approvers.find? (·.credentialId == r.credentialId)
    | throw "the key is not registered to approve"
  match WebAuthn.verifyAssertion rp (challenge id action requestDigest)
      (some (approvers.map (·.credentialId))) a.toStored r with
  | .error e => throw (describeAssertionError e)
  | .ok v =>
    pure (⟨id, action, requestDigest, a.name, v.credentialId, v.userVerified⟩,
          { a with signCount := v.signCount })

end Approval
end Kleis
