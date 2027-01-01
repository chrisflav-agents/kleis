import LeanBiscuit

/-!
# Standard base64

`LeanBiscuit.Base64` is the URL-safe alphabet, which is what biscuit tokens
use.  HTTP basic authentication and PEM want the standard alphabet with `+`,
`/` and `=` padding, so that is here.
-/

namespace Kleis
namespace Base64

open LeanBiscuit (Bytes)

/-- The standard alphabet. -/
def alphabet : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- The URL-safe alphabet: `-` and `_` for `+` and `/`. -/
private def urlAlphabet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

/-- Encode in `alphabet`'s characters, `=` padded if `pad`.  One pass, pushing onto the
output: a held request's body goes through here, and it can be megabytes. -/
private def encodeWith (alphabet : String) (pad : Bool) (b : Bytes) : String := Id.run do
  let chars := alphabet.toList.toArray
  let mut out := ""
  for i in [0:b.size:3] do
    let has1 := i + 1 < b.size
    let has2 := i + 2 < b.size
    let b0 := (b[i]!).toNat
    let b1 := if has1 then (b[i + 1]!).toNat else 0
    let b2 := if has2 then (b[i + 2]!).toNat else 0
    let n := b0 * 65536 + b1 * 256 + b2
    out := out.push chars[n / 262144]!
    out := out.push chars[(n / 4096) % 64]!
    if has1 then out := out.push chars[(n / 64) % 64]!
    else if pad then out := out.push '='
    if has2 then out := out.push chars[n % 64]!
    else if pad then out := out.push '='
  return out

/-- Encode, with `=` padding. -/
def encode (b : Bytes) : String := encodeWith alphabet true b

/-- The value of one alphabet character, given as its byte. -/
private def valueOf? (c : UInt8) : Option Nat :=
  let c := c.toNat
  if 'A'.toNat ≤ c && c ≤ 'Z'.toNat then some (c - 'A'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'z'.toNat then some (c - 'a'.toNat + 26)
  else if '0'.toNat ≤ c && c ≤ '9'.toNat then some (c - '0'.toNat + 52)
  else if c == '+'.toNat then some 62
  else if c == '/'.toNat then some 63
  else none

/-- Encode as base64url without padding, as a JSON Web Token wants. -/
def encodeUrl (b : Bytes) : String := encodeWith urlAlphabet false b

/-- Decode, tolerating missing padding and whitespace.  `=`, newlines and spaces are skipped
wherever they are; any other character outside the alphabet, or a single character left over
at the end, is refused.  One pass, pushing onto the output. -/
def decode? (s : String) : Option Bytes := Id.run do
  -- Every character of the alphabet is one byte of UTF-8, and every byte of a longer
  -- character is outside it, so reading the bytes refuses what reading characters would.
  let src := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (src.size / 4 * 3 + 3)
  -- The digits read since the last whole group, and how many.
  let mut group := 0
  let mut n := 0
  for i in [0:src.size] do
    let c := src[i]!
    if c == '='.toNat.toUInt8 || c == '\n'.toNat.toUInt8 || c == '\r'.toNat.toUInt8 ||
        c == ' '.toNat.toUInt8 then
      continue
    match valueOf? c with
    | none => return none
    | some v =>
      group := group * 64 + v
      n := n + 1
      if n == 4 then
        out := out.push (UInt8.ofNat (group / 65536))
        out := out.push (UInt8.ofNat ((group / 256) % 256))
        out := out.push (UInt8.ofNat (group % 256))
        group := 0
        n := 0
  match n with
  | 0 => return some out
  | 2 => return some (out.push (UInt8.ofNat (group / 16)))
  | 3 => return some ((out.push (UInt8.ofNat (group / 1024))).push (UInt8.ofNat ((group / 4) % 256)))
  | _ => return none

/-- Decode base64url, as WebAuthn and JSON Web Tokens write it: `-` and `_` for `+` and `/`,
padding optional. -/
def decodeUrl? (s : String) : Option Bytes :=
  if s.any (fun c => c == '+' || c == '/') then none
  else decode? (s.map fun c => if c == '-' then '+' else if c == '_' then '/' else c)

end Base64
end Kleis
