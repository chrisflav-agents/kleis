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

/-- Encode in `alphabet`'s characters, `=` padded if `pad`.  One pass, pushing bytes onto the
output: a held request's body goes through here, and it can be megabytes. -/
private def encodeWith (alphabet : String) (pad : Bool) (b : Bytes) : String := Id.run do
  let chars := alphabet.toUTF8
  let mut out := ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4)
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
    else if pad then out := out.push '='.toUInt8
    if has2 then out := out.push chars[n % 64]!
    else if pad then out := out.push '='.toUInt8
  -- The alphabet and `=` are ASCII.
  return String.fromUTF8! out

/-- Encode, with `=` padding. -/
def encode (b : Bytes) : String := encodeWith alphabet true b

/-- Encode as base64url without padding, as a JSON Web Token wants. -/
def encodeUrl (b : Bytes) : String := encodeWith urlAlphabet false b

/-- What decoding makes of each byte: its value for one of the alphabet, `skip` for `=`,
newlines and spaces, `invalid` for anything else. -/
private def skip : UInt8 := 64
private def invalid : UInt8 := 255
private def values : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 256 invalid)
  for i in [0:64] do
    t := t.set! (alphabet.toUTF8[i]!).toNat (UInt8.ofNat i)
  for c in ['=', '\n', '\r', ' '] do
    t := t.set! c.toNat skip
  return t

/-- Decode, tolerating missing padding and whitespace.  `=`, newlines and spaces are skipped
wherever they are; any other character outside the alphabet, or a single character left over
at the end, is refused.  One pass, pushing onto the output. -/
def decode? (s : String) : Option Bytes := Id.run do
  -- Every character of the alphabet is one byte of UTF-8, and every byte of a longer
  -- character is outside it, so reading the bytes refuses what reading characters would.
  let src := s.toUTF8
  let table := values
  let mut out := ByteArray.emptyWithCapacity (src.size / 4 * 3 + 3)
  -- The digits read since the last whole group, and how many.
  let mut group : UInt32 := 0
  let mut n := 0
  for i in [0:src.size] do
    let v := table[(src[i]!).toNat]!
    if v == skip then continue
    if v == invalid then return none
    group := group * 64 + v.toUInt32
    n := n + 1
    if n == 4 then
      out := out.push (group >>> 16).toUInt8
      out := out.push (group >>> 8).toUInt8
      out := out.push group.toUInt8
      group := 0
      n := 0
  match n with
  | 0 => return some out
  | 2 => return some (out.push (group >>> 4).toUInt8)
  | 3 => return some ((out.push (group >>> 10).toUInt8).push (group >>> 2).toUInt8)
  | _ => return none

/-- Decode base64url, as WebAuthn and JSON Web Tokens write it: `-` and `_` for `+` and `/`,
padding optional. -/
def decodeUrl? (s : String) : Option Bytes :=
  if s.any (fun c => c == '+' || c == '/') then none
  else decode? (s.map fun c => if c == '-' then '+' else if c == '_' then '/' else c)

end Base64
end Kleis
