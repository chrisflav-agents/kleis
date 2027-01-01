import Kleis.Util.Str
import LeanBiscuit
import Std.Data.HashSet

/-!
# JSON

A total JSON reader and writer, used for three unrelated things: request bodies
the policy layer reasons about, the daemon's control API, and the audit log.

Written here rather than taken from `Lean.Data.Json` for the same reason
`lean-biscuit` writes its own protobuf: everything the policy layer touches has
to be pure and total, and the recursion has to be bounded.  Here the bound
is the length of the source for the elements of an array or object, which are
read one after another, and `parse`'s `maxDepth` for nesting, which is what the
stack grows with.

Numbers keep their source text.  Biscuit datalog has integers and no floats, so
a number that is not an integer would have to be rounded or rejected; keeping
the text lets `toValue` map it to a string instead and lose nothing.
-/

namespace Kleis

/-- A JSON value. -/
inductive Json where
  /-- `null`. -/
  | null
  /-- `true` or `false`. -/
  | bool (value : Bool)
  /-- A number, as it was written. -/
  | num (raw : String)
  /-- A string, unescaped. -/
  | str (value : String)
  /-- An array. -/
  | arr (elements : List Json)
  /-- An object, in source order. -/
  | obj (fields : List (String × Json))
  deriving Repr, Inhabited

namespace Json

/-! ## Reading -/

/-- The parser state: the source and how far into it we are. -/
private structure P where
  /-- The source, as characters. -/
  src : Array Char
  /-- The current offset. -/
  pos : Nat

private def peek? (p : P) : Option Char :=
  if h : p.pos < p.src.size then some p.src[p.pos] else none

private def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs (p : P) : P :=
  let rec go (p : P) (fuel : Nat) : P :=
    match fuel with
    | 0 => p
    | fuel + 1 => match peek? p with
      | some c => if isWs c then go { p with pos := p.pos + 1 } fuel else p
      | none => p
  go p p.src.size

private def expect (p : P) (c : Char) : Except String P :=
  match peek? p with
  | some c' => if c' == c then .ok { p with pos := p.pos + 1 }
               else throw s!"expected `{c}` at offset {p.pos}"
  | none => throw s!"expected `{c}` but the input ended"

private def literal (p : P) (s : String) : Except String P :=
  let cs := s.toList
  let ok := cs.zipIdx.all fun (c, i) =>
    match (if h : p.pos + i < p.src.size then some p.src[p.pos + i] else none) with
    | some c' => c' == c
    | none => false
  if ok then .ok { p with pos := p.pos + cs.length }
  else throw s!"expected `{s}` at offset {p.pos}"

/-- Read four hexadecimal digits as a code unit. -/
private def hex4 (p : P) : Except String (Nat × P) := do
  let digits := (List.range 4).map fun i =>
    if h : p.pos + i < p.src.size then some p.src[p.pos + i] else none
  match digits.mapM id with
  | none => throw "truncated \\u escape"
  | some cs =>
    match Str.ofHex? (String.ofList cs) with
    | none => throw s!"malformed \\u escape at offset {p.pos}"
    | some n => pure (n, { p with pos := p.pos + 4 })

/-- Read a string body, the opening quote already consumed. -/
private def stringBody (p : P) : Except String (String × P) :=
  let rec go (p : P) (acc : String) (fuel : Nat) : Except String (String × P) :=
    match fuel with
    | 0 => throw "unterminated string"
    | fuel + 1 =>
      match peek? p with
      | none => throw "unterminated string"
      | some '"' => .ok (acc, { p with pos := p.pos + 1 })
      | some '\\' =>
        let p := { p with pos := p.pos + 1 }
        match peek? p with
        | none => throw "unterminated escape"
        | some c =>
          let p1 := { p with pos := p.pos + 1 }
          match c with
          | '"' => go p1 (acc.push '"') fuel
          | '\\' => go p1 (acc.push '\\') fuel
          | '/' => go p1 (acc.push '/') fuel
          | 'b' => go p1 (acc.push (Char.ofNat 8)) fuel
          | 'f' => go p1 (acc.push (Char.ofNat 12)) fuel
          | 'n' => go p1 (acc.push '\n') fuel
          | 'r' => go p1 (acc.push '\r') fuel
          | 't' => go p1 (acc.push '\t') fuel
          | 'u' => do
            let (hi, p2) ← hex4 p1
            -- A high surrogate is only meaningful paired with a low one; an
            -- unpaired one is replaced rather than rejected, so that a body a
            -- server would accept does not become a proxy error.
            if 0xD800 ≤ hi && hi ≤ 0xDBFF then
              match literal p2 "\\u" with
              | .error _ => go p2 (acc.push (Char.ofNat 0xFFFD)) fuel
              | .ok p3 => do
                let (lo, p4) ← hex4 p3
                if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                  let cp := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)
                  go p4 (acc.push (Char.ofNat cp)) fuel
                else go p4 ((acc.push (Char.ofNat 0xFFFD)).push (Char.ofNat 0xFFFD)) fuel
            else if 0xDC00 ≤ hi && hi ≤ 0xDFFF then go p2 (acc.push (Char.ofNat 0xFFFD)) fuel
            else go p2 (acc.push (Char.ofNat hi)) fuel
          | c => throw s!"unknown escape `\\{c}`"
      | some c =>
        if c.toNat < 0x20 then throw "a control character in a string must be escaped"
        else go { p with pos := p.pos + 1 } (acc.push c) fuel
  go p "" (p.src.size + 1)

/-- Read a number, keeping its source text. -/
private def number (p : P) : Except String (String × P) :=
  let isNum (c : Char) :=
    ('0' ≤ c && c ≤ '9') || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'
  let rec go (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if h : i < p.src.size then (if isNum p.src[i] then go (i + 1) fuel else i) else i
  let stop := go p.pos p.src.size
  if stop == p.pos then throw s!"expected a value at offset {p.pos}"
  else .ok (String.ofList ((p.src.extract p.pos stop).toList), { p with pos := stop })

mutual

/-- Read any value. `depth` is how many more arrays and objects may open inside it. -/
private def value (p : P) (fuel depth : Nat) : Except String (Json × P) := do
  match fuel with
  | 0 => throw "JSON nested too deeply"
  | fuel + 1 =>
    let p := skipWs p
    match peek? p with
    | none => throw "the input ended where a value was expected"
    | some '{' => match depth with
      | 0 => throw "JSON nested too deeply"
      | depth + 1 => object { p with pos := p.pos + 1 } fuel depth
    | some '[' => match depth with
      | 0 => throw "JSON nested too deeply"
      | depth + 1 => array { p with pos := p.pos + 1 } fuel depth
    | some '"' => do
      let (s, p) ← stringBody { p with pos := p.pos + 1 }
      pure (.str s, p)
    | some 't' => do pure (.bool true, ← literal p "true")
    | some 'f' => do pure (.bool false, ← literal p "false")
    | some 'n' => do pure (.null, ← literal p "null")
    | some _ => do
      let (n, p) ← number p
      pure (.num n, p)

/-- Read the rest of an array, the `[` already consumed. -/
private def array (p : P) (fuel depth : Nat) : Except String (Json × P) := do
  let p := skipWs p
  match peek? p with
  | some ']' => pure (.arr [], { p with pos := p.pos + 1 })
  | _ => do
    let (elems, p) ← arrayItems p fuel depth []
    pure (.arr elems, p)

/-- Read array elements separated by commas. -/
private def arrayItems (p : P) (fuel depth : Nat) (acc : List Json) :
    Except String (List Json × P) := do
  match fuel with
  | 0 => throw "JSON nested too deeply"
  | fuel + 1 =>
    let (v, p) ← value p fuel depth
    let p := skipWs p
    match peek? p with
    | some ',' => arrayItems { p with pos := p.pos + 1 } fuel depth (v :: acc)
    | some ']' => pure ((v :: acc).reverse, { p with pos := p.pos + 1 })
    | _ => throw s!"expected `,` or `]` at offset {p.pos}"

/-- Read the rest of an object, the `{` already consumed. -/
private def object (p : P) (fuel depth : Nat) : Except String (Json × P) := do
  let p := skipWs p
  match peek? p with
  | some '}' => pure (.obj [], { p with pos := p.pos + 1 })
  | _ => do
    let (fields, p) ← objectFields p fuel depth []
    pure (.obj fields, p)

/-- Read object members separated by commas. -/
private def objectFields (p : P) (fuel depth : Nat) (acc : List (String × Json)) :
    Except String (List (String × Json) × P) := do
  match fuel with
  | 0 => throw "JSON nested too deeply"
  | fuel + 1 =>
    let p := skipWs p
    let p ← expect p '"'
    let (k, p) ← stringBody p
    let p := skipWs p
    let p ← expect p ':'
    let (v, p) ← value p fuel depth
    let p := skipWs p
    match peek? p with
    | some ',' => objectFields { p with pos := p.pos + 1 } fuel depth ((k, v) :: acc)
    | some '}' => pure (((k, v) :: acc).reverse, { p with pos := p.pos + 1 })
    | _ => throw s!"expected `,` or `}}` at offset {p.pos}"

end

/-- Parse a complete JSON document, refusing one whose arrays and objects nest more than
`maxDepth` deep: the reader recurses once per level, so the bound on the stack is this and not
the length of the input. -/
def parse (s : String) (maxDepth : Nat := 256) : Except String Json := do
  let src := s.foldl (init := Array.emptyWithCapacity s.length) Array.push
  let (v, p) ← value ⟨src, 0⟩ (src.size + 1) maxDepth
  let p := skipWs p
  if p.pos < p.src.size then throw s!"trailing input at offset {p.pos}" else pure v

/-! ## Writing -/

/-- Does any object in this value name a key twice?

Parsers disagree about which of two values for one key counts — this one keeps
both and its lookups find the first, most servers keep the last — and a policy
that read one while the origin acted on the other would be deciding about a
request nobody sent.  A body that does this is not one to read at all. -/
partial def hasDuplicateKeys : Json → Bool
  | .obj fields =>
    -- A set, not `eraseDups`: that is quadratic in the keys, and an object can have as many
    -- keys as its body has room for.
    let names : Std.HashSet String := fields.foldl (fun s (k, _) => s.insert k) {}
    names.size != fields.length || fields.any (hasDuplicateKeys ·.2)
  | .arr l => l.any hasDuplicateKeys
  | _ => false

/-- Append a string, escaped for output, to `out`. -/
def escapeInto (out : String) (s : String) : String :=
  s.foldl (init := out) fun out c =>
    if c == '"' then out ++ "\\\""
    else if c == '\\' then out ++ "\\\\"
    else if c == '\n' then out ++ "\\n"
    else if c == '\r' then out ++ "\\r"
    else if c == '\t' then out ++ "\\t"
    else if c.toNat < 0x20 then
      let h := Str.toHex c.toNat
      out ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h
    else out.push c

/-- Escape a string for output. -/
def escape (s : String) : String := escapeInto "" s

/-! Rendering appends to one string as it goes rather than joining the renderings of the parts:
a join copies what it joins, so a value nested `n` deep, or the `n`th member of an object, would
be copied `n` times, and a held request's record holds a body of megabytes. -/

mutual

/-- Append the compact rendering of a value to `out`. -/
def renderInto (out : String) : Json → String
  | .null => out ++ "null"
  | .bool true => out ++ "true"
  | .bool false => out ++ "false"
  | .num n => out ++ n
  | .str s => (escapeInto (out.push '"') s).push '"'
  | .arr l => (renderListInto (out.push '[') l).push ']'
  | .obj fs => (renderFieldsInto (out.push '{') fs).push '}'

/-- Append array elements, comma separated. -/
def renderListInto (out : String) : List Json → String
  | [] => out
  | [x] => renderInto out x
  | x :: xs => renderListInto (renderInto out x ++ ", ") xs

/-- Append object members, comma separated. -/
def renderFieldsInto (out : String) : List (String × Json) → String
  | [] => out
  | [(k, v)] => renderInto (escapeInto (out.push '"') k ++ "\": ") v
  | (k, v) :: xs =>
    renderFieldsInto (renderInto (escapeInto (out.push '"') k ++ "\": ") v ++ ", ") xs

end

/-- Render, compactly. -/
def render (j : Json) : String := renderInto "" j

/-! ## Access -/

/-- The value of an object field. -/
def field? : Json → String → Option Json
  | .obj fs, k => (fs.find? fun (k', _) => k' == k).map (·.2)
  | _, _ => none

/-- As a string. -/
def asString? : Json → Option String
  | .str s => some s
  | _ => none

/-- As an integer. -/
def asInt? : Json → Option Int
  | .num n => n.toInt?
  | _ => none

/-- As a boolean. -/
def asBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- As a list of elements. -/
def asArray? : Json → Option (List Json)
  | .arr l => some l
  | _ => none

/-- A string field. -/
def str? (j : Json) (k : String) : Option String := j.field? k >>= asString?

/-- An integer field. -/
def int? (j : Json) (k : String) : Option Int := j.field? k >>= asInt?

/-- A boolean field. -/
def bool? (j : Json) (k : String) : Option Bool := j.field? k >>= asBool?

/-- An array field, defaulting to empty. -/
def arr? (j : Json) (k : String) : List Json := (j.field? k >>= asArray?).getD []

/-! ## To datalog -/

open LeanBiscuit.Datalog

/-! A number that is not an integer, or not one biscuit can hold, becomes its source text as a
string:
biscuit datalog has no floating point type, and rounding a price or a version
into an integer would be a silent lie in a policy decision.  A rule that wants
to compare such a field has the text and can say so. -/

mutual

/-- Translate into a datalog value. -/
def toValue : Json → Value
  | .null => .null
  | .bool b => .bool b
  -- Biscuit's integers are 64-bit: a number outside that range, or one too long to be an
  -- integer at all, is kept as its text, which is also not worth the cost of reading.
  | .num n => match (if n.length ≤ 20 then n.toInt? else none) with
    | some i => if -9223372036854775808 ≤ i && i ≤ 9223372036854775807 then .integer i else .str n
    | none => .str n
  | .str s => .str s
  | .arr l => .array (toValueList l)
  | .obj fs => .map (toValueFields fs)

/-- Translate each element of an array. -/
def toValueList : List Json → List Value
  | [] => []
  | x :: xs => toValue x :: toValueList xs

/-- Translate each member of an object. -/
def toValueFields : List (String × Json) → List (ValueKey × Value)
  | [] => []
  | (k, v) :: xs => (ValueKey.str k, toValue v) :: toValueFields xs

end

end Json
end Kleis
