-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Toybox.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Models of the toybox routines

`utf8Decode` decodes one UTF-8 sequence (RFC 3629, section 3; Unicode
table 3-7) the way `utf8towc` reports it; `deslash` is the removal of
three-digit octal escapes.

Contracts follow the code: `utf8towc` reports
"need more data" (-2) as soon as the input ends inside a sequence whose
bytes so far are a lead byte and continuation bytes, before any range test,
so `E0 80` is incomplete, not invalid; `deslash` takes any three
`isdigit` digits, `8` and `9` included, and keeps the low eight bits of
their base-8 value.
-/

namespace LHL.Bench.Clib.Toybox.IntermediateSpecs

/-- `isdigit` in the "C" locale. -/
def isAsciiDigit (c : Int) : Bool := decide (48 ≤ c ∧ c ≤ 57)

/-- The length of the UTF-8 sequence a lead byte `0xc2..0xf4` starts: its
count of leading one bits. -/
def utf8SeqLength (lead : Int) : Nat :=
  if lead < 0xe0 then 2 else if lead < 0xf0 then 3 else 4

/-- The smallest scalar value a sequence of `n` bytes may encode (shortest
form). -/
def utf8MinScalar (n : Nat) : Int :=
  if n = 2 then 0x80 else if n = 3 then 0x800 else 0x10000

/-- A continuation byte, `10xxxxxx`. -/
def isContinuation (c : Int) : Bool := decide (0x80 ≤ c ∧ c < 0xc0)

/-- The first fault in the `k` continuation bytes a sequence still needs:
-2 when the input ends first, -1 at a byte that is no continuation byte. -/
def utf8MissingContinuation : List Int → Nat → Option Int
  | _, 0 => none
  | [], _ + 1 => some (-2)
  | c :: rest, k + 1 => if isContinuation c then utf8MissingContinuation rest k else some (-1)

/-- The scalar value of a lead byte and its continuation bytes: the lead's
`7 - n` payload bits, then six bits per continuation byte. -/
def utf8Scalar (lead : Int) (continuations : List Int) : Int :=
  continuations.foldl (fun acc c => acc * 64 + c % 64)
    (lead % 2 ^ (7 - (continuations.length + 1)))

/-- `utf8towc` on the input bytes `bytes` (at least one): the bytes consumed
(0 for a NUL) and the decoded value, or -1 for an invalid sequence (a lead
byte outside `0xc2..0xf4`, a missing continuation byte, an overlong form, a
surrogate, a value above `0x10ffff`), or -2 when the input ends inside the
sequence. -/
def utf8Decode : List Int → Except Int (Int × Int)
  | [] => .error (-2)
  | lead :: rest =>
      if lead < 128 then .ok (if lead = 0 then 0 else 1, lead)
      else if lead < 0xc2 ∨ 0xf4 < lead then .error (-1)
      else
        let n := utf8SeqLength lead
        match utf8MissingContinuation rest (n - 1) with
        | some status => .error status
        | none =>
            let value := utf8Scalar lead (rest.take (n - 1))
            if value < utf8MinScalar n ∨ 0x10ffff < value ∨ (0xd800 ≤ value ∧ value ≤ 0xdfff)
            then .error (-1)
            else .ok (n, value)

/-- The string with every backslash followed by three ASCII digits replaced
by the byte of their base-8 value, modulo 256; any other character kept. -/
def deslash : List Int → List Int
  | [] => []
  | c :: d1 :: d2 :: d3 :: tail =>
      if c = 92 ∧ isAsciiDigit d1 ∧ isAsciiDigit d2 ∧ isAsciiDigit d3 then
        ((d1 - 48) * 64 + (d2 - 48) * 8 + (d3 - 48)) % 256 :: deslash tail
      else c :: deslash (d1 :: d2 :: d3 :: tail)
  | c :: rest => c :: deslash rest

end LHL.Bench.Clib.Toybox.IntermediateSpecs
