-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Ctype

/-! The string is
read as bytes; leading white space (`isSpace`) is skipped; an optional `+`
or `-` follows; if `base` is 0 or 16 and the next two bytes are `0x` or `0X`,
they are skipped and the base is 16 -- in this version even when no
hexadecimal digit follows (the subject sequence is then empty); otherwise a
`base` of 0 is 8 when the next byte is `0`, 10 if not. Then comes the
longest run of digits, a digit being `0`-`9` (values 0-9) or a letter
(10-35, either case) whose value is below the base. Its value, if it exceeds
`ULONG_MAX` (2^64 - 1), gives `ULONG_MAX` whatever the sign; otherwise the
result is the value, negated modulo 2^64 after a `-`. The end is the offset
after the run, or 0 (the start of the string) when the run is empty.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- The value of a digit or letter: 0-9, then 10-35 for `a`/`A` to
`z`/`Z`. -/
def digitValue (c : Int) : Option Int :=
  if isDigit c then some (c - 48)
  else if isUpper c then some (c - 55)
  else if isLower c then some (c - 87)
  else none

/-- The values of the longest prefix of `str` made of digits below `base`. -/
def digitRun (str : List Int) (base : Int) : List Int :=
  match str with
  | [] => []
  | c :: rest =>
      match digitValue c with
      | some d => if d < base then d :: digitRun rest base else []
      | none => []

/-- `ULONG_MAX`. -/
def ulongMax : Int := 2 ^ 64 - 1

/-- The result of `strtoul` on the string `str` (its bytes, without the
NUL) in `base`: the value, and the end offset from the start of the string. -/
def strtoulModel (str : List Int) (base : Int) : Int × Nat :=
  let byte := fun (i : Nat) => str.getD i 0
  let i1 := (str.takeWhile isSpace).length
  let neg := byte i1 = 45
  let i2 := if byte i1 = 45 ∨ byte i1 = 43 then i1 + 1 else i1
  let hex := (base = 0 ∨ base = 16) ∧ byte i2 = 48 ∧ (byte (i2 + 1) = 120 ∨ byte (i2 + 1) = 88)
  let i3 := if hex then i2 + 2 else i2
  let b : Int := if hex then 16 else if base = 0 then (if byte i2 = 48 then 8 else 10) else base
  let digits := digitRun (str.drop i3) b
  let v := digits.foldl (fun acc d => acc * b + d) 0
  let value := if ulongMax < v then ulongMax else if neg then (-v) % 2 ^ 64 else v
  (value, if digits = [] then 0 else i3 + digits.length)

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
