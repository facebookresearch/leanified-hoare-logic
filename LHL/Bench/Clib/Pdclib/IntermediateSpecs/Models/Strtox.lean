-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The digit-sequence model

The subject sequence of `strtol` and its kin (C11 7.22.1.4) after the sign
and the base prefix: the longest run of digits of the base, where the
letters `a` to `z` and `A` to `Z` are the digits 10 to 35. Its value is the
number those digits write in the base, most significant first.
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The bytes from `p` to the end of memory, as `unsigned char` values. -/
def charsAt (state : Globals) (p : Int) : List Int :=
  ((memory state).drop p.toNat).map (BV.norm 8)

/-- The value of a digit character: `0`-`9`, then `a`-`z` or `A`-`Z` for 10 to
35. -/
def digitValue (c : Int) : Option Int :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 122 then some (c - 97 + 10)
  else if 65 ≤ c ∧ c ≤ 90 then some (c - 65 + 10)
  else none

/-- The values of the longest run of base-`base` digits a string starts
with. -/
def baseDigits (base : Int) : List Int → List Int
  | [] => []
  | c :: rest =>
      match digitValue c with
      | some v => if v < base then v :: baseDigits base rest else []
      | none => []

/-- The number the digits write in base `base`, most significant first. -/
def digitsValue (base : Int) (digits : List Int) : Int :=
  digits.foldl (fun acc d => acc * base + d) 0

/-- `_PDCLIB_digits`: `"0123456789abcdefghijklmnopqrstuvwxyz"`, without its
NUL. -/
def digitTable : List Int := (List.range 10).map (fun i => ((48 + i : Nat) : Int)) ++
  (List.range 26).map (fun i => ((97 + i : Nat) : Int))

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
