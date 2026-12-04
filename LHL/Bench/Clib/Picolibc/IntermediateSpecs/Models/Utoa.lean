-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Unsigned integer to text

`utoa(value, str, base)` writes `value` in base `base`, 2 to 36, most
significant digit first, with the digits `0-9` then `a-z`, and a NUL; 0 is
written `0`. For another base it writes the empty string.
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- The base-`b` digits of `v`, most significant first; `[0]` for 0. -/
def digitsMsbFirst (b v : Nat) : List Nat :=
  if h : b < 2 ∨ v < b then [v] else digitsMsbFirst b (v / b) ++ [v % b]
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- The character of a digit: `'0' .. '9'`, then `'a' .. 'z'`. -/
def digitChar (d : Nat) : Int := if d < 10 then 48 + d else 87 + d

/-- What `utoa` writes: the digits and a NUL, or only the NUL for a base
outside 2 to 36. -/
def utoaString (value base : Int) : List Int :=
  if 2 ≤ base ∧ base ≤ 36 then
    (digitsMsbFirst base.toNat value.toNat).map digitChar ++ [0]
  else [0]

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
