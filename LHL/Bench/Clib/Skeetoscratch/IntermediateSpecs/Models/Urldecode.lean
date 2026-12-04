-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Skeetoscratch.Code
import LHL.Bench.Clib.Skeetoscratch.Defs.Urldecode
import LHL.Bench.Clib.Hard.Memory

/-!
# The percent-decoding model

Percent-decoding (RFC 3986, section 2.1): a `%` followed by two hexadecimal
digits (either case) stands for the byte of that value; every other byte,
the `%` of an incomplete or invalid escape included, stands for itself. The
input is read from the left and an escape, once decoded, is not read again.
-/

namespace LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs

/-- The value of a hexadecimal digit of either case. -/
def hexValue? (c : Int) : Option Int :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

/-- The percent-decoding of a byte string. -/
def percentDecode : List Int → List Int
  | c :: a :: b :: rest =>
      match decide (c = 37), hexValue? a, hexValue? b with
      | true, some x, some y => (16 * x + y) :: percentDecode rest
      | _, _, _ => c :: percentDecode (a :: b :: rest)
  | cs => cs

end LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs
