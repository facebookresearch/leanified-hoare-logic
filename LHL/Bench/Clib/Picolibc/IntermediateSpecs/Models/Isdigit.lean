-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The decimal digit class

In the C locale the decimal digits are the ASCII codes of `'0' .. '9'`,
48 to 57 (C11 7.4.1.5).
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- `c` is the code of a decimal digit. -/
def isDigit (c : Int) : Bool := decide (48 ≤ c ∧ c ≤ 57)

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
