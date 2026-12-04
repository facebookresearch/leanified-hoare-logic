-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The first occurrence of a byte

`memchr` (C11 7.24.5.1) finds the first byte equal to `(unsigned char)c`.
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- The index of the first element of `a` equal to `x`, if any. -/
def firstIndexOf (a : List Int) (x : Int) : Option Nat := a.findIdx? (fun y => decide (y = x))

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
