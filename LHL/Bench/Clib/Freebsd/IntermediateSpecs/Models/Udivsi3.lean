-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# Count of leading zeros

`__clzsi2(a)`: the number of leading zero bits of the 32-bit `a`; 32 for 0.
`__udivsi3`'s model is Lean's `/` (C's `/` on `unsigned`, C11 6.5.5).
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- The leading zero bits of a 32-bit value `v < 2^32`. -/
def clz32 (v : Nat) : Nat := if v = 0 then 32 else 31 - Nat.log2 v

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
