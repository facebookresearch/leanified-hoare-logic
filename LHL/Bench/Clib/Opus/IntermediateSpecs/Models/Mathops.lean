-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Opus.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Models of the integer logarithm and square root

`ilog v` is the number of significant bits of the natural number `v`: 0 for
0, else `⌊log₂ v⌋ + 1`. The square root is core Lean's `Nat.sqrt`, the
largest `r` with `r * r ≤ n`.
-/

namespace LHL.Bench.Clib.Opus.IntermediateSpecs

/-- The number of significant bits of `v` (0 for `v ≤ 0`). -/
def ilog (v : Int) : Int := if v ≤ 0 then 0 else ((Nat.log2 v.toNat + 1 : Nat) : Int)

/-- `⌊√v⌋` for `v ≥ 0`. -/
def isqrt (v : Int) : Int := (Nat.sqrt v.toNat : Int)

end LHL.Bench.Clib.Opus.IntermediateSpecs
