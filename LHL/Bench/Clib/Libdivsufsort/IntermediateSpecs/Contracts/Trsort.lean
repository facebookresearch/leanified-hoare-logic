-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libdivsufsort.Code
import LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs.Models.Trsort

/-!
# Contract of the heap sift-down
-/

namespace LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace TrFixdown

/-- trsort.c:96-109. `tr_fixdown(ISAd, SA, i, size)`, with `n = heapCells
size` (`size` rounded up to odd, `Models/Trsort.lean`): when the subtrees of
the children of `i` in the heap on `SA[0 .. n)` are max-heaps by the key
`ISAd[SA[x]]`, the cells `SA[0 .. n)` become a permutation of themselves in
which the whole subtree of `i` is a max-heap and every cell outside that
subtree is unchanged. Nothing else is written.

The `SA` entries are `int32_t` indices into `ISAd` whose keys lie outside
`SA[0 .. n)`, so that moving entries leaves the keys alone; `n ≤ 2^30` keeps
`2 * i + 2` within `int32_t`. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [isad, sa, i, size] =>
        let n := heapCells size
        let key := fun x => cell state (isad + x)
        FitsS 32 size ∧ 0 ≤ i ∧ i < n ∧ n ≤ 2 ^ 30 ∧ 0 ≤ isad ∧ RegionValid state sa n ∧
          (∀ x ∈ region state sa n, FitsS 32 x ∧ 0 ≤ x ∧
            isad + x < (memory state).length ∧ Disjoint (isad + x) 1 sa n ∧
            FitsS 32 (key x)) ∧
          HeapOrdered key (region state sa n) n.toNat
            (fun p => IsDesc i.toNat p ∧ p ≠ i.toNat)
    | _ => False
  post := fun args state final =>
    match args with
    | [isad, sa, i, size] =>
        let n := heapCells size
        let key := fun x => cell state (isad + x)
        ∃ out : List Int, out.length = n.toNat ∧ out.Perm (region state sa n) ∧
          (∀ p, p < n.toNat → ¬ IsDesc i.toNat p →
            out.getD p 0 = (region state sa n).getD p 0) ∧
          HeapOrdered key out n.toNat (IsDesc i.toNat) ∧
          final = withMemory state (writeBlock (memory state) sa out)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end TrFixdown

end LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs
