-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libdivsufsort.Code
import LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs.Models.Utils

/-!
# The binary max-heap vocabulary

The implicit binary heap on the cells `0 .. n - 1` of an array: the children
of cell `p` are `2p + 1` and `2p + 2` when below `n`, so that cell `p` lies
in the subtree rooted at `r` exactly when `r + 1` is `p + 1` shifted right
some number of times. A max-heap ordered by a key puts no child above its
parent.

`tr_fixdown(ISAd, SA, i, size)` sifts within the first `heapCells size`
cells: for an even `size` the last parent `size / 2 - 1` has only the child
`size - 1` below `size`, but the code compares it with its right sibling too,
the cell `size`. For an odd `size` it is the heap of `size` cells.
-/

namespace LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs

/-- The heap cells `tr_fixdown` reads and may write for a `size`: `size`
rounded up to the next odd number (`size | 1`). -/
def heapCells (size : Int) : Int := if size % 2 = 0 then size + 1 else size

/-- Cell `p` lies in the subtree rooted at cell `r` (`p = r` included). -/
def IsDesc (r p : Nat) : Prop := ∃ k : Nat, (p + 1) / 2 ^ k = r + 1

/-- Every parent-child pair `(p, c)` of the heap on the first `n` cells
whose parent satisfies `P` is in max-heap order by `key`. -/
def HeapOrdered (key : Int → Int) (a : List Int) (n : Nat) (P : Nat → Prop) : Prop :=
  ∀ p c, P p → (c = 2 * p + 1 ∨ c = 2 * p + 2) → c < n →
    key (a.getD c 0) ≤ key (a.getD p 0)

end LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs
