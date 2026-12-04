-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Swensonsort.Code
import LHL.Bench.Clib.Swensonsort.Defs.Sort
import LHL.Bench.Clib.Hard.Memory

/-!
# The sorting models

`sortAsc a` is `a` sorted in non-decreasing order: the sorted permutation of
a list of integers, unique, here computed by `List.mergeSort`.

`insertionFind a x` is where `BINARY_INSERTION_FIND` puts `x` in a sorted
`a`. Its binary search keeps `dst[l] ≤ x` and, below the last cell,
`x < dst[r]`; it never tests `x` against the last cell for equality, and
returns `size - 1`, not `size`, for an `x` above it. So the point is the
stable insertion point (the number of elements `≤ x`, ties to the right)
among all elements but the last; with one element, 1 when `x` equals it
and 0 otherwise (`r = 0` is returned above it). When `x` is below the last
element, as `BINARY_INSERTION_SORT_START` calls it, that is the stable
insertion point in the whole array.
-/

namespace LHL.Bench.Clib.Swensonsort.IntermediateSpecs

open LHL.Bench.Clib.Hard
/-- Every value is a signed `width`-bit value (`int64_t` cells for 64). -/
def Signed (width : Nat) (values : List Int) : Prop := ∀ value ∈ values, FitsS width value

/-- Non-decreasing. -/
abbrev Sorted (a : List Int) : Prop := List.Pairwise (· ≤ ·) a

/-- `a` sorted in non-decreasing order. -/
def sortAsc (a : List Int) : List Int := a.mergeSort (fun x y => decide (x ≤ y))

/-- The insertion point `BINARY_INSERTION_FIND` returns for `x` in the
sorted, non-empty `a`: the number of elements `≤ x` among all but the last;
for a single element, 1 if `x` equals it, else 0. -/
def insertionFind (a : List Int) (x : Int) : Nat :=
  match a with
  | [y] => if x = y then 1 else 0
  | _ => a.dropLast.countP (fun y => decide (y ≤ x))

end LHL.Bench.Clib.Swensonsort.IntermediateSpecs
