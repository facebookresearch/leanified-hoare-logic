-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Swensonsort.Code
import LHL.Bench.Clib.Swensonsort.IntermediateSpecs.Models.Sort

/-!
# Contracts of the Shell sort and the binary insertion sort
-/

namespace LHL.Bench.Clib.Swensonsort.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace ShellSort

/-- sort.h:832-866. `shell_sort(dst, size)` on the `int64_t` array
`dst[0 .. size)`, the read-only table `shell_gaps` in place: the array is
sorted in non-decreasing order. Nothing else is written. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dst, size] =>
        state.arrs "shell_gaps" = Sort.shellGaps ∧ FitsU 64 size ∧
          RegionValid state dst size ∧ Signed 64 (region state dst size)
    | _ => False
  post := fun args state final =>
    match args with
    | [dst, size] =>
        final = withMemory state (writeBlock (memory state) dst (sortAsc (region state dst size)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end ShellSort

namespace BinaryInsertionFind

/-- sort.h:869-906. `binary_insertion_find(dst, x, size)` on the sorted
`int64_t` array `dst[0 .. size)`, `size ≥ 1`: the insertion point
`insertionFind` (`Models/Sort.lean`). Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [dst, x, size] =>
        FitsU 64 size ∧ 1 ≤ size ∧ FitsS 64 x ∧ RegionValid state dst size ∧
          Signed 64 (region state dst size) ∧ Sorted (region state dst size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [dst, x, size] => result = insertionFind (region state dst size) x ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BinaryInsertionFind

namespace BinaryInsertionSortStart

/-- sort.h:909-936. `binary_insertion_sort_start(dst, start, size)` on the
`int64_t` array `dst[0 .. size)` whose first `start ≥ 1` entries are sorted:
the array is sorted in non-decreasing order. Nothing else is written. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dst, start, size] =>
        FitsU 64 start ∧ FitsU 64 size ∧ 1 ≤ start ∧ RegionValid state dst size ∧
          Signed 64 (region state dst size) ∧ Sorted (region state dst (min start size))
    | _ => False
  post := fun args state final =>
    match args with
    | [dst, _, size] =>
        final = withMemory state (writeBlock (memory state) dst (sortAsc (region state dst size)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BinaryInsertionSortStart

end LHL.Bench.Clib.Swensonsort.IntermediateSpecs
