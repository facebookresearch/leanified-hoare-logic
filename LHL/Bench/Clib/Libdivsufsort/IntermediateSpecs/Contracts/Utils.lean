-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libdivsufsort.Code
import LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs.Models.Utils

/-!
# Contract of the lower-bound binary search
-/

namespace LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace BinarysearchLower

/-- utils.c:33-46. `binarysearch_lower(A, size, value)` on the sorted
`int32_t` array `A[0 .. size)` (none for `size ≤ 0`): the lower bound of
`value`, the number of elements below it. Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [a, size, value] =>
        FitsS 32 size ∧ FitsS 32 value ∧ RegionValid state a (max size 0) ∧
          Signed 32 (region state a size) ∧ List.Pairwise (· ≤ ·) (region state a size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, size, value] =>
        result = lowerBound (region state a size) value ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BinarysearchLower

end LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs
