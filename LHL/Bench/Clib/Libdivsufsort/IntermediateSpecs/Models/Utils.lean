-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libdivsufsort.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The lower-bound model

The lower bound of `value` in a sorted array is the first index whose element
is not below `value`, i.e. the number of elements below it (`std::lower_bound`).
-/

namespace LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs

open LHL.Bench.Clib.Hard
/-- Every value is a signed `width`-bit value (`int32_t` cells for 32). -/
def Signed (width : Nat) (values : List Int) : Prop := ∀ value ∈ values, FitsS width value

/-- The number of elements of `a` below `value`: for a sorted `a`, the first
index whose element is not below `value`. -/
def lowerBound (a : List Int) (value : Int) : Nat := a.countP (fun x => decide (x < value))

end LHL.Bench.Clib.Libdivsufsort.IntermediateSpecs
