-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Memmem

/-!
# Contract of `memmem`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Memmem

/-- memmem.c:115-183. `memmem(haystack, hs_len, needle, ne_len)` on the
`hs_len` bytes at `haystack` and the `ne_len ≤ 256` bytes at `needle`
(longer needles go to the two-way search, not transcribed), the 256-cell
array `shift` standing for the function's local table: the address of the
first occurrence of the needle, or 0. Nothing is written in `mem`; `shift`
is left with unspecified contents. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [haystack, hsLen, needle, neLen] =>
        FitsU 64 hsLen ∧ FitsU 64 neLen ∧ neLen ≤ 256 ∧
          RegionValid state haystack hsLen ∧ RegionValid state needle neLen ∧
          ByteString (region state haystack hsLen) ∧ ByteString (region state needle neLen) ∧
          (state.arrs "shift").length = 256
    | _ => False
  post := fun args state result final =>
    match args with
    | [haystack, hsLen, needle, neLen] =>
        result = (match firstOccurrence (region state haystack hsLen)
            (region state needle neLen) with
          | some p => haystack + p
          | none => 0) ∧
        ∃ table : List Int, final = state.putArr "shift" table
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Memmem

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
