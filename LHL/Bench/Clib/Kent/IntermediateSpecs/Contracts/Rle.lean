-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Kent.Code
import LHL.Bench.Clib.Kent.IntermediateSpecs.Models.Rle

/-!
# Contracts of the run-length encoder
-/

namespace LHL.Bench.Clib.Kent.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Memcpy

/-- `memcpy(dest, src, n)` of the C library on non-overlapping byte regions:
-/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, src, n] =>
        FitsU 64 n ∧ RegionValid state dest n ∧ RegionValid state src n ∧
          ByteString (region state src n) ∧ Disjoint dest n src n
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, src, n] => final = withMemory state (writeBlock (memory state) dest (region state src n))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memcpy

namespace CountSameAsStart

/-- rle.c:10-21. `countSameAsStart(s, max)`: the number of leading bytes
equal to the first among the `min max 127` from `s`, and 1 when there are
none (`max ≤ 0`: only `*s` is read). -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [s, maxCount] => FitsS 32 maxCount ∧ RegionValid state s (max 1 (min maxCount 127))
    | _ => False
  post := fun args state result final =>
    match args with
    | [s, maxCount] =>
        result = max 1 (leadingRun (region state s (min maxCount 127))) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end CountSameAsStart

namespace RleCompress

/-- rle.c:23-71. `rleCompress(vIn, inSize, out)` on the `inSize` bytes at
`vIn`: `out` has room for exactly that and does not overlap the input. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [vIn, inSize, out] =>
        FitsS 32 inSize ∧ RegionValid state vIn inSize ∧ ByteString (region state vIn inSize) ∧
          RegionValid state out (rleEncode (region state vIn inSize)).length ∧
          Disjoint vIn inSize out (rleEncode (region state vIn inSize)).length ∧
          FitsS 32 (rleEncode (region state vIn inSize)).length
    | _ => False
  post := fun args state result final =>
    match args with
    | [vIn, inSize, out] =>
        result = (rleEncode (region state vIn inSize)).length ∧
          final = withMemory state
            (writeBlock (memory state) out (rleEncode (region state vIn inSize)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end RleCompress

end LHL.Bench.Clib.Kent.IntermediateSpecs
