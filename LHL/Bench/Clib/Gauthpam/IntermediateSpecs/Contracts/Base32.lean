-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Gauthpam.Code
import LHL.Bench.Clib.Gauthpam.IntermediateSpecs.Models.Base32

/-!
# Contract of the base32 decoder
-/

namespace LHL.Bench.Clib.Gauthpam.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Base32Decode

/-- base32.c:22-62. `base32_decode(encoded, result, bufSize)` on the
NUL-terminated text at `encoded` and an `int` `bufSize`: the result and the
cells written from `result` are `base32Decode`'s (`Models/Base32.lean`). The
cells written must lie in memory, away from the text and its NUL. Nothing
else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [encoded, result, bufSize] =>
        CString state encoded (cstringAt state encoded).length ∧ FitsS 32 bufSize ∧
          RegionValid state result (base32Decode (cstringAt state encoded) bufSize).2.length ∧
          Disjoint result (base32Decode (cstringAt state encoded) bufSize).2.length
            encoded ((cstringAt state encoded).length + 1)
    | _ => False
  post := fun args state ret final =>
    match args with
    | [encoded, result, bufSize] =>
        ret = (base32Decode (cstringAt state encoded) bufSize).1 ∧
        final = withMemory state
          (writeBlock (memory state) result (base32Decode (cstringAt state encoded) bufSize).2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Base32Decode

end LHL.Bench.Clib.Gauthpam.IntermediateSpecs
