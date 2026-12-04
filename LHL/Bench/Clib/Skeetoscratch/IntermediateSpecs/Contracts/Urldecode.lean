-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Skeetoscratch.Code
import LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs.Models.Urldecode

/-!
# Contract of the URL decoder
-/

namespace LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Urldecode

/-- urldecode.c:5-40. `urldecode(buf, len)` on an `int` `len` and, when
`len ≥ 0`, `len` bytes at `buf`, with the `values` table as C initializes it:
the result is the length of the percent-decoding of the bytes, which the
buffer starts with on return. The rest of the `len` bytes is left with
leftovers of the decoding (`rest`, unspecified), nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [buf, len] =>
        FitsS 32 len ∧ state.arrs "values" = Skeetoscratch.Urldecode.values ∧
          (0 ≤ len → RegionValid state buf len ∧ ByteString (region state buf len))
    | _ => False
  post := fun args state result final =>
    match args with
    | [buf, len] =>
        result = (percentDecode (region state buf len)).length ∧
        ∃ rest : List Int,
          (percentDecode (region state buf len)).length + rest.length = len.toNat ∧
          final = withMemory state
            (writeBlock (memory state) buf (percentDecode (region state buf len) ++ rest))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Urldecode

end LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs
