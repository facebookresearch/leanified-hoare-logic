-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Rhash.Code
import LHL.Bench.Clib.Rhash.IntermediateSpecs.Models.Hex

/-!
# Contract of the base32 encoder
-/

namespace LHL.Bench.Clib.Rhash.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace ByteToBase32

/-- hex.c:49-71. `rhash_byte_to_base32(dst, src, length, upper_case)` on the
`length` bytes at `src`: Nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dst, src, length, _upper] =>
        RegionValid state src length ∧ ByteString (region state src length) ∧
          RegionValid state dst (base32Length length.toNat + 1) ∧
          Disjoint dst (base32Length length.toNat + 1) src length
    | _ => False
  post := fun args state final =>
    match args with
    | [dst, src, length, upper] =>
        final = withMemory state
          (writeBlock (memory state) dst
            (base32Encode (region state src length) (decide (upper ≠ 0)) ++ [0]))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end ByteToBase32

end LHL.Bench.Clib.Rhash.IntermediateSpecs
