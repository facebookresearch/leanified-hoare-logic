-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Skeetoscratch.Code
import LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs.Models.Rfc1035encode

/-!
# Contract of the RFC 1035 encoder
-/

namespace LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Rfc1035encode

/-- rfc1035encode.c:7-19. `rfc1035encode(dst, src, len)` on an `int` `len`
(`n` its non-negative part), `n` bytes at `src` and `n + 1` cells at `dst`,
which may overlap the source only from below (`dst < src`, the C's stated
condition): the `n + 1` cells at `dst` receive the length-prefixed labels of
the source, nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dst, src, len] =>
        FitsS 32 len ∧ RegionValid state src (max len 0) ∧
          ByteString (region state src (max len 0)) ∧
          RegionValid state dst (max len 0 + 1) ∧ (dst < src ∨ src + max len 0 ≤ dst)
    | _ => False
  post := fun args state final =>
    match args with
    | [dst, src, len] =>
        final = withMemory state
          (writeBlock (memory state) dst (rfc1035 (region state src (max len 0))))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Rfc1035encode

end LHL.Bench.Clib.Skeetoscratch.IntermediateSpecs
