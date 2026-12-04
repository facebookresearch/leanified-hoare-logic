-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.TimingsafeMemcmp

/-!
# Contract of `timingsafe_memcmp`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace TimingsafeMemcmp

/-- timingsafe_memcmp.c:23-48. `__timingsafe_memcmp(b1, b2, len)` on two
regions of `len` bytes (which may overlap): the sign of their first
difference, as an `int` (its 32-bit pattern: -1 is `2^32 - 1`). Nothing
changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [b1, b2, len] =>
        FitsU 64 len ∧ RegionValid state b1 len ∧ RegionValid state b2 len ∧
          ByteString (region state b1 len) ∧ ByteString (region state b2 len)
    | _ => False
  post := fun args state result final =>
    match args with
    | [b1, b2, len] =>
        result = BV.norm 32 (memcmpSign (region state b1 len) (region state b2 len)) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end TimingsafeMemcmp

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
