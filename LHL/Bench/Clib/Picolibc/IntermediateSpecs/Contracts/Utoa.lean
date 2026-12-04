-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Utoa

/-!
# Contract of `__utoa`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Utoa

/-- utoa.c:32-63. `__utoa(value, str, base)` on an `unsigned` `value` and an
`int` `base`: Nothing else is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [value, str, base] =>
        FitsU 32 value ∧ FitsS 32 base ∧
          RegionValid state str (utoaString value base).length
    | _ => False
  post := fun args state result final =>
    match args with
    | [value, str, base] =>
        result = (if 2 ≤ base ∧ base ≤ 36 then str else 0) ∧
        final = withMemory state (writeBlock (memory state) str (utoaString value base))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Utoa

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
