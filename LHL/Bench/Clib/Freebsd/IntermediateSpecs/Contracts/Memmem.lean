-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Memmem

/-!
# Contract of `threebyte_memmem`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace ThreebyteMemmem

/-- memmem.c:38-47. `threebyte_memmem(h, k, n)` on `k ≥ 3` bytes at `h` and
three at `n`: the address of the first occurrence of the three bytes in the
`k`, or 0 (null) when there is none. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [h, k, n] =>
        FitsU 64 k ∧ 3 ≤ k ∧ RegionValid state h k ∧ RegionValid state n 3 ∧
          ByteString (region state h k) ∧ ByteString (region state n 3)
    | _ => False
  post := fun args state result final =>
    match args with
    | [h, k, n] =>
        result = (match memmemIndex (region state h k) (region state n 3) with
          | some i => h + i
          | none => 0) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ThreebyteMemmem

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
