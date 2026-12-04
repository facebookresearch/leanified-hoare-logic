-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Opus.Code
import LHL.Bench.Clib.Opus.IntermediateSpecs.Models.Mathops

/-!
# Contracts of the integer logarithm and square root
-/

namespace LHL.Bench.Clib.Opus.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace EcIlog

/-- entcode.c:41-62. `ec_ilog(_v)` on an `opus_uint32`: the number of
significant bits of `_v`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [v] => FitsU 32 v
    | _ => False
  post := fun args state result final =>
    match args with
    | [v] => result = ilog v ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EcIlog

namespace Isqrt32

/-- mathops.c:43-66. `isqrt32(_val)` on an `opus_uint32` greater than 0 (the
C's stated requirement: `ec_ilog(0) = 0` makes the first shift negative):
`⌊√_val⌋`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [v] => 0 < v ∧ v < 2 ^ 32
    | _ => False
  post := fun args state result final =>
    match args with
    | [v] => result = isqrt v ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isqrt32

end LHL.Bench.Clib.Opus.IntermediateSpecs
