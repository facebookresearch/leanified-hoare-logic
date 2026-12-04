-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Isdigit

/-!
# Contract of `isdigit`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Isdigit

/-- isdigit.c:73-81. `isdigit(c)` on an `int` `c`: 1 for a decimal digit,
else 0. Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsS 32 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = (if isDigit c then 1 else 0) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Isdigit

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
