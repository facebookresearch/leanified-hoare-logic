-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.IntermediateSpecs.Models.Common

/-!
# Contract of `strlen`

`main` measures the encoders' outputs with `strlen`. `strchr` is in the table
and is called by the decoders only when `ignore` is not null; -/

namespace LHL.Bench.Clib.Sodium.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.TCB
namespace Strlen

/-- `Code/Libc.lean`: the index of the first NUL, nothing changed. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [s] => ∃ length, CString state s length ∧ length < 2 ^ 64
    | _ => False
  post := fun args state result final =>
    match args with
    | [s] => CString state s result ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Strlen

end LHL.Bench.Clib.Sodium.IntermediateSpecs
