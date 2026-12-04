-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Strverscmp

/-!
# Contract of `strverscmp`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Strverscmp

/-- strverscmp.c:63-98. `strverscmp(l0, r0)` on two NUL-terminated byte
strings: `strverscmpModel` of their bytes (`Models/Strverscmp.lean`).
Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [l0, r0] =>
        ∃ nl nr, CString state l0 nl ∧ CString state r0 nr ∧
          ByteString (region state l0 (nl + 1)) ∧ ByteString (region state r0 (nr + 1))
    | _ => False
  post := fun args state result final =>
    match args with
    | [l0, r0] =>
        result = strverscmpModel (cstringAt state l0) (cstringAt state r0) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Strverscmp

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
