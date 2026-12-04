-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Strcspn

/-!
# Contract of `strcspn`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Strcspn

/-- strcspn.c:36-71. `strcspn(s, charset, tbl)` on two C strings and a
four-cell region `tbl` (the C's stack bitmap) apart from both: the length of
the longest prefix of `s` made of bytes not in `charset`. `tbl` is left
holding unspecified values; nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [s, charset, tbl] =>
        ∃ n m, CString state s n ∧ CString state charset m ∧ RegionValid state tbl 4 ∧
          Disjoint tbl 4 s (n + 1) ∧ Disjoint tbl 4 charset (m + 1)
    | _ => False
  post := fun args state result final =>
    match args with
    | [s, charset, tbl] =>
        result = cspan (cstr state s) (cstr state charset) ∧
          ∃ scratch : List Int, scratch.length = 4 ∧
            final = withMemory state (writeBlock (memory state) tbl scratch)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Strcspn

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
