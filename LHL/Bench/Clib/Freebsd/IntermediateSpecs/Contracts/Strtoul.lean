-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Strtoul

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Strtoul

/-- strtoul.c:46-102. `strtoul(nptr, endptr, base)` on a C string at `nptr`,
an `int` base, and `endptr` null (0) or a valid cell: the value
`strtoulModel` gives; Nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [nptr, endptr, base] =>
        (∃ n, CString state nptr n) ∧ FitsS 32 base ∧
          (endptr = 0 ∨ RegionValid state endptr 1)
    | _ => False
  post := fun args state result final =>
    match args with
    | [nptr, endptr, base] =>
        result = (strtoulModel (cstr state nptr) base).1 ∧
          final = (if endptr = 0 then state
            else setCell state endptr (nptr + (strtoulModel (cstr state nptr) base).2))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Strtoul

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
