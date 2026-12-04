-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Dwarf.Code
import LHL.Bench.Clib.Dwarf.IntermediateSpecs.Models.Leb128

/-!
# Contracts of the LEB128 writer
-/

namespace LHL.Bench.Clib.Dwarf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace WriteSleb128

/-- libdwarf_rw.c:298-319. `_dwarf_write_sleb128(data, end, val)` on a
buffer `[data, end)` of `mem` and an `int64_t` `val`: Nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [data, end_, val] =>
        0 ≤ data ∧ data ≤ end_ ∧ end_.toNat ≤ (memory state).length ∧
          -2 ^ 63 ≤ val ∧ val < 2 ^ 63
    | _ => False
  post := fun args state result final =>
    match args with
    | [data, end_, val] =>
        (if ((slebEncode val).length : Int) ≤ end_ - data then
          result = (slebEncode val).length else result = -1) ∧
        final = withMemory state
          (writeBlock (memory state) data ((slebEncode val).take (end_ - data).toNat))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end WriteSleb128

end LHL.Bench.Clib.Dwarf.IntermediateSpecs
