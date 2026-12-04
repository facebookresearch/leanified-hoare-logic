-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Wamr.Code
import LHL.Bench.Clib.Wamr.IntermediateSpecs.Models.Leb128

/-!
# Contract of the LEB128 reader
-/

namespace LHL.Bench.Clib.Wamr.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace BhLebRead

/-- bh_leb128.c:8-77. `bh_leb_read(buf, buf_end, maxbits, sign, p_result,
p_offset)` on the bytes `[buf, buf_end)` of `mem`: the result is the status
of `lebRead` on the bytes the reader may look at (at most ten:
`⌈maxbits/7⌉ ≤ 10`); On an error nothing is written. `maxbits ≤ 70`
keeps every shift of the 64-bit accumulator below 64. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [buf, bufEnd, maxbits, _sign, pResult, pOffset] =>
        buf ≤ bufEnd ∧ RegionValid state buf (min (bufEnd - buf) 10) ∧
          ByteString (region state buf (min (bufEnd - buf) 10)) ∧
          0 ≤ maxbits ∧ maxbits ≤ 70 ∧
          RegionValid state pResult 1 ∧ RegionValid state pOffset 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [buf, bufEnd, maxbits, sign, pResult, pOffset] =>
        match lebRead (region state buf (min (bufEnd - buf) 10)) maxbits.toNat (sign != 0) with
        | .ok (value, length) =>
            result = lebSuccess ∧
              final = setCell (setCell state pOffset length) pResult value
        | .error status => result = status ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BhLebRead

end LHL.Bench.Clib.Wamr.IntermediateSpecs
