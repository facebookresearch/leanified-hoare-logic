-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Contiki.Code
import LHL.Bench.Clib.Contiki.IntermediateSpecs.Models.Chksum

namespace LHL.Bench.Clib.Contiki.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Chksum

/-- uip.c:263-292. `chksum(sum, data, len)` on a `uint16_t` `sum` and the
`len` bytes at `data`: the RFC 1071 ones'-complement sum of `sum` and the
bytes' big-endian words. Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [sum, data, len] =>
        FitsU 16 sum ∧ FitsU 16 len ∧ RegionValid state data len ∧
          ByteString (region state data len)
    | _ => False
  post := fun args state result final =>
    match args with
    | [sum, data, len] =>
        result = onesComplementSum sum (region state data len) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Chksum

end LHL.Bench.Clib.Contiki.IntermediateSpecs
