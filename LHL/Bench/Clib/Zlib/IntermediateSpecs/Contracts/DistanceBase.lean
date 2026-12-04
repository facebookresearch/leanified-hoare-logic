-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceBase

/-!
# `distance_base`: contract

The contract of `DistanceBase`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceBase
open LHL LHL.Bench.Clib
/-- `distance_base(code)` is RFC 1951's base distance of the distance code
`code`, less 1 (zlib stores a distance as `distance - 1`), for the 30 codes.
The caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [code] => 0 ≤ code ∧ code < 30 | _ => False
  post := fun args state result final =>
    match args with
    | [code] =>
        result = Int.ofNat (ZlibFormat.distanceBase.getD code.toNat 0 - 1) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceBase
end
