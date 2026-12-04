-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode

/-!
# `distance_code`: contract

The contract of `DistanceCode`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceCode
open LHL LHL.Bench.Clib
/-- `distance_code(dist)` is the distance code of the distance `dist + 1`, for
the distances 1 to 32768 (`0 ≤ dist < 32768`). The caller state is
unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [distanceMinusOne] => 0 ≤ distanceMinusOne ∧ distanceMinusOne < 32768
    | _ => False
  post := fun args state result final =>
    match args with
    | [distanceMinusOne] =>
        result = Int.ofNat (codeOfDistance (distanceMinusOne.toNat + 1)) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceCode
end
