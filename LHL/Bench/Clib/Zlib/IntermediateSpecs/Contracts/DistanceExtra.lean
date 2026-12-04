-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra

/-!
# `distance_extra`: contract

The contract of `DistanceExtra`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceExtra
open LHL LHL.Bench.Clib
/-- `distance_extra(code)` is the number of extra bits of the RFC 1951
distance code `code`, for the 30 codes. The caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [code] => 0 ≤ code ∧ code < 30 | _ => False
  post := fun args state result final =>
    match args with
    | [code] =>
        result = Int.ofNat (ZlibFormat.distanceExtra.getD code.toNat 0) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceExtra
end
