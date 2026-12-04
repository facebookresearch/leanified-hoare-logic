-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate

/-!
# `inflate`: contract

The contract of `Inflate`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec (decodes : DecodeRelation) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [stream, flush] =>
        flush = Constants.Z_NO_FLUSH ∧
          ∃ capacity encoded decoded,
            RoundTripReady decodes state stream capacity encoded decoded
    | _ => False
  post := fun args state result final =>
    match args with
    | [stream, _] => RoundTripPost decodes state final stream result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (decodes : DecodeRelation) : Contract := ReturnSpec.toContract (spec decodes)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
end
