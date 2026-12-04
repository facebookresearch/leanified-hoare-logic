-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateFast
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Codec
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateRle

/-!
# `deflate_fast`: contract

The contract of `DeflateFast`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => DeflateHuff.StrategyReady state statePtr flush ∧
        FastSafety (entered state statePtr flush) statePtr flush
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] =>
        DeflateStored.StrategyPost state final statePtr flush result ∧
          MatchBound final statePtr ∧
          UnchangedOutside state final statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def exactContract : Contract :=
  ReturnSpec.toContractFrame exactSpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- What `deflate_fast` keeps between two calls beyond `DeflateHuff.FunReady`:
at most one match per buffered symbol (`DeflateRle.CountBound`), no match
pending, and `prev_length` below `MIN_MATCH` (as `lm_init` sets it), so
that a match `longest_match` returns is one it found and recorded in
`match_start`. -/
def FastReady (s : Globals) (p : Int) : Prop :=
  DeflateRle.CountBound s p ∧ 0 ≤ Functional.Window.matchLength_ s p ∧
    Functional.Window.matchLength_ s p ≤ 2 ∧ Functional.Window.prevLength s p ≤ 2

/-- The strategy turns input into deflate blocks: on return the stream it has
emitted after the zlib header still decodes to a prefix of the input it has
consumed, the rest being buffered tokens and lookahead (`Codec.Inv`), or,
when it finished, to all of it (`Codec.Sealed`). Beyond `Codec.StrategyPre`
it needs `DeflateHuff.FunReady` and `FastReady`; a call that leaves the
compressor between two calls leaves both again, for the next call. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPre state statePtr flush ∧
        DeflateHuff.FunReady state statePtr ∧ FastReady state statePtr
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPost state final statePtr flush result ∧
        ((result = DeflateState.needMore ∨ result = DeflateState.blockDone) →
          DeflateHuff.FunReady final statePtr ∧ FastReady final statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
end
