-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Codec

/-!
# `fill_window`: contract

The contract of `FillWindow`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `fill_window` refills the window (`Post`), on every path. -/
def basicSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => Post state final statePtr
    | _ => False

/-- `basicSpec` as a `Contract` of `LHL/Core.lean`. -/
def basicContract : Contract := VoidSpec.toContract basicSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
def resumeSpec : VoidSpec where
  pre := fun args state =>
    basicSpec.pre args state ∧
      match args with
      | [statePtr] => HuffmanResumeFacts state statePtr
      | _ => False
  post := fun args before after =>
    basicSpec.post args before after ∧
      match args with
      | [statePtr] => HuffmanResumeFacts after statePtr ∧
          StrategySelectionPreserved before after statePtr ∧
          LookaheadMonotone before after statePtr ∧
          CurrentMatchStartPreserved before after statePtr ∧
          InsertReady before after statePtr ∧
          PreviousDistanceReady before after statePtr ∧
          DelayedLiteralReady before after statePtr
      | _ => False

/-- `resumeSpec` as a `Contract` of `LHL/Core.lean`. -/
def resumeContract : Contract := VoidSpec.toContract resumeSpec
/-- `fill_window`'s contract: `basicSpec`, and the frame of `resumeSpec`
whenever its resume facts hold on entry. -/
def exactSpec : VoidSpec where
  pre := basicSpec.pre
  post := fun args before after =>
    basicSpec.post args before after ∧
      (resumeSpec.pre args before → resumeSpec.post args before after)

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The lookahead stays in the window, and window cells that
held bytes still do (the input read is bytes). -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Functional.Codec.FillReady state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => Functional.Codec.Filled state final statePtr ∧
        Functional.Window.strstart final statePtr + Functional.Window.lookahead final statePtr ≤
          Functional.Window.windowSize final statePtr ∧
        (ByteString (region state (Functional.Window.window state statePtr)
            (Functional.Window.strstart state statePtr +
              Functional.Window.lookahead state statePtr)) →
          ByteString (region final (Functional.Window.window final statePtr)
            (Functional.Window.strstart final statePtr +
              Functional.Window.lookahead final statePtr)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end
