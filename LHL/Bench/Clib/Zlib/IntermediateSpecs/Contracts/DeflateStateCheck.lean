-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `deflateStateCheck`: contract

The contract of `DeflateStateCheck`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] => Ready state strm
    | _ => False
  post := fun args state returned final =>
    match args with
    | [strm] => returned = result state strm ∧ final = state
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `deflateStateCheck(strm)` returns 0 exactly for a live deflate stream, 1
otherwise; nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] => Functional.Stream.Readable state strm DeflateState.size
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm] =>
        (result = 0 ∨ result = 1) ∧ (result = 0 ↔ Functional.Stream.DeflateLive state strm) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
end
