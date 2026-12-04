-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InsertString
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Window

/-!
# `insert_string`: contract

The contract of `InsertString`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, stringIndex] => Ready state statePtr stringIndex
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, stringIndex] =>
        let outcome := effect state statePtr stringIndex
        result = outcome.1 ∧ final = outcome.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `insert_string(s, str)` rolls the third byte of the string at `str` into the
hash (`ins_h`), puts `str` at the front of that hash's chain and returns the
chain's previous head; nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, stringIndex] =>
        Functional.Window.DictLayout state statePtr ∧ 0 ≤ stringIndex ∧
          stringIndex + 2 < Functional.Window.windowSize state statePtr ∧
          Functional.UInt32 (Functional.Window.insH state statePtr)
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, stringIndex] =>
        let hash := Functional.Window.hashUpdate
          (Functional.Window.hashShift state statePtr).toNat
          (Functional.Window.hashMask state statePtr).toNat
          (Functional.Window.insH state statePtr).toNat
          (Functional.Window.byteAt state statePtr (stringIndex + 2))
        let slot := stringIndex.toNat &&& (Functional.Window.wMask state statePtr).toNat
        result = Functional.Window.headEntry state statePtr hash ∧
          Functional.Window.insH final statePtr = hash ∧
          Functional.Window.headEntry final statePtr hash = stringIndex.toNat ∧
          Functional.Window.prevEntry final statePtr slot =
            Functional.Window.headEntry state statePtr hash ∧
          Functional.MemOnly state final (fun index =>
            Functional.At (statePtr + DeflateState.insH) index ∨
              Functional.At (Functional.Window.headBase state statePtr + hash) index ∨
              Functional.At (Functional.Window.prevBase state statePtr + slot) index)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
end
