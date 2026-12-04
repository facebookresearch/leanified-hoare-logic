-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SlideHash
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Window

/-!
# `slide_hash`: contract

The contract of `SlideHash`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `slide_hash` has no callees.  Its postcondition exposes exactly the two
backwards table transformations while hiding all temporary scalar locals. -/
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => final = effect state statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `slide_hash(s)` moves the dictionary down with the window: every head and
prev entry becomes the same position `w_size` lower, or empty if it slid out;
nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Functional.Window.DictLayout state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        let wsize := (Functional.Window.wSize state statePtr).toNat
        (∀ hash : Nat, hash < (Functional.Window.hashSize state statePtr).toNat →
            Functional.Window.headEntry final statePtr hash =
              Functional.Window.slid wsize (Functional.Window.headEntry state statePtr hash)) ∧
          (∀ slot : Nat, slot < wsize →
            Functional.Window.prevEntry final statePtr slot =
              Functional.Window.slid wsize (Functional.Window.prevEntry state statePtr slot)) ∧
          Functional.MemOnly state final (fun index =>
            Functional.Span (Functional.Window.headBase state statePtr)
                (Functional.Window.hashSize state statePtr) index ∨
              Functional.Span (Functional.Window.prevBase state statePtr)
                (Functional.Window.wSize state statePtr) index)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
end
