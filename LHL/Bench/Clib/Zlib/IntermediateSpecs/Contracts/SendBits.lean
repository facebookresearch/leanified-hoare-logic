-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `send_bits`: contract

The contract of `SendBits`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, value, length] => Ready state statePtr value length
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value, length] => final = effect state statePtr value length
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `send_bits(s, value, length)` appends the `length` low bits of `value` to
the emitted stream, least significant first, keeping at most sixteen bits in
the bit buffer: at most two whole bytes move to the pending buffer. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, value, length] =>
        Functional.Output.Room state statePtr 2 ∧ Functional.Output.Canonical state statePtr ∧
          0 ≤ length ∧ length ≤ 16 ∧ 0 ≤ value ∧ value < 2 ^ length.toNat
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value, length] =>
        Functional.Output.Appends state final statePtr
          (Functional.lsbBits value.toNat length.toNat) 2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
end
