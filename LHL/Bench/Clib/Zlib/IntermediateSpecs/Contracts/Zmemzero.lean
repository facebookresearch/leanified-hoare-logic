-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemzero
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base

/-!
# `zmemzero`: contract

The contract of `Zmemzero`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Exact zero-fill contract, including a complete state frame. -/
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, length] => UInt32 length ∧ PutByte.ValidWrite state dest length
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, length] =>
        final = withMemory state (zeroMemory (memory state) dest length)
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `zmemzero(dest, len)` sets the `len` cells at `dest` to zero; nothing else
changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, length] => Functional.UInt32 length ∧ RegionValid state dest length
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, length] =>
        region final dest length = List.replicate length.toNat 0 ∧
          Functional.MemOnly state final (Functional.Span dest length)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
end
