-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemcpy
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base

/-!
# `zmemcpy`: contract

The contract of `Zmemcpy`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Exact forward-copy contract for the fallback `zmemcpy` implementation. -/
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, length] =>
        UInt32 length ∧ PutByte.ValidWrite state dest length ∧
          PutByte.ValidRead state source length
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, length] =>
        final = withMemory state (copyMemory (memory state) dest source length)
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `zmemcpy(dest, source, len)` copies `len` bytes (each cell's low eight
bits) from `source` to `dest`, the two regions disjoint; nothing else
changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, length] =>
        Functional.UInt32 length ∧ RegionValid state dest length ∧
          RegionValid state source length ∧ Disjoint dest length source length
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, length] =>
        region final dest length = (region state source length).map Functional.lowByte ∧
          Functional.MemOnly state final (Functional.Span dest length)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
end
