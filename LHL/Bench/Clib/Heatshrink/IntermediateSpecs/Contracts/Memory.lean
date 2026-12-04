-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.IntermediateSpecs.Models.Common

/-!
# Contracts of the arena and of `memset`, `memcpy`, `memmove`

All exact: the final state is a function of the initial one. `memmove` copies
the original source whatever the overlap; `memcpy` is only used on disjoint
ranges, which its precondition asks.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
namespace ArenaReset

def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [firstFree] => 1 ≤ firstFree ∧ firstFree ≤ state.vars "mem_cap"
    | _ => False
  post := fun args state final =>
    match args with
    | [firstFree] => final = state.setVar "heap_top" firstFree
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end ArenaReset

namespace ArenaAlloc

def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [cells] =>
        if cells < 0 ∨ state.vars "mem_cap" < state.vars "heap_top" + cells then
          result = -1 ∧ final = state
        else
          result = state.vars "heap_top" ∧
            final = state.setVar "heap_top" (state.vars "heap_top" + cells)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ArenaAlloc

namespace Memset

def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, _, count] => FitsSize count ∧ RegionValid state dest count
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, value, count] =>
        final = withMemory state
          (writeBlock (memory state) dest (List.replicate count.toNat (BV.norm 8 value)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memset

namespace Memcpy

def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, count] =>
        FitsSize count ∧ RegionValid state dest count ∧ RegionValid state source count ∧
          Disjoint dest count source count
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, count] =>
        final = withMemory state
          (writeBlock (memory state) dest ((region state source count).map (BV.norm 8)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memcpy

namespace Memmove

def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, count] =>
        FitsSize count ∧ RegionValid state dest count ∧ RegionValid state source count
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, count] =>
        final = withMemory state
          (writeBlock (memory state) dest ((region state source count).map (BV.norm 8)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memmove

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
