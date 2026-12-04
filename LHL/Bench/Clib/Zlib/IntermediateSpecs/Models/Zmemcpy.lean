-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `zmemcpy`: definitions

The definitions filed under `Zmemcpy` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Zmemcpy.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Replace the logical zlib memory while preserving every scalar and every
other array. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- Forward byte copy performed in the fallback `zmemcpy` implementation. -/
def copyMemoryNat : List Int → Nat → Nat → Nat → List Int
  | memory, _, _, 0 => memory
  | memory, dest, source, count + 1 =>
      copyMemoryNat
        (memory.set dest (BV.norm 8 (memory.getD source 0)))
        (dest + 1) (source + 1) count

def copyMemory (memory : List Int) (dest source length : Int) : List Int :=
  copyMemoryNat memory dest.toNat source.toNat length.toNat

def UInt32 (value : Int) : Prop :=
  0 ≤ value ∧ value < 4294967296
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemcpy
end
