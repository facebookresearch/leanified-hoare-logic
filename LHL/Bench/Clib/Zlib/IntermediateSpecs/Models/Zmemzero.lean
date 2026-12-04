-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `zmemzero`: definitions

The definitions filed under `Zmemzero` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Zmemzero.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Replace the logical zlib memory while preserving every scalar and every
other array. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

def zeroMemoryNat : List Int → Nat → Nat → List Int
  | memory, _, 0 => memory
  | memory, dest, count + 1 =>
      zeroMemoryNat (memory.set dest 0) (dest + 1) count

def zeroMemory (memory : List Int) (dest length : Int) : List Int :=
  zeroMemoryNat memory dest.toNat length.toNat

def UInt32 (value : Int) : Prop :=
  0 ≤ value ∧ value < 4294967296
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Zmemzero
end
