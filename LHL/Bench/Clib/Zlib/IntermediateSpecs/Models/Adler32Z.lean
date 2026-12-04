-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `adler32_z`: definitions

The definitions filed under `Adler32Z` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Adler32Z.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Adler32Z
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def decodedSums (value : Int) : Nat × Nat :=
  ((BV.binaryTotal 64 .and value 65535).toNat,
    (BV.binaryTotal 64 .and (BV.binaryTotal 64 .lshr value 16) 65535).toNat)

def packSums (sums : Nat × Nat) : Int :=
  BV.binaryTotal 64 .or (Int.ofNat sums.1)
    (BV.binaryTotal 64 .shl (Int.ofNat sums.2) 16)

def byteValue (byte : Int) : Nat := (BV.norm 8 byte).toNat

def value (state : Globals) (initial buf length : Int) : Int :=
  if buf = 0 then 1
  else
    packSums
      (ZlibFormat.adlerSums (decodedSums initial)
        ((region state buf length).map byteValue))

def Ready (state : Globals) (initial buf length : Int) : Prop :=
  (buf = 0 ∧ BV.norm 64 length ≠ 1) ∨
    (buf ≠ 0 ∧ 0 ≤ length ∧ length < 18446744073709551616 ∧
      RegionValid state buf length ∧
      (decodedSums initial).1 < 65521 ∧ (decodedSums initial).2 < 65521)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Adler32Z
end
