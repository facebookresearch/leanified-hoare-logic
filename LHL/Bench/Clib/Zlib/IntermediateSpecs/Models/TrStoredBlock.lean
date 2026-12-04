-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShort
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemcpy

/-!
# `tr_stored_block`: definitions

The definitions filed under `TrStoredBlock` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/TrStoredBlock.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def u64Eq (left right : Int) : Bool := BV.relation 64 .eq left right

def effect (state : Globals) (statePtr buf storedLen last : Int) : Globals :=
  let header := SendBits.effect state statePtr (BV.norm 32 last) 3
  let aligned := BiWindup.effect header statePtr
  let withLength := PutShort.effect aligned statePtr storedLen
  let withComplement := PutShort.effect withLength statePtr
    (BV.unary 16 .not storedLen)
  let copied :=
    if u64Eq storedLen 0 then withComplement
    else
      let destination := PutByte.cell withComplement (PutByte.pendingBufAddr statePtr) +
        PutByte.cell withComplement (PutByte.pendingAddr statePtr)
      Zmemcpy.withMemory withComplement
        (Zmemcpy.copyMemory (memory withComplement) destination buf storedLen)
  PutByte.setCell copied (PutByte.pendingAddr statePtr)
    (BV.binaryTotal 64 .add (PutByte.cell copied (PutByte.pendingAddr statePtr)) storedLen)

def Ready (state : Globals) (statePtr buf storedLen last : Int) : Prop :=
  Zmemcpy.UInt32 storedLen ∧
    SendBits.Ready state statePtr (BV.norm 32 last) 3 ∧
    let header := SendBits.effect state statePtr (BV.norm 32 last) 3
    BiWindup.Ready header statePtr ∧
      let aligned := BiWindup.effect header statePtr
      PutShort.Ready aligned statePtr storedLen ∧
        let withLength := PutShort.effect aligned statePtr storedLen
        PutShort.Ready withLength statePtr (BV.unary 16 .not storedLen) ∧
          let withComplement := PutShort.effect withLength statePtr
            (BV.unary 16 .not storedLen)
          PutByte.ValidRead withComplement (PutByte.pendingBufAddr statePtr) 1 ∧
            PutByte.ValidRead withComplement (PutByte.pendingAddr statePtr) 1 ∧
            (u64Eq storedLen 0 = true ∨
              (let destination :=
                 PutByte.cell withComplement (PutByte.pendingBufAddr statePtr) +
                   PutByte.cell withComplement (PutByte.pendingAddr statePtr)
               PutByte.ValidWrite withComplement destination storedLen ∧
                 PutByte.ValidRead withComplement buf storedLen))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
end
