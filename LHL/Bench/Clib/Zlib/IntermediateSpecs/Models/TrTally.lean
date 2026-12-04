-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `tr_tally`: definitions

The definitions filed under `TrTally` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/TrTally.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def incrementTreeFrequency (state : Globals) (tree node : Int) : Globals :=
  let address := GenBitlen.treeAddress tree node 0
  PutByte.setCell state address (BV.binaryTotal 16 .add (PutByte.cell state address) 1)

def effect (state : Globals) (statePtr distanceArg literal : Int) : Int × Globals :=
  let lowAddress := PutByte.cell state (statePtr + DeflateState.symBuf) +
    PutByte.cell state (statePtr + DeflateState.symNext)
  let lowDistance := PutByte.setCell state lowAddress
    (BV.norm 8 distanceArg)
  let highAddress := PutByte.cell lowDistance (statePtr + DeflateState.symBuf) +
    PutByte.cell lowDistance (statePtr + DeflateState.symNext) + 1
  let highDistance := PutByte.setCell lowDistance highAddress
    (BV.norm 8 (BV.binaryTotal 32 .lshr distanceArg 8))
  let literalAddress := PutByte.cell highDistance (statePtr + DeflateState.symBuf) +
    PutByte.cell highDistance (statePtr + DeflateState.symNext) + 2
  let withLiteral := PutByte.setCell highDistance literalAddress
    (BV.norm 8 literal)
  let advanced := PutByte.setCell withLiteral (statePtr + DeflateState.symNext)
    (BV.binaryTotal 32 .add
      (PutByte.cell withLiteral (statePtr + DeflateState.symNext)) 3)
  let tallied :=
    if BV.relation 32 .eq distanceArg 0 then
      incrementTreeFrequency advanced (statePtr + DeflateState.dynLtree) literal
    else
      let matched := PutByte.setCell advanced (statePtr + DeflateState.matchesField)
        (BV.binaryTotal 32 .add
          (PutByte.cell advanced (statePtr + DeflateState.matchesField)) 1)
      let distance := BV.binaryTotal 32 .sub distanceArg 1
      let lengthCode := LengthCode.value literal
      let distanceCode := DistanceCode.value distance
      let lengthFrequency := incrementTreeFrequency matched
        (statePtr + DeflateState.dynLtree)
        (BV.binaryTotal 32 .add lengthCode 257)
      incrementTreeFrequency lengthFrequency
        (statePtr + DeflateState.dynDtree) distanceCode
  let full := BV.relation 32 .eq
    (PutByte.cell tallied (statePtr + DeflateState.symNext))
    (PutByte.cell tallied (statePtr + DeflateState.symEnd))
  (if full then 1 else 0, tallied)

def Ready (state : Globals) (statePtr distanceArg literal : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let lowAddress := PutByte.cell state (statePtr + DeflateState.symBuf) +
      PutByte.cell state (statePtr + DeflateState.symNext)
    PutByte.ValidWrite state lowAddress 1 ∧
      let lowDistance := PutByte.setCell state lowAddress (BV.norm 8 distanceArg)
      let highAddress := PutByte.cell lowDistance (statePtr + DeflateState.symBuf) +
        PutByte.cell lowDistance (statePtr + DeflateState.symNext) + 1
      PutByte.ValidWrite lowDistance highAddress 1 ∧
        let highDistance := PutByte.setCell lowDistance highAddress
          (BV.norm 8 (BV.binaryTotal 32 .lshr distanceArg 8))
        let literalAddress := PutByte.cell highDistance (statePtr + DeflateState.symBuf) +
          PutByte.cell highDistance (statePtr + DeflateState.symNext) + 2
        PutByte.ValidWrite highDistance literalAddress 1 ∧
          let withLiteral := PutByte.setCell highDistance literalAddress
            (BV.norm 8 literal)
          PutByte.ValidWrite withLiteral (statePtr + DeflateState.symNext) 1 ∧
            let advanced := PutByte.setCell withLiteral (statePtr + DeflateState.symNext)
              (BV.binaryTotal 32 .add
                (PutByte.cell withLiteral (statePtr + DeflateState.symNext)) 3)
            if BV.relation 32 .eq distanceArg 0 then
              PutByte.ValidWrite advanced
                (GenBitlen.treeAddress
                  (statePtr + DeflateState.dynLtree) literal 0) 1
            else
              PutByte.ValidWrite advanced (statePtr + DeflateState.matchesField) 1 ∧
                let matched := PutByte.setCell advanced
                  (statePtr + DeflateState.matchesField)
                  (BV.binaryTotal 32 .add
                    (PutByte.cell advanced (statePtr + DeflateState.matchesField)) 1)
                let lengthCode := LengthCode.value literal
                let distance := BV.binaryTotal 32 .sub distanceArg 1
                let distanceCode := DistanceCode.value distance
                let lengthAddress := GenBitlen.treeAddress
                  (statePtr + DeflateState.dynLtree)
                  (BV.binaryTotal 32 .add lengthCode 257) 0
                PutByte.ValidWrite matched lengthAddress 1 ∧
                  let lengthFrequency := incrementTreeFrequency matched
                    (statePtr + DeflateState.dynLtree)
                    (BV.binaryTotal 32 .add lengthCode 257)
                  PutByte.ValidWrite lengthFrequency
                    (GenBitlen.treeAddress
                      (statePtr + DeflateState.dynDtree) distanceCode 0) 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
end
