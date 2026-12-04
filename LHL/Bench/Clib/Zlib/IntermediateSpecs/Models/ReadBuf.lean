-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Adler32Z
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemcpy

/-!
# `read_buf`: definitions

The definitions filed under `ReadBuf` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/ReadBuf.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
open LHL LHL.Bench.Clib
abbrev decodedSums := Adler32Z.decodedSums

abbrev value := Adler32Z.value
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def u32Ult (left right : Int) : Bool := BV.relation 32 .ult left right

def u32Eq (left right : Int) : Bool := BV.relation 32 .eq left right

def count (state : Globals) (strm size : Int) : Int :=
  let available := BV.norm 32 (PutByte.cell state (strm + ZStream.availIn))
  if u32Ult size available then BV.norm 32 size else available

def effect (state : Globals) (strm buf size : Int) : Int × Globals :=
  let readCount := count state strm size
  if u32Eq readCount 0 then (0, state)
  else
    let available := PutByte.setCell state (strm + ZStream.availIn)
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (strm + ZStream.availIn)) readCount)
    let source := PutByte.cell available (strm + ZStream.nextIn)
    let copied := Zmemcpy.withMemory available
      (Zmemcpy.copyMemory (memory available) buf source readCount)
    let statePtr := PutByte.cell copied (strm + ZStream.state)
    let checked :=
      if PutByte.cell copied (statePtr + DeflateState.wrap) = 1 then
        let checksum := ReadBuf.value copied
          (PutByte.cell copied (strm + ZStream.adler)) buf readCount
        PutByte.setCell copied (strm + ZStream.adler) checksum
      else copied
    let nextIn := PutByte.setCell checked (strm + ZStream.nextIn)
      (PutByte.cell checked (strm + ZStream.nextIn) + readCount)
    let totalIn := PutByte.setCell nextIn (strm + ZStream.totalIn)
      (BV.binaryTotal 64 .add
        (PutByte.cell nextIn (strm + ZStream.totalIn)) readCount)
    (readCount, totalIn)

def Ready (state : Globals) (strm buf size : Int) : Prop :=
  PutByte.ValidRead state strm ZStream.size ∧
    let readCount := count state strm size
    Zmemcpy.UInt32 readCount ∧
      if u32Eq readCount 0 then True
      else
        let available := PutByte.setCell state (strm + ZStream.availIn)
          (BV.binaryTotal 32 .sub
            (PutByte.cell state (strm + ZStream.availIn)) readCount)
        let source := PutByte.cell available (strm + ZStream.nextIn)
        PutByte.ValidRead available source readCount ∧
          PutByte.ValidWrite available buf readCount ∧
          buf ≠ 0 ∧
          let copied := Zmemcpy.withMemory available
            (Zmemcpy.copyMemory (memory available) buf source readCount)
          PutByte.ValidRead copied strm ZStream.size ∧
            let statePtr := PutByte.cell copied (strm + ZStream.state)
            PutByte.ValidRead copied statePtr DeflateState.size ∧
              (PutByte.cell copied (statePtr + DeflateState.wrap) = 1 →
                (ReadBuf.decodedSums
                  (PutByte.cell copied (strm + ZStream.adler))).1 < 65521 ∧
                (ReadBuf.decodedSums
                  (PutByte.cell copied (strm + ZStream.adler))).2 < 65521)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ReadBuf
end
