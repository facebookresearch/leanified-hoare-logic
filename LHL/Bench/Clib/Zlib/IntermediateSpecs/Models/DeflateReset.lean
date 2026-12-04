-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LmInit
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflateReset`: definitions

The definitions filed under `DeflateReset` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateReset.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (strm : Int) : Globals :=
  let kept := DeflateResetKeep.effect state strm
  if DeflateResetKeep.result state strm = Constants.Z_OK then
    let statePtr := PutByte.cell kept (strm + ZStream.state)
    LmInit.effect kept statePtr
  else kept

def Ready (state : Globals) (strm : Int) : Prop :=
  DeflateResetKeep.Ready state strm ∧
    (DeflateResetKeep.result state strm = Constants.Z_OK →
      let kept := DeflateResetKeep.effect state strm
      LmInit.Ready kept (PutByte.cell kept (strm + ZStream.state)))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
end
