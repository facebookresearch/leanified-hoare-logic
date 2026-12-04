-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits

/-!
# `send_code`: definitions

The definitions filed under `SendCode` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/SendCode.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (statePtr symbol tree : Int) : Globals :=
  SendBits.effect state statePtr (GenCodes.treeCode state tree symbol)
    (GenBitlen.treeRawLength state tree symbol)

def Ready (state : Globals) (statePtr symbol tree : Int) : Prop :=
  RegionValid state (GenBitlen.treeAddress tree symbol 0) 2 ∧
    SendBits.Ready state statePtr (GenCodes.treeCode state tree symbol)
      (GenBitlen.treeRawLength state tree symbol)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
end
