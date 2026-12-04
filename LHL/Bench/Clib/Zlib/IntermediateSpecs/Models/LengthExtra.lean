-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `length_extra`: definitions

The definitions filed under `LengthExtra` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/LengthExtra.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthExtra
open LHL LHL.Bench.Clib
def u32Ult (left right : Int) : Bool := BV.relation 32 .ult left right

def u32Sub (left right : Int) : Int := BV.binaryTotal 32 .sub left right

def u32Div (left right : Int) : Int := BV.binaryTotal 32 .udiv left right

def value (code : Int) : Int :=
  if u32Ult code 8 then 0
  else if u32Ult code 28 then u32Sub (u32Div code 4) 1
  else 0
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthExtra
end
