-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `length_base`: definitions

The definitions filed under `LengthBase` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/LengthBase.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthBase
open LHL LHL.Bench.Clib
def u32Eq (left right : Int) : Bool := BV.relation 32 .eq left right

def u32Ult (left right : Int) : Bool := BV.relation 32 .ult left right

def u32Add (left right : Int) : Int := BV.binaryTotal 32 .add left right

def u32Sub (left right : Int) : Int := BV.binaryTotal 32 .sub left right

def u32Shl (left right : Int) : Int := BV.binaryTotal 32 .shl left right

def u32Div (left right : Int) : Int := BV.binaryTotal 32 .udiv left right

def extraValue (code : Int) : Int :=
  if u32Ult code 8 then 0
  else if u32Ult code 28 then u32Sub (u32Div code 4) 1
  else 0

def loop : Nat → Int → Int → Int
  | 0, _, base => base
  | remaining + 1, code, base =>
      loop remaining (u32Add code 1)
        (u32Add base (u32Shl 1 (extraValue code)))

def value (wanted : Int) : Int :=
  if u32Eq wanted 28 then 0
  else loop (BV.norm 32 wanted).toNat 0 0
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthBase
end
