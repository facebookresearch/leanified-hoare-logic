-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `distance_code`: definitions

The definitions filed under `DistanceCode` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DistanceCode.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceCode
open LHL LHL.Bench.Clib
def u32Ult (left right : Int) : Bool := BV.relation 32 .ult left right

def u32Add (left right : Int) : Int := BV.binaryTotal 32 .add left right

def u32Sub (left right : Int) : Int := BV.binaryTotal 32 .sub left right

def u32Shl (left right : Int) : Int := BV.binaryTotal 32 .shl left right

def u32Lshr (left right : Int) : Int := BV.binaryTotal 32 .lshr left right

def u32Div (left right : Int) : Int := BV.binaryTotal 32 .udiv left right

def extraValue (code : Int) : Int :=
  if u32Ult code 4 then 0 else u32Sub (u32Div code 2) 1

def search : Nat → Int → Int → Int → Int
  | 0, _, _, _ => 29
  | remaining + 1, code, base, target =>
      let extra := extraValue code
      let span :=
        if u32Ult code 16 then u32Shl 1 extra
        else u32Shl 1 (u32Sub extra 7)
      if u32Ult target (u32Add base span) then code
      else search remaining (u32Add code 1) (u32Add base span) target

def value (distanceMinusOne : Int) : Int :=
  if u32Ult distanceMinusOne 256 then
    search 30 0 0 distanceMinusOne
  else
    search 14 16 2 (u32Lshr distanceMinusOne 7)

/-- RFC 1951's distance code of a distance from 1 to 32768: the last code
whose base distance is at most `distance`. -/
def codeOfDistance (distance : Nat) : Nat :=
  (ZlibFormat.distanceBase.filter (· ≤ distance)).length - 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DistanceCode
end
