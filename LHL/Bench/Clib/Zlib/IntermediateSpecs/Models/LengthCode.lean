-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `length_code`: definitions

The definitions filed under `LengthCode` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/LengthCode.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthCode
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

def search : Nat → Int → Int → Int → Int
  | 0, _, _, _ => 28
  | remaining + 1, code, base, target =>
      let span := u32Shl 1 (extraValue code)
      if u32Ult target (u32Add base span) then code
      else search remaining (u32Add code 1) (u32Add base span) target

def value (lengthMinusThree : Int) : Int :=
  if u32Eq lengthMinusThree 255 then 28
  else search 28 0 0 lengthMinusThree

/-- RFC 1951's length code of a match length from 3 to 258: the last code
whose base length is at most `length` (so code 28, base 258, for 258 alone,
and code 27 for 227 to 257). -/
def codeOfLength (length : Nat) : Nat :=
  (ZlibFormat.lengthBase.filter (· ≤ length)).length - 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthCode
end
