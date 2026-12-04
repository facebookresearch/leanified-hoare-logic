-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `static_literal_code`: definitions

The definitions filed under `StaticLiteralCode` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/StaticLiteralCode.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralCode
open LHL LHL.Bench.Clib
def u32Ule (left right : Int) : Bool := BV.relation 32 .ule left right

def u32Add (left right : Int) : Int := BV.binaryTotal 32 .add left right

def u32Sub (left right : Int) : Int := BV.binaryTotal 32 .sub left right

def u32Lshr (left right : Int) : Int := BV.binaryTotal 32 .lshr left right

def u32Shl (left right : Int) : Int := BV.binaryTotal 32 .shl left right

def u32And (left right : Int) : Int := BV.binaryTotal 32 .and left right

def u32Or (left right : Int) : Int := BV.binaryTotal 32 .or left right

def reverseLoop : Nat → Int → Int → Int
  | 0, _, result => result
  | remaining + 1, code, result =>
      reverseLoop remaining (u32Lshr code 1)
        (u32Shl (u32Or result (u32And code 1)) 1)

def reverseValue (code length : Int) : Int :=
  u32Lshr (reverseLoop (BV.norm 32 length).toNat (BV.norm 32 code) 0) 1

def canonical (symbol : Int) : Int × Int :=
  if u32Ule symbol 143 then (u32Add 48 symbol, 8)
  else if u32Ule symbol 255 then (u32Add 400 (u32Sub symbol 144), 9)
  else if u32Ule symbol 279 then (u32Sub symbol 256, 7)
  else (u32Add 192 (u32Sub symbol 280), 8)

def value (symbol : Int) : Int :=
  let code := canonical symbol
  reverseValue code.1 code.2
end LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralCode
end
