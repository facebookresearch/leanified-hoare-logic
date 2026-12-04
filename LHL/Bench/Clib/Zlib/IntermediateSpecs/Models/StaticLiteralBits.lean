-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `static_literal_bits`: definitions

The definitions filed under `StaticLiteralBits` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/StaticLiteralBits.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralBits
open LHL LHL.Bench.Clib
def u32Ule (left right : Int) : Bool := BV.relation 32 .ule left right

def value (symbol : Int) : Int :=
  if u32Ule symbol 143 then 8
  else if u32Ule symbol 255 then 9
  else if u32Ule symbol 279 then 7
  else 8
end LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralBits
end
