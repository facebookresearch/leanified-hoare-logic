-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiReverse

/-!
# `bi_reverse`: contract

The contract of `BiReverse`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BiReverse
open LHL LHL.Bench.Clib
/-- `bi_reverse(code, len)` reverses the `len` low bits of `code`, for
`1 ≤ len ≤ 15` (`trees.c`'s IN assertion) and a `code` of `len` bits: the bit
order of RFC 1951's Huffman codes, packed most significant bit first, against
the order zlib emits them in. The caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [code, length] => 1 ≤ length ∧ length ≤ 15 ∧ 0 ≤ code ∧ code < 2 ^ length.toNat
    | _ => False
  post := fun args state result final =>
    match args with
    | [code, length] =>
        result = Int.ofNat (ZlibFormat.reverseBits code.toNat length.toNat) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BiReverse
end
