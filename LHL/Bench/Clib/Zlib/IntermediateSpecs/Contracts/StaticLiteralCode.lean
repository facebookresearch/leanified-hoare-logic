-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.StaticLiteralCode

/-!
# `static_literal_code`: contract

The contract of `StaticLiteralCode`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralCode
open LHL LHL.Bench.Clib
/-- `static_literal_code(symbol)` is the fixed Huffman code of the
literal/length symbol `symbol` (RFC 1951, 3.2.6: the canonical code of the
fixed lengths), bit-reversed into the order zlib emits it in, for the 288
symbols. The caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [symbol] => 0 ≤ symbol ∧ symbol < 288 | _ => False
  post := fun args state result final =>
    match args with
    | [symbol] =>
        result = Int.ofNat (ZlibFormat.reverseBits
          (ZlibFormat.canonicalCode ZlibFormat.fixedLiteralLengths symbol.toNat)
          (ZlibFormat.fixedLiteralLengths.getD symbol.toNat 0)) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.StaticLiteralCode
end
