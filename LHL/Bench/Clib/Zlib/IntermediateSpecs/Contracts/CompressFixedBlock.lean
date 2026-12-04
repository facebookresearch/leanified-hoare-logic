-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressFixedBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `compress_fixed_block`: contract

The contract of `CompressFixedBlock`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => final = effect state statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `Huffman.PrefixFits` with sixteen more bits of slack. An emitter call
within a room of two bytes (`send_bits`, `send_code`) may change both cells
whether or not it moves a byte (`Output.Appends`' frame), so a block emitter
needs two bytes beyond the bytes moved: before the `k`-th symbol is read, the
bytes the calls so far may have changed stay before it, and every call stays
within `pending_buf`. The symbol records lie in `pending_buf`, a 32-bit count of
cells. -/
def PrefixFitsSlack (s : Globals) (p : Int) (cost : DeflateSlow.LzToken → Nat)
    (tokens : List DeflateSlow.LzToken) (tail : Nat) : Prop :=
  Functional.Huffman.symBuf s p =
      Functional.Output.pendingBuf s p + Functional.Huffman.litBufsize s p ∧
    0 ≤ Functional.Huffman.litBufsize s p ∧
    Functional.Huffman.litBufsize s p + Functional.Huffman.symNext s p ≤
      Functional.Output.pendingBufSize s p ∧
    Functional.UInt32 (Functional.Huffman.symNext s p) ∧
    (∀ k, k < tokens.length →
      Functional.Output.pendingCount s p +
          Int.ofNat (((Functional.Output.bitCount s p).toNat +
            ((tokens.take k).map cost).sum + 16) / 8) ≤
        Functional.Huffman.litBufsize s p + 3 * Int.ofNat k) ∧
    Functional.Output.pendingCount s p +
        Int.ofNat (((Functional.Output.bitCount s p).toNat + (tokens.map cost).sum + tail + 16) / 8) ≤
      Functional.Output.pendingBufSize s p

/-- `compress_block` with the fixed trees: it appends the buffered tokens and
END_BLOCK in RFC 1951's fixed codes (`blockBody`). Writing into `pending_buf`
never overtakes the symbols still to read from `sym_buf` (`PrefixFitsSlack`). -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] =>
        RegionValid state statePtr DeflateState.size ∧
          (∃ tokens, DeflateSlow.BufferedTokens state statePtr tokens ∧
            (∀ token ∈ tokens, token.Valid) ∧
            PrefixFitsSlack state statePtr
              (fun token => (Functional.Huffman.fixedTokenBits token).length) tokens 7) ∧
          Functional.Output.Room state statePtr
            (Functional.Output.pendingBufSize state statePtr -
              Functional.Output.pendingCount state statePtr).toNat ∧
          Functional.Output.Canonical state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        ∀ tokens, DeflateSlow.BufferedTokens state statePtr tokens →
          Functional.Output.Appends state final statePtr
            (Functional.Huffman.blockBody
              (Functional.Huffman.codeBits ZlibFormat.fixedLiteralLengths)
              (Functional.Huffman.codeBits ZlibFormat.fixedDistanceLengths) tokens)
            (Functional.Output.pendingBufSize state statePtr -
              Functional.Output.pendingCount state statePtr).toNat
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
end
