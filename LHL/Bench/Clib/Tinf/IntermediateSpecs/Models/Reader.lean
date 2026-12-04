-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Data

/-!
# Exact models of the bit reader and of `tinf_decode_symbol`

Each function mirrors its transcription (`Code/Inflate.lean`) statement by
statement, `BitVec` operations included (`BV.binaryTotal`, `BV.norm`,
`BV.relation`): a field read `rd32 f` is `BV.norm 32 h.f`, a field store a
record update. The header is the record; `contents` is the memory the
functions read source bytes from. `decodeSymM` is `none` exactly when an
assertion of `tinf_decode_symbol` fails.

What the models mean (bits of the source read, Huffman decoding) is the
business of `Meaning.lean`.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-! ## `read_le16`, `read_be32` (tinflate.c:60-64, tinfzlib.c:28-34) -/

def readLe16M (contents : List Int) (p : Int) : Int :=
  BV.binaryTotal 32 .or (BV.norm 8 (cell contents p))
    (BV.binaryTotal 32 .shl (BV.norm 8 (cell contents (p + 1))) 8)

def readBe32M (contents : List Int) (p : Int) : Int :=
  BV.binaryTotal 32 .or
    (BV.binaryTotal 32 .or
      (BV.binaryTotal 32 .or
        (BV.binaryTotal 32 .shl (BV.norm 8 (cell contents p)) 24)
        (BV.binaryTotal 32 .shl (BV.norm 8 (cell contents (p + 1))) 16))
      (BV.binaryTotal 32 .shl (BV.norm 8 (cell contents (p + 2))) 8))
    (BV.norm 8 (cell contents (p + 3)))

/-! ## `tinf_refill` (tinflate.c:178-194) -/

/-- A byte from the source shifted in above the
bits held, or the overflow flag set when the source is exhausted; then eight
more bits counted. -/
def refillStepM (contents : List Int) (h : Hdr) : Hdr :=
  let h1 : Hdr :=
    if h.source ≠ h.sourceEnd then
      { h with
        tag := BV.binaryTotal 32 .or (BV.norm 32 h.tag)
          (BV.binaryTotal 32 .shl (BV.norm 8 (cell contents h.source)) (BV.norm 32 h.bitcount)),
        source := h.source + 1 }
    else { h with overflow := 1 }
  { h1 with bitcount := BV.binaryTotal 32 .add (BV.norm 32 h1.bitcount) 8 }

def refillLoopM (contents : List Int) (num : Int) : Nat → Hdr → Hdr
  | 0, h => h
  | fuel + 1, h =>
      if BV.relation 32 .slt (BV.norm 32 h.bitcount) num then
        refillLoopM contents num fuel (refillStepM contents h)
      else h

/-- `tinf_refill(d, num)`: the header after. -/
def refillM (contents : List Int) (h : Hdr) (num : Int) : Hdr :=
  refillLoopM contents num 5 h

/-! ## `tinf_getbits_no_refill`, `tinf_getbits`, `tinf_getbits_base` (tinflate.c:196-223) -/

def getbitsNoRefillM (h : Hdr) (num : Int) : Int × Hdr :=
  let bits := BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 h.tag)
    (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 num) 1))
  (bits, { h with
    tag := BV.binaryTotal 32 .lshr (BV.norm 32 h.tag) num,
    bitcount := BV.binaryTotal 32 .sub (BV.norm 32 h.bitcount) num })

def getbitsM (contents : List Int) (h : Hdr) (num : Int) : Int × Hdr :=
  getbitsNoRefillM (refillM contents h num) num

def getbitsBaseM (contents : List Int) (h : Hdr) (num base : Int) : Int × Hdr :=
  if BV.relation 32 .eq num 0 then (BV.binaryTotal 32 .add base 0, h)
  else
    let r := getbitsM contents h num
    (BV.binaryTotal 32 .add base r.1, r.2)

/-- `tinf_getbits(d, num)` on the whole memory: the result and the memory with
the header at `d` updated. -/
def getbitsAt (contents : List Int) (d num : Int) : Int × List Int :=
  let r := getbitsM contents (hdrOf contents d) num
  (r.1, putHdr contents d r.2)

/-! ## `tinf_decode_symbol` (tinflate.c:226-260) -/

/-- ; `base`, `offs`,
`len` and the header; at the `break`, `base`, `offs` and the header. `none`
when `assert (len <= 15)` fails. -/
def decodeLoopM (contents : List Int) (t : Huff) : Nat → Int → Int → Int → Hdr →
    Option (Int × Int × Hdr)
  | 0, _, _, _, _ => none
  | fuel + 1, base, offs, len, h =>
      let r := getbitsM contents h 1
      let offs' := BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul 2 offs) r.1
      if BV.relation 32 .sle len 15 then
        let c := BV.norm 16 (t.counts.getD (sint32 len).toNat 0)
        if BV.relation 32 .slt offs' c then some (base, offs', r.2)
        else
          decodeLoopM contents t fuel (BV.binaryTotal 32 .add base c)
            (BV.binaryTotal 32 .sub offs' c) (BV.binaryTotal 32 .add len 1) r.2
      else none

/-- `tinf_decode_symbol(d, t)` on the header `h` and the tree `t`: the symbol
and the header after, `none` when one of its assertions fails. -/
def decodeSymM (contents : List Int) (h : Hdr) (t : Huff) : Option (Int × Hdr) :=
  match decodeLoopM contents t 16 0 0 1 h with
  | none => none
  | some (base, offs, h') =>
      let index := BV.binaryTotal 32 .add base offs
      if BV.relation 32 .sle 0 index && BV.relation 32 .slt index 288 then
        some (BV.norm 16 (t.symbols.getD (sint32 index).toNat 0), h')
      else none

end LHL.Bench.Clib.Tinf.IntermediateSpecs
