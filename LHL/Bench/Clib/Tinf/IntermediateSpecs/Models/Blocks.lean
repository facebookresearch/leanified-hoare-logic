-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Trees

/-!
# Exact models of the block functions and of `tinf_uncompress`

The models of this file act on the whole memory, the data structure at `d`
inside it: a step reads the header with `hdrOf`, runs the reader models of
`Reader.lean` on it, writes output bytes into the destination cells, and puts
the header back with `putHdr`. Every pass
of a run is a step of the code.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-! ## `tinf_inflate_block_data` (tinflate.c:390-480) -/

/-- For `i < length`,
`dest[i] = dest[i - offs]`, each read after the previous writes. -/
def copyMatchM (contents : List Int) (dest offs length : Int) : List Int :=
  (List.range (sint32 length).toNat).foldl
    (fun acc (i : Nat) =>
      setCell acc (dest + i)
        (BV.norm 8 (cell acc (dest + sint32 (BV.binaryTotal 32 .sub (i : Int) offs)))))
    contents

inductive BlockStep where
  /-- `return result;`, with the memory then. -/
  | done (result : Int) (contents : List Int)
  /-- The next pass starts with this memory. -/
  | next (contents : List Int)
  deriving Repr

/-- `none` when an assertion of `tinf_decode_symbol` fails.
Source bytes and copied bytes are read from `contents`, whose header cells the
pass rewrites only at its end. -/
def blockStepM (lt dt : Huff) (d : Int) (contents : List Int) : Option BlockStep :=
  match decodeSymM contents (hdrOf contents d) lt with
  | none => none
  | some (sym, h1) =>
      if !BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 then
        some (.done TINF_DATA_ERROR (putHdr contents d h1))
      else if BV.relation 32 .slt sym 256 then
        if h1.dest = h1.destEnd then some (.done TINF_BUF_ERROR (putHdr contents d h1))
        else
          some (.next (putHdr (setCell contents h1.dest (BV.norm 8 sym)) d
            { h1 with dest := h1.dest + 1 }))
      else if BV.relation 32 .eq sym 256 then some (.done TINF_OK (putHdr contents d h1))
      else if BV.relation 32 .slt (BV.norm 32 lt.maxSym) sym ||
          BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) ||
          BV.relation 32 .eq (BV.norm 32 dt.maxSym) (BV.norm 32 (-1)) then
        some (.done TINF_DATA_ERROR (putHdr contents d h1))
      else
        let s := (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat
        let (length, h2) := getbitsBaseM contents h1
          (StaticMemory.lengthBits.getD s 0) (StaticMemory.lengthBase.getD s 0)
        match decodeSymM contents h2 dt with
        | none => none
        | some (dist, h3) =>
            if BV.relation 32 .slt (BV.norm 32 dt.maxSym) dist || BV.relation 32 .slt 29 dist then
              some (.done TINF_DATA_ERROR (putHdr contents d h3))
            else
              let (offs, h4) := getbitsBaseM contents h3
                (StaticMemory.distBits.getD (sint32 dist).toNat 0)
                (StaticMemory.distBase.getD (sint32 dist).toNat 0)
              if h4.dest - h4.destStart < sint32 offs then
                some (.done TINF_DATA_ERROR (putHdr contents d h4))
              else if h4.destEnd - h4.dest < sint32 length then
                some (.done TINF_BUF_ERROR (putHdr contents d h4))
              else
                some (.next (putHdr (copyMatchM contents h4.dest offs length) d
                  { h4 with dest := h4.dest + sint32 length }))

/-- It returns
`result` with memory `final`. -/
inductive BlockRun (lt dt : Huff) (d : Int) : List Int → Int → List Int → Prop
  | done {contents result final} :
      blockStepM lt dt d contents = some (.done result final) →
      BlockRun lt dt d contents result final
  | next {contents middle result final} :
      blockStepM lt dt d contents = some (.next middle) →
      BlockRun lt dt d middle result final →
      BlockRun lt dt d contents result final

/-! ## `tinf_inflate_uncompressed_block` (tinflate.c:483-522) -/

/-- The result and the memory after. -/
def uncompressedM (contents : List Int) (d : Int) : Int × List Int :=
  let h := hdrOf contents d
  if h.sourceEnd - h.source < 4 then (TINF_DATA_ERROR, contents)
  else
    let length := readLe16M contents h.source
    let invlength := readLe16M contents (h.source + 2)
    if !BV.relation 32 .eq length (BV.binaryTotal 32 .and (BV.unary 32 .not invlength) 0xFFFF) then
      (TINF_DATA_ERROR, contents)
    else
      let h1 := { h with source := h.source + 4 }
      if h1.sourceEnd - h1.source < length then (TINF_DATA_ERROR, putHdr contents d h1)
      else if h1.destEnd - h1.dest < length then (TINF_BUF_ERROR, putHdr contents d h1)
      else
        let copied := writeBlock contents h1.dest ((slice contents h1.source length).map (BV.norm 8))
        (TINF_OK, putHdr copied d
          { h1 with source := h1.source + length, dest := h1.dest + length, tag := 0,
                    bitcount := 0 })

/-! ## `tinf_inflate_fixed_block`, `tinf_inflate_dynamic_block` (tinflate.c:525-546) -/

/-- `tinf_inflate_fixed_block(d)`: the fixed trees written into the data, then a
run of `tinf_inflate_block_data` with them. -/
def FixedRun (d : Int) (contents : List Int) (result : Int) (final : List Int) : Prop :=
  let dt := fixedDtree (treeOf contents (d + Data.dtree))
  BlockRun fixedLtree dt d
    (putTree (putTree contents (d + Data.ltree) fixedLtree) (d + Data.dtree) dt) result final

/-- `tinf_inflate_dynamic_block(d)`: `tinf_decode_trees`, then, if it succeeded, a
run of `tinf_inflate_block_data` with the trees it built. `tinf_decode_trees`
leaves its stack objects above the data structure, so the run of
`tinf_inflate_block_data` starts from any memory `middle` that agrees with the
model of `tinf_decode_trees` below `d + Data.size`. -/
def DynamicRun (d : Int) (contents : List Int) (result : Int) (final : List Int) : Prop :=
  ∃ (code : Int) (h : Hdr) (lt dt : Huff) (middle : List Int),
    decodeTreesM contents (hdrOf contents d) (treeOf contents (d + Data.ltree))
        (treeOf contents (d + Data.dtree)) = some (code, h, lt, dt) ∧
      AgreeBelow middle
        (putTree (putTree (putHdr contents d h) (d + Data.ltree) lt) (d + Data.dtree) dt)
        (d + Data.size) ∧
      (code ≠ TINF_OK → result = code ∧ final = middle) ∧
      (code = TINF_OK → BlockRun lt dt d middle result final)

/-! ## `tinf_uncompress` (tinflate.c:557-616) -/

/-- The header `tinf_uncompress` initialises (tinflate.c:563-572), `contents`
holding the capacity at `destLen`. -/
def initHdr (contents : List Int) (dest destLen source sourceLen : Int) : Hdr where
  source := source
  sourceEnd := source + sourceLen
  tag := 0
  bitcount := 0
  overflow := 0
  destStart := dest
  dest := dest
  destEnd := dest + BV.norm 32 (cell contents destLen)

/-- The block of type `btype`, from `contents` (the three header bits read):
its result and the memory after. -/
def BlockOfM (d btype : Int) (contents : List Int) (result : Int) (final : List Int) : Prop :=
  if BV.relation 32 .eq btype 0 then (result, final) = uncompressedM contents d
  else if BV.relation 32 .eq btype 1 then FixedRun d contents result final
  else if BV.relation 32 .eq btype 2 then DynamicRun d contents result final
  else result = TINF_DATA_ERROR ∧ final = contents

/-- A run of the `do ... It ends with `result`, the first block result that is not
`TINF_OK`, or `TINF_OK` after a block whose `BFINAL` bit is set. -/
inductive BlocksRun (d : Int) : List Int → Int → List Int → Prop
  | stop {contents c1 c2 bfinal btype result final} :
      getbitsAt contents d 1 = (bfinal, c1) → getbitsAt c1 d 2 = (btype, c2) →
      BlockOfM d btype c2 result final → result ≠ TINF_OK →
      BlocksRun d contents result final
  | last {contents c1 c2 bfinal btype final} :
      getbitsAt contents d 1 = (bfinal, c1) → getbitsAt c1 d 2 = (btype, c2) →
      BlockOfM d btype c2 TINF_OK final → BV.relation 32 .eq bfinal 0 = false →
      BlocksRun d contents TINF_OK final
  | more {contents c1 c2 bfinal btype middle result final} :
      getbitsAt contents d 1 = (bfinal, c1) → getbitsAt c1 d 2 = (btype, c2) →
      BlockOfM d btype c2 TINF_OK middle → BV.relation 32 .eq bfinal 0 = true →
      BlocksRun d middle result final →
      BlocksRun d contents result final

/-- `tinf_uncompress(dest, destLen, source, sourceLen)` called with the arena at
`heapTop`, so that `struct tinf_data d` is at `heapTop`: its result and the memory
after (the data structure still in it, above `heapTop`). -/
def UncompressRun (heapTop : Int) (args : List Int) (contents : List Int) (result : Int)
    (final : List Int) : Prop :=
  match args with
  | [dest, destLen, source, sourceLen] =>
      ∃ (code : Int) (c1 : List Int),
        BlocksRun heapTop (putHdr contents heapTop (initHdr contents dest destLen source sourceLen))
          code c1 ∧
        (code ≠ TINF_OK → result = code ∧ final = c1) ∧
        (code = TINF_OK →
          let h := hdrOf c1 heapTop
          if BV.relation 32 .eq (BV.norm 32 h.overflow) 0 then
            result = TINF_OK ∧ final = setCell c1 destLen (BV.norm 32 (h.dest - h.destStart))
          else result = TINF_DATA_ERROR ∧ final = c1)
  | _ => False

end LHL.Bench.Clib.Tinf.IntermediateSpecs
