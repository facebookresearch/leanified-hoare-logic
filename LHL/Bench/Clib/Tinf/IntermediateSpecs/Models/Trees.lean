-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Reader

/-!
# Exact models of the tree builders and of `tinf_decode_trees`

As in `Reader.lean`, each model mirrors the transcription with its `BitVec`
operations. The stack objects (`offs[16]` of `tinf_build_tree`,
`lengths[320]` of `tinf_decode_trees`) are local lists: they live in the arena,
above the caller's `heap_top`, so no contract mentions their cells. The model
of `lengths` starts all zero where the arena starts with anything: the code
reads no cell of it before writing it.

`buildTreeM` is `none` exactly when an assertion of `tinf_build_tree` fails;
on its early `TINF_DATA_ERROR` returns the tree is left as the code leaves it
(counts and `max_sym` written, symbols not). `decodeTreesM` is `none` when a
callee's model is.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-! ## `tinf_build_fixed_trees` (tinflate.c:66-107) -/

/-- The fixed literal/length tree, every cell written. -/
def fixedLtree : Huff where
  counts := [0, 0, 0, 0, 0, 0, 0, 24, 152, 112, 0, 0, 0, 0, 0, 0]
  symbols :=
    (List.range 24).map (fun (i : Nat) => 256 + (i : Int)) ++ (List.range 144).map (fun (i : Nat) => (i : Int)) ++
      (List.range 8).map (fun (i : Nat) => 280 + (i : Int)) ++ (List.range 112).map (fun (i : Nat) => 144 + (i : Int))
  maxSym := 285

/-- The fixed distance tree over `old`: the first 32 symbols written, the rest
of `old`'s kept. -/
def fixedDtree (old : Huff) : Huff where
  counts := [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  symbols := (List.range 32).map (fun (i : Nat) => (i : Int)) ++ old.symbols.drop 32
  maxSym := 29

/-! ## `tinf_build_tree` (tinflate.c:109-174) -/

/-- `lengths[i]`, an `unsigned char`. -/
def lenAt (lengths : List Int) (i : Nat) : Int := BV.norm 8 (lengths.getD i 0)

/-- `counts` and `max_sym`,
`none` when `assert (lengths[i] <= 15)` fails. -/
def countStepM (lengths : List Int) (acc : Option (List Int × Int)) (i : Nat) :
    Option (List Int × Int) :=
  match acc with
  | none => none
  | some (counts, maxSym) =>
      let l := lenAt lengths i
      if BV.relation 32 .sle l 15 then
        if BV.relation 32 .eq l 0 then some (counts, maxSym)
        else
          some (counts.set l.toNat (BV.binaryTotal 16 .add (BV.norm 16 (counts.getD l.toNat 0)) 1),
            BV.norm 32 i)
      else none

/-- `available`, `num_codes` and `offs`
after the sixteen lengths, `none` on the early `TINF_DATA_ERROR` (a length with
more codes than available). -/
def offsetsM (counts : List Int) : Option (Int × Int × List Int) :=
  (List.range 16).foldl
    (fun acc i =>
      match acc with
      | none => none
      | some (available, numCodes, offs) =>
          let used := BV.norm 16 (counts.getD i 0)
          if BV.relation 32 .ult available used then none
          else
            some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
              BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes)))
    (some (1, 0, List.replicate 16 0))

/-- `offs` and `symbols`. -/
def fillStepM (lengths : List Int) (acc : List Int × List Int) (i : Nat) : List Int × List Int :=
  let l := lenAt lengths i
  if BV.relation 32 .eq l 0 then acc
  else
    let slot := BV.norm 16 (acc.1.getD l.toNat 0)
    (acc.1.set l.toNat (BV.binaryTotal 16 .add slot 1), acc.2.set slot.toNat (BV.norm 16 i))

def countsM (lengths : List Int) (num : Nat) : Option (List Int × Int) :=
  (List.range num).foldl (countStepM lengths) (some (List.replicate 16 0, BV.norm 32 (-1)))

/-- The check of tinflate.c:153-156 fails: unused codes, or a single code not of
length 1. -/
def buildCheckFails (available numCodes : Int) (counts : List Int) : Bool :=
  (BV.relation 32 .ult 1 numCodes && BV.relation 32 .ult 0 available) ||
    (BV.relation 32 .eq numCodes 1 && !BV.relation 32 .eq (BV.norm 16 (counts.getD 1 0)) 1)

/-- The distribution sort over `num` lengths: `offs` and `symbols` after. -/
def fillM (lengths : List Int) (num : Nat) (offs symbols : List Int) : List Int × List Int :=
  (List.range num).foldl (fillStepM lengths) (offs, symbols)

/-- The special case of a single code (tinflate.c:170-173). -/
def singleCodeM (t : Huff) : Huff :=
  { t with
    counts := t.counts.set 1 2,
    symbols := t.symbols.set 1 (BV.norm 16 (BV.binaryTotal 32 .add (BV.norm 32 t.maxSym) 1)) }

/-- `tinf_build_tree(t, lengths, num)` from the tree `t`, `lengths` the `num`
cells it reads: the result and the tree after, `none` when an assertion fails. -/
def buildTreeM (t : Huff) (lengths : List Int) (num : Int) : Option (Int × Huff) :=
  if BV.relation 32 .ule num 288 then
    match countsM lengths num.toNat with
    | none => none
    | some (counts, maxSym) =>
        let t1 : Huff := { t with counts := counts, maxSym := maxSym }
        match offsetsM counts with
        | none => some (TINF_DATA_ERROR, t1)
        | some (available, numCodes, offs) =>
            if buildCheckFails available numCodes counts then some (TINF_DATA_ERROR, t1)
            else
              let t2 : Huff := { t1 with symbols := (fillM lengths num.toNat offs t.symbols).2 }
              if BV.relation 32 .eq numCodes 1 then some (TINF_OK, singleCodeM t2)
              else some (TINF_OK, t2)
  else none

/-! ## `tinf_decode_trees` (tinflate.c:263-385) -/

/-- Three bits read
into `lengths[clcidx[i]]`. -/
def codeLengthStepM (contents : List Int) (acc : Hdr × List Int) (i : Nat) : Hdr × List Int :=
  let r := getbitsM contents acc.1 3
  (r.2, acc.2.set (StaticMemory.clcidx.getD i 0).toNat (BV.norm 8 r.1))

inductive LengthsEnd where
  /-- `return res;` with the header at that point. -/
  | error (res : Int) (h : Hdr)
  /-- `num` reached `hlit + hdist`. -/
  | done (h : Hdr) (lengths : List Int)
  deriving Repr

/-- `length` copies of `value` written at `lengths[num]`, ...: -/
def repeatLengthsM (lengths : List Int) (num length value : Int) : List Int :=
  (List.range length.toNat).foldl (fun acc j => acc.set (num.toNat + j) (BV.norm 8 value)) lengths

/-- `lt` holds the code length tree. -/
def lengthsLoopM (contents : List Int) (lt : Huff) (total : Int) :
    Nat → Int → Hdr → List Int → Option LengthsEnd
  | 0, _, _, _ => none
  | fuel + 1, num, h, lengths =>
      if BV.relation 32 .ult num total then
        match decodeSymM contents h lt with
        | none => none
        | some (sym, h1) =>
            if BV.relation 32 .slt (BV.norm 32 lt.maxSym) sym then
              some (.error TINF_DATA_ERROR h1)
            else
              let branch : Sum (Int × Hdr) (Int × Int × Hdr) :=
                if BV.relation 32 .eq sym 16 then
                  if BV.relation 32 .eq num 0 then .inl (TINF_DATA_ERROR, h1)
                  else
                    let r := getbitsBaseM contents h1 2 3
                    .inr (lenAt lengths (BV.binaryTotal 32 .sub num 1).toNat, r.1, r.2)
                else if BV.relation 32 .eq sym 17 then
                  let r := getbitsBaseM contents h1 3 3
                  .inr (0, r.1, r.2)
                else if BV.relation 32 .eq sym 18 then
                  let r := getbitsBaseM contents h1 7 11
                  .inr (0, r.1, r.2)
                else .inr (sym, 1, h1)
              match branch with
              | .inl (res, h2) => some (.error res h2)
              | .inr (value, length, h2) =>
                  if BV.relation 32 .ult (BV.binaryTotal 32 .sub total num) length then
                    some (.error TINF_DATA_ERROR h2)
                  else
                    lengthsLoopM contents lt total fuel (BV.binaryTotal 32 .add num length) h2
                      (repeatLengthsM lengths num length value)
      else some (.done h lengths)

/-- The result and the header and literal tree at an early
return (`.inl`), or (`.inr`) the header, `hlit`, `hdist`, the lengths read so
far and the code length tree, built in `lt`'s place. -/
def decodeTreesHeadM (contents : List Int) (h : Hdr) (lt : Huff) :
    Option (Sum (Int × Hdr × Huff) (Hdr × Int × Int × List Int × Huff)) :=
  let (hlit, h) := getbitsBaseM contents h 5 257
  let (hdist, h) := getbitsBaseM contents h 5 1
  let (hclen, h) := getbitsBaseM contents h 4 4
  if BV.relation 32 .ult 286 hlit || BV.relation 32 .ult 30 hdist then
    some (.inl (TINF_DATA_ERROR, h, lt))
  else
    let (h, lengths) :=
      (List.range hclen.toNat).foldl (codeLengthStepM contents) (h, List.replicate 320 0)
    match buildTreeM lt (lengths.take 19) 19 with
    | none => none
    | some (res, lt) =>
        if res ≠ TINF_OK then some (.inl (res, h, lt))
        else if BV.relation 32 .eq (BV.norm 32 lt.maxSym) (BV.norm 32 (-1)) then
          some (.inl (TINF_DATA_ERROR, h, lt))
        else some (.inr (h, hlit, hdist, lengths, lt))

def decodeTreesTailM (h : Hdr) (hlit hdist : Int) (lengths : List Int) (lt dt : Huff) :
    Option (Int × Hdr × Huff × Huff) :=
  if BV.relation 32 .eq (lenAt lengths 256) 0 then some (TINF_DATA_ERROR, h, lt, dt)
  else
    match buildTreeM lt (lengths.take hlit.toNat) hlit with
    | none => none
    | some (res, lt) =>
        if res ≠ TINF_OK then some (res, h, lt, dt)
        else
          match buildTreeM dt ((lengths.drop hlit.toNat).take hdist.toNat) hdist with
          | none => none
          | some (res, dt) => some (res, h, lt, dt)

/-- `tinf_decode_trees(d, lt, dt)` from the header `h` and the trees `lt`, `dt`:
the result, the header and the two trees after; `none` when a callee's
assertion fails. -/
def decodeTreesM (contents : List Int) (h : Hdr) (lt dt : Huff) :
    Option (Int × Hdr × Huff × Huff) :=
  match decodeTreesHeadM contents h lt with
  | none => none
  | some (.inl (res, h, lt)) => some (res, h, lt, dt)
  | some (.inr (h, hlit, hdist, lengths, lt)) =>
      match lengthsLoopM contents lt (BV.binaryTotal 32 .add hlit hdist) 320 0 h lengths with
      | none => none
      | some (.error res h) => some (res, h, lt, dt)
      | some (.done h lengths) => decodeTreesTailM h hlit hdist lengths lt dt

end LHL.Bench.Clib.Tinf.IntermediateSpecs
