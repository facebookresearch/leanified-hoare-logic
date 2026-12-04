set_option linter.unusedVariables false

namespace TinfP

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- `t->max_sym`, the signed value of its 32-bit pattern. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.Huff.maxSymValue (t : Huff) : Int := sint32 t.maxSym

/-- The arrays have their C lengths: the record fills a 305-cell block. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.Huff.WellSized (t : Huff) : Prop :=
  t.counts.length = 16 ∧ t.symbols.length = 288

/-- The memory a block step ends with. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.BlockStep.contents : BlockStep → List Int
  | .done _ contents => contents
  | .next contents => contents

@[simp] theorem upd_apply' {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (b : α) :
    upd f a v b = if b = a then v else f b := rfl

section BVL
variable {w : Nat} {a b v : Int}

theorem bv_norm (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal
theorem bv_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]
theorem bv_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]
theorem bv_mul (w : Nat) (a b : Int) : BV.binaryTotal w .mul a b = (a * b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_mul]
theorem bv_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]
theorem bv_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]
theorem bv_lshr (w : Nat) (a b : Int) :
    BV.binaryTotal w .lshr a b = a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat := by
  simp only [BV.binaryTotal, Lib.bvBinop_lshr]
theorem bv_urem (w : Nat) (a b : Int) :
    BV.binaryTotal w .urem a b = if b % 2 ^ w = 0 then 0 else a % 2 ^ w % (b % 2 ^ w) := by
  simp only [BV.binaryTotal, Lib.bvBinop_urem]; by_cases h : b % 2 ^ w = 0 <;> simp [h]
theorem bv_udiv (w : Nat) (a b : Int) :
    BV.binaryTotal w .udiv a b = if b % 2 ^ w = 0 then 0 else a % 2 ^ w / (b % 2 ^ w) := by
  simp only [BV.binaryTotal, Lib.bvBinop_udiv]; by_cases h : b % 2 ^ w = 0 <;> simp [h]
theorem bv_not (w : Nat) (a : Int) : BV.unary w .not a = 2 ^ w - 1 - a % 2 ^ w := Lib.bvUnop_not
theorem bv_eq (w : Nat) (a b : Int) :
    BV.relation w .eq a b = decide (a % 2 ^ w = b % 2 ^ w) := Lib.bvCmp_eq
theorem bv_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := Lib.bvCmp_ult
theorem bv_ule (w : Nat) (a b : Int) :
    BV.relation w .ule a b = decide (a % 2 ^ w ≤ b % 2 ^ w) := Lib.bvCmp_ule
theorem bv_slt (w : Nat) (a b : Int) :
    BV.relation w .slt a b = decide (a.bmod (2 ^ w) < b.bmod (2 ^ w)) := Lib.bvCmp_slt
theorem bv_sle (w : Nat) (a b : Int) :
    BV.relation w .sle a b = decide (a.bmod (2 ^ w) ≤ b.bmod (2 ^ w)) := Lib.bvCmp_sle

theorem norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) : BV.norm w v = v := by
  rw [bv_norm]; exact Int.emod_eq_of_lt lo hi
theorem norm_nonneg (w : Nat) (v : Int) : 0 ≤ BV.norm w v := Lib.val_nonneg _
theorem apply_range {w : Nat} {op : BvBinOp} {a b r : Int} (h : BvBinOp.apply w op a b = .ok r) :
    0 ≤ r ∧ r < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨Lib.val_nonneg _, Lib.val_lt _⟩
theorem binaryTotal_nonneg (w : Nat) (op : BvBinOp) (a b : Int) : 0 ≤ BV.binaryTotal w op a b := by
  unfold BV.binaryTotal; split
  · exact (apply_range ‹_›).1
  · exact Int.le_refl 0
theorem and_le_right (w : Nat) (a b : Int) : BV.binaryTotal w .and a b ≤ b % 2 ^ w := by
  rw [bv_and]
  have h0 : 0 ≤ b % 2 ^ w := Int.emod_nonneg _ (by have := Lib.two_pow_pos w; omega)
  have : ((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat) ≤ (b % 2 ^ w).toNat := Nat.and_le_right
  omega

end BVL

/-- Fixed-width facts on values: the operations as `Int` formulas, then `omega`. -/
macro "bv_omega" : tactic => `(tactic| first
  | (apply norm_of_range <;> first | assumption | omega | exact_mod_cast ‹_› |
      (simp only [Int.natCast_pow, Int.cast_ofNat_Int] at *; omega) | exact Int.natCast_nonneg _)
  | (simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
      bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
      sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
      Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
     repeat' split
     all_goals omega))

/-- `h'` follows `h`: same source end and destination bounds, source pointer and
`dest` moved forward, still sane. -/
def HdrAdvance (h h' : Hdr) : Prop :=
  h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧
    h'.destStart = h.destStart ∧ h'.destEnd = h.destEnd ∧ h.dest ≤ h'.dest ∧ HdrSane h'

/-- `contents'` follows `contents` by steps of the inflater on the data at `d`:
the header advanced, and below `d` (where the caller's data lie: the static
tables, the source, the destination) only the destination cells between the old
and the new `dest` changed. Above `d` lie the data structure and the arena's
scratch cells, which the steps may change. Only actual cells (`0 ≤ address`)
count: `cell` reads a negative address as cell 0, which a step writing cell 0
(`d = 0`, or `dest = 0`) would change. -/
def Advance (d : Int) (contents contents' : List Int) : Prop :=
  contents'.length = contents.length ∧ HdrAdvance (hdrOf contents d) (hdrOf contents' d) ∧
    ∀ address : Int, 0 ≤ address → address < d →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents' d).dest) →
      cell contents' address = cell contents address

/-- Number of symbols of code length `l`. -/
def countOf (L : List Nat) (l : Nat) : Nat := (L.filter (· == l)).length

/-- Number of symbols with a code. -/
def numCodes (L : List Nat) : Nat := (L.filter (· != 0)).length

/-- The symbols of code length `w`, in order. -/
def symsOfLength (L : List Nat) (w : Nat) : List Nat :=
  (List.range L.length).filter fun i => L.getD i 0 == w

/-- The symbols with a code, by code length, then by symbol: the order of
`t->symbols` (tinflate.c:159-164). -/
def sortedSyms (L : List Nat) : List Nat :=
  (List.range 15).flatMap fun l => symsOfLength L (l + 1)

/-- The fixed parameters of one call of `tinf_uncompress`. -/
structure InflateEnv where
  /-- `struct tinf_data d`, at the caller's `heap_top`. -/
  d : Int
  srcBase : Int
  src : List Int
  destBase : Int
  cap : Int
  /-- The memory right after the header is initialised (tinflate.c:572). -/
  start : List Int

end TinfP
namespace TinfP.Support
namespace Support_WriteBlockLength_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_length {contents cells : List Int} {base : Int} (nonneg : 0 ≤ base)
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

end Support_WriteBlockLength_
export Support_WriteBlockLength_ (writeBlock_length)
end TinfP.Support
namespace TinfP.Support
namespace Support_AdvanceTrans_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem advance_trans {d : Int} {first second third : List Int} (left : Advance d first second)
    (right : Advance d second third) :
    Advance d first third := by
  obtain ⟨len1, ⟨se1, src1, ds1, de1, dst1, _⟩, frame1⟩ := left
  obtain ⟨len2, ⟨se2, src2, ds2, de2, dst2, sane2⟩, frame2⟩ := right
  refine ⟨len2.trans len1, ⟨se2.trans se1, Int.le_trans src1 src2, ds2.trans ds1, de2.trans de1,
    Int.le_trans dst1 dst2, sane2⟩, ?_⟩
  intro address nonneg below outside
  rw [frame2 address nonneg below (by omega), frame1 address nonneg below (by omega)]

end Support_AdvanceTrans_
export Support_AdvanceTrans_ (advance_trans)
end TinfP.Support
namespace TinfP.Support
namespace Support_AgreeBelowSlice_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem agreeBelow_slice {left right : List Int} {bound base length : Int}
    (agree : AgreeBelow left right bound) (nonneg : 0 ≤ base) (below : base + length ≤ bound) :
    slice left base length = slice right base length ∧
      ∀ address : Int, 0 ≤ address → address < bound → cell left address = cell right address := by
  obtain ⟨sameLength, sameCells⟩ := agree
  refine ⟨?_, ?_⟩
  · unfold slice
    apply List.ext_getElem
    · simp [sameLength]
    · intro index leftBound rightBound
      simp only [List.getElem_take, List.getElem_drop]
      have inLeft : base.toNat + index < left.length := by
        simp at leftBound; omega
      have inRight : base.toNat + index < right.length := by omega
      have key := sameCells (base.toNat + index) (by simp at leftBound; omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inLeft,
        List.getElem?_eq_getElem inRight] using key
  · intro address nonnegAddress belowAddress
    unfold cell
    exact sameCells address.toNat (by omega)

end Support_AgreeBelowSlice_
export Support_AgreeBelowSlice_ (agreeBelow_slice)
end TinfP.Support
namespace TinfP.Support
namespace Support_CellWriteBlockInside_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cell_writeBlock_inside {contents cells : List Int} {base : Int} {index : Nat}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length)
    (inside : index < cells.length) :
    cell (writeBlock contents base cells) (base + index) = cells.getD index 0 := by
  have hto : (base + (index : Int)).toNat = base.toNat + index := by omega
  have htake : (contents.take base.toNat).length = base.toNat := by
    rw [List.length_take]; omega
  unfold cell writeBlock
  rw [hto, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), htake, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

end Support_CellWriteBlockInside_
export Support_CellWriteBlockInside_ (cell_writeBlock_inside)
end TinfP.Support
namespace TinfP.Support
namespace Support_CellWriteBlockOutside_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem cell_writeBlock_outside {contents cells : List Int} {base address : Int}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length)
    (addressNonneg : 0 ≤ address) (outside : address < base ∨ base + cells.length ≤ address) :
    cell (writeBlock contents base cells) address = cell contents address := by
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le addressNonneg
  simp only [cell, writeBlock, Int.toNat_natCast] at *
  simp only [List.getD_eq_getElem?_getD]
  rcases outside with h | h
  · have ha : a < b := by omega
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt ha]
  · have ha : b + cells.length ≤ a := by omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_append, List.length_take]
    congr 2
    omega

end Support_CellWriteBlockOutside_
export Support_CellWriteBlockOutside_ (cell_writeBlock_outside)
end TinfP.Support
namespace TinfP.Support
namespace Support_DataOkAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

set_option maxRecDepth 10000 in
theorem image_length : (StaticMemory.image.length : Int) = StaticMemory.firstFree := by
  decide

theorem take_eq_of_cells {n : Nat} {a b : List Int} (len : a.length = b.length)
    (same : ∀ i : Nat, i < n → cell a (i : Int) = cell b (i : Int)) :
    a.take n = b.take n := by
  apply List.ext_getElem
  · simp [len]
  · intro i h1 h2
    simp only [List.length_take] at h1 h2
    have hi := same i (by omega)
    simp only [cell, Int.toNat_natCast] at hi
    rw [List.getElem_take, List.getElem_take]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact hi

theorem dataOk_advance {state : Globals} {d : Int} {contents : List Int} (ready : DataOk state d)
    (advance : Advance d (memory state) contents) :
    DataOk (withMemory state contents) d := by
  have hmem : memory (withMemory state contents) = contents := by
    simp [memory, withMemory, Globals.putArr]
  have hvars : (withMemory state contents).vars = state.vars := rfl
  obtain ⟨hlen, ⟨hse, hsrc, hds, hde, hdest, hsane'⟩, hcells⟩ := advance
  obtain ⟨hstatic, hcap, ⟨hd1, hd2, hd3, hd4⟩, hsane, ⟨hs1, hs2, hs3, hs4⟩,
    ⟨ht1, ht2, ht3, ht4⟩, hdisj⟩ := ready
  have himg := image_length
  obtain ⟨_, _, _, hdd, _⟩ := hsane
  obtain ⟨_, _, hss', _, _⟩ := id hsane'
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true] at hdisj
  have hlen' : (contents.length : Int) = (memory state).length := by rw [hlen]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hsane', ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold StaticTables at hstatic ⊢
    rw [hmem, take_eq_of_cells (n := StaticMemory.image.length) hlen, hstatic]
    intro i hi
    apply hcells _ (by omega) (by omega)
    omega
  all_goals try simp only [hmem, hvars, PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, and_true, List.not_mem_nil, false_implies,
    implies_true]
  all_goals omega

end Support_DataOkAdvance_
export Support_DataOkAdvance_ (dataOk_advance)
end TinfP.Support
namespace TinfP.Support
namespace Support_HdrOfPutHdr_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem hdrOf_putHdr {contents : List Int} {d : Int} {h : Hdr} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) :
    hdrOf (putHdr contents d h) d = h := by
  have hlen : (contents.take d.toNat).length = d.toNat := by
    simp only [List.length_take]; unfold hdrCells at fits; omega
  have hs : slice (putHdr contents d h) d hdrCells = h.cells := by
    unfold slice putHdr writeBlock
    rw [List.append_assoc, List.drop_left' hlen, show hdrCells.toNat = h.cells.length from rfl,
      List.take_left' rfl]
  unfold hdrOf
  rw [hs]
  rfl

end Support_HdrOfPutHdr_
export Support_HdrOfPutHdr_ (hdrOf_putHdr)
end TinfP.Support
namespace TinfP.Support
namespace Support_PutHdrHdrOf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem putHdr_hdrOf {contents : List Int} {d : Int} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) :
    putHdr contents d (hdrOf contents d) = contents := by
  have hlen : d.toNat + 8 ≤ contents.length := by
    unfold hdrCells at fits; omega
  unfold putHdr hdrOf slice writeBlock
  have hdl : (contents.drop d.toNat).length = contents.length - d.toNat := List.length_drop
  have hdd : contents.drop (d.toNat + 8) = (contents.drop d.toNat).drop 8 := by
    rw [List.drop_drop]
  have h8 : hdrCells.toNat = 8 := rfl
  conv => rhs; rw [← List.take_append_drop d.toNat contents]
  rw [h8]
  simp only [Hdr.cells, List.length_cons, List.length_nil]
  rw [hdd]
  generalize contents.drop d.toNat = L at hdl ⊢
  match L, hdl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _ => simp [Hdr.ofCells]
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => simp at h; omega

end Support_PutHdrHdrOf_
export Support_PutHdrHdrOf_ (putHdr_hdrOf)
end TinfP.Support
namespace TinfP.Support
namespace Support_PutTreeTreeOf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem ofCells_cells_of_length {s : List Int} (len : s.length = 305) :
    (Huff.ofCells s).cells = s := by
  unfold Huff.ofCells Huff.cells
  have hfront : s.take 16 ++ (s.drop 16).take 288 = s.take 304 := (List.take_add ..).symm
  have hback : s.drop 304 = [s.getD 304 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 304 < s.length by omega)]
  rw [hfront, ← hback, List.take_append_drop]

theorem ofCells_wellSized {s : List Int} (len : s.length = 305) :
    (Huff.ofCells s).WellSized := by
  unfold Huff.ofCells Huff.WellSized
  simp; omega

theorem putTree_treeOf {contents : List Int} {t : Int} (nonneg : 0 ≤ t)
    (fits : t + Tree.size ≤ contents.length) :
    putTree contents t (treeOf contents t) = contents ∧ (treeOf contents t).WellSized := by
  have size : Tree.size = 305 := rfl
  have len : (slice contents t Tree.size).length = 305 := by
    unfold slice; simp [size]; omega
  refine ⟨?_, ofCells_wellSized len⟩
  unfold putTree treeOf
  rw [ofCells_cells_of_length len]
  unfold writeBlock
  rw [len]
  unfold slice
  rw [size, List.append_assoc, show Int.toNat 305 = 305 from rfl, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

end Support_PutTreeTreeOf_
export Support_PutTreeTreeOf_ (putTree_treeOf)
end TinfP.Support
namespace TinfP.Support
namespace Support_SliceWriteBlockApart_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem slice_writeBlock_apart {contents cells : List Int} {base start length : Int}
    (nonneg : 0 ≤ base) (fits : base.toNat + cells.length ≤ contents.length) (startNonneg : 0 ≤ start)
    (apart : Disjoint base cells.length start length) :
    slice (writeBlock contents base cells) start length = slice contents start length := by
  unfold slice writeBlock
  have hlen : (contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)).length
      = contents.length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, hlen]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at h1 h2
    unfold Disjoint at apart
    have hi : i < length.toNat := by omega
    have houts : start.toNat + i < base.toNat ∨ base.toNat + cells.length ≤ start.toNat + i := by
      omega
    rcases houts with hlt | hge
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1
      simp only [List.length_append, List.length_take]
      omega

end Support_SliceWriteBlockApart_
export Support_SliceWriteBlockApart_ (slice_writeBlock_apart)
end TinfP.Support
namespace TinfP.Support
namespace Support_SliceWriteBlockSelf_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_SliceWriteBlockSelf_
end TinfP.Support
namespace TinfP.Support
namespace Support_TreeOfPutTree_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_TreeOfPutTree_
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockComm_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_length' {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp [List.length_append, List.length_take, List.length_drop]
  omega

end Support_WriteBlockComm_
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockSet_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem writeBlock_set {contents cells : List Int} {base : Int} {index : Nat} {value : Int}
    (nonneg : 0 ≤ base) (inside : index < cells.length)
    (fits : base.toNat + cells.length ≤ contents.length) :
    writeBlock contents base (cells.set index value) =
      setCell (writeBlock contents base cells) (base + index) value := by
  have hidx : (base + (index : Int)).toNat = base.toNat + index := by omega
  have htake : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  unfold writeBlock setCell
  rw [hidx, List.length_set, List.append_assoc, List.append_assoc,
    List.set_append_right _ _ (by omega), htake, Nat.add_sub_cancel_left,
    List.set_append_left _ _ inside]

end Support_WriteBlockSet_
export Support_WriteBlockSet_ (writeBlock_set)
end TinfP.Support
namespace TinfP.Support
namespace Support_WriteBlockWriteBlock_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_WriteBlockWriteBlock_
end TinfP.Support
namespace TinfP.Facts
namespace Facts_RefillM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem add8 {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) :
    BV.binaryTotal 32 .add (BV.norm 32 b) 8 = b + 8 := by
  bv_omega

theorem slt_iff {b n : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) (n0 : 0 ≤ n) (n1 : n ≤ 25) :
    BV.relation 32 .slt (BV.norm 32 b) n = decide (b < n) := by
  bv_omega

/-- One pass from `bitcount ≤ 24`: eight more bits, the source pointer moved
forward by at most one inside the source, the writer untouched. -/
theorem refillStepM_facts (contents : List Int) (h : Hdr)
    (b0 : 0 ≤ h.bitcount) (b1 : h.bitcount ≤ 24) (src : h.source ≤ h.sourceEnd) :
    let h' := refillStepM contents h
    h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
      h'.bitcount = h.bitcount + 8 ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd := by
  have bits := add8 b0 (by omega)
  unfold refillStepM
  split
  next ne =>
    exact ⟨rfl, Int.le_of_lt (Int.lt_succ _),
      (show h.source + 1 ≤ h.sourceEnd by omega), bits, rfl, rfl, rfl⟩
  next => exact ⟨rfl, Int.le_refl _, src, bits, rfl, rfl, rfl⟩

theorem refillLoopM_facts (contents : List Int) {num : Int}
    (low : 0 ≤ num) (high : num ≤ 25) :
    ∀ (fuel : Nat) (h : Hdr), 0 ≤ h.bitcount → h.bitcount ≤ 32 → h.source ≤ h.sourceEnd →
      num ≤ h.bitcount + 8 * fuel →
      let h' := refillLoopM contents num fuel h
      h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
        num ≤ h'.bitcount ∧ h'.bitcount ≤ 32 ∧ h.bitcount ≤ h'.bitcount ∧
        h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd
  | 0, h, _, b1, src, enough =>
      ⟨rfl, Int.le_refl _, src, (show num ≤ h.bitcount by omega), b1, Int.le_refl _,
        rfl, rfl, rfl⟩
  | fuel + 1, h, b0, b1, src, enough => by
      rw [refillLoopM, slt_iff b0 b1 low high]
      by_cases lt : h.bitcount < num
      · rw [if_pos (by simpa using lt)]
        obtain ⟨e1, s1, s2, bc, d1, d2, d3⟩ := refillStepM_facts contents h b0 (by omega) src
        obtain ⟨f1, t1, t2, c1, c2, c3, g1, g2, g3⟩ :=
          refillLoopM_facts contents low high fuel (refillStepM contents h)
            (by omega) (by omega) (by omega) (by omega)
        exact ⟨f1.trans e1, Int.le_trans s1 t1, t2, c1, c2, by omega, g1.trans d1, g2.trans d2,
          g3.trans d3⟩
      · rw [if_neg (by simpa using lt)]
        exact ⟨rfl, Int.le_refl _, src, by omega, b1, Int.le_refl _, rfl, rfl, rfl⟩

theorem refillM_facts {contents : List Int} {h : Hdr} {num : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    let h' := refillM contents h num
    h'.sourceEnd = h.sourceEnd ∧ h.source ≤ h'.source ∧ h'.source ≤ h'.sourceEnd ∧
      num ≤ h'.bitcount ∧ h'.bitcount ≤ 32 ∧ h.bitcount ≤ h'.bitcount ∧
      h'.destStart = h.destStart ∧ h'.dest = h.dest ∧ h'.destEnd = h.destEnd :=
  refillLoopM_facts contents low high 5 h sane.1 sane.2.1 sane.2.2.1
    (by have := sane.1; omega)

end Facts_RefillM_
export Facts_RefillM_ (refillM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_GetbitsMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) :
    BV.norm w v = v := by
  exact TinfP.norm_of_range lo hi

theorem mask_eq (n : Nat) (high : n ≤ 25) :
    BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (n : Int)) 1 = 2 ^ n - 1 := by
  have all : ∀ m : Nat, m < 26 →
      BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 (m : Int)) 1 = (2 : Int) ^ m - 1 := by
    decide
  exact all n (by omega)

theorem and_le (a b : Int) (lo : 0 ≤ b) (hi : b < 2 ^ 64) :
    0 ≤ BV.binaryTotal 64 .and a b ∧ BV.binaryTotal 64 .and a b ≤ b := by
  have := TinfP.and_le_right 64 a b; rw [Int.emod_eq_of_lt lo hi] at this; exact ⟨TinfP.binaryTotal_nonneg _ _ _ _, this⟩

theorem sub_eq {x y : Int} (ylo : 0 ≤ y) (le : y ≤ x) (xhi : x < 2 ^ 32) :
    BV.binaryTotal 32 .sub x y = x - y := by
  bv_omega

theorem bits_lt (t num : Int) (low : 0 ≤ num) (high : num ≤ 25) :
    0 ≤ BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 t)
      (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 num) 1)) ∧
    BV.norm 32 (BV.binaryTotal 64 .and (BV.norm 32 t)
      (BV.binaryTotal 64 .sub (BV.binaryTotal 64 .shl 1 num) 1)) < 2 ^ num.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  have hn : n ≤ 25 := by omega
  rw [mask_eq n hn]
  have p : 2 ^ n ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) hn
  have p1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have cast : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  simp only [Int.toNat_natCast]
  rw [cast]
  obtain ⟨lo, hi⟩ := and_le (BV.norm 32 t) ((2 ^ n : Nat) - 1) (by omega) (by omega)
  rw [norm_of_range lo (by omega)]
  omega

theorem getbitsM_advance {contents : List Int} {h : Hdr} {num : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    HdrAdvance h (getbitsM contents h num).2 ∧ (getbitsM contents h num).2.dest = h.dest ∧
      0 ≤ (getbitsM contents h num).1 ∧ (getbitsM contents h num).1 < 2 ^ num.toNat := by
  obtain ⟨endEq, srcLe, srcEnd, numLe, bcHi, _, dsEq, dEq, deEq⟩ :=
    refillM_facts (contents := contents) sane low high
  obtain ⟨_, _, _, dsLe, dLe⟩ := sane
  obtain ⟨bitsLo, bitsHi⟩ := bits_lt (refillM contents h num).tag num low high
  have bc : BV.norm 32 (refillM contents h num).bitcount = (refillM contents h num).bitcount :=
    norm_of_range (by omega) (by omega)
  have bc' := sub_eq (x := (refillM contents h num).bitcount) low numLe (by omega)
  simp only [getbitsM, getbitsNoRefillM, HdrAdvance, HdrSane, bc, bc']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, bitsLo, bitsHi⟩ <;> omega

end Facts_GetbitsMAdvance_
export Facts_GetbitsMAdvance_ (getbitsM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_GetbitsBaseMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem binaryTotal_add32 (left right : Int) :
    BV.binaryTotal 32 .add left right = (left + right) % 2 ^ 32 := by
  bv_omega

theorem getbitsBaseM_advance {contents : List Int} {h : Hdr} {num base : Int} (sane : HdrSane h)
    (low : 0 ≤ num) (high : num ≤ 25) :
    HdrAdvance h (getbitsBaseM contents h num base).2 ∧
      (getbitsBaseM contents h num base).2.dest = h.dest ∧
      (0 ≤ base → base + 2 ^ num.toNat ≤ 4294967296 →
        base ≤ (getbitsBaseM contents h num base).1 ∧
          (getbitsBaseM contents h num base).1 < base + 2 ^ num.toNat) := by
  unfold getbitsBaseM
  split
  · refine ⟨⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩, rfl, ?_⟩
    intro nonneg fits
    rename_i zero
    have hnum : num = 0 := by
      have z := zero
      bv_omega
    subst hnum
    simp only [binaryTotal_add32]
    simp at fits ⊢
    rw [Int.emod_eq_of_lt nonneg (by omega)]
    omega
  · obtain ⟨adv, dest, lowR, highR⟩ := getbitsM_advance (contents := contents) sane low high
    refine ⟨adv, dest, ?_⟩
    intro nonneg fits
    show base ≤ BV.binaryTotal 32 .add base (getbitsM contents h num).1 ∧
      BV.binaryTotal 32 .add base (getbitsM contents h num).1 < base + 2 ^ num.toNat
    simp only [binaryTotal_add32]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

end Facts_GetbitsBaseMAdvance_
export Facts_GetbitsBaseMAdvance_ (getbitsBaseM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem hdrAdvance_trans' {a b c : Hdr} (ab : HdrAdvance a b) (bc : HdrAdvance b c) :
    HdrAdvance a c := by
  obtain ⟨e1, s1, ds1, de1, d1, _⟩ := ab
  obtain ⟨e2, s2, ds2, de2, d2, sane2⟩ := bc
  exact ⟨e2.trans e1, Int.le_trans s1 s2, ds2.trans ds1, de2.trans de1, Int.le_trans d1 d2, sane2⟩

theorem decodeLoopM_advance {contents : List Int} {t : Huff} :
    ∀ (fuel : Nat) (base offs len : Int) (h : Hdr) (b o : Int) (h' : Hdr),
      HdrSane h → decodeLoopM contents t fuel base offs len h = some (b, o, h') →
      HdrAdvance h h' ∧ h'.dest = h.dest := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ e; simp [decodeLoopM] at e
  | succ n ih =>
    intro base offs len h b o h' sane e
    have g := getbitsM_advance (contents := contents) (h := h) (num := 1) sane (by decide) (by decide)
    simp only [decodeLoopM] at e
    split at e
    · split at e
      · cases e
        exact ⟨g.1, g.2.1⟩
      · obtain ⟨a, d⟩ := ih _ _ _ _ _ _ _ g.1.2.2.2.2.2 e
        exact ⟨hdrAdvance_trans' g.1 a, d.trans g.2.1⟩
    · cases e

theorem norm_lt' (width : Nat) (value : Int) : BV.norm width value < 2 ^ width := by
  have bound := (BitVec.ofInt width value).isLt
  simp only [BV.norm]
  rw [show (2 : Int) ^ width = ((2 ^ width : Nat) : Int) by push_cast; rfl]
  exact Int.ofNat_lt.mpr bound

theorem decodeSymM_advance {contents : List Int} {h h' : Hdr} {t : Huff} {sym : Int}
    (sane : HdrSane h) (decoded : decodeSymM contents h t = some (sym, h')) :
    HdrAdvance h h' ∧ h'.dest = h.dest ∧ 0 ≤ sym ∧ sym < 65536 := by
  unfold decodeSymM at decoded
  split at decoded
  · cases decoded
  · rename_i base offs h1 loop
    simp only at decoded
    split at decoded
    · cases decoded
      obtain ⟨a, d⟩ := decodeLoopM_advance _ _ _ _ _ _ _ _ sane loop
      exact ⟨a, d, Int.natCast_nonneg _, norm_lt' 16 _⟩
    · cases decoded

end Facts_DecodeSymMAdvance_
export Facts_DecodeSymMAdvance_ (decodeSymM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMSome_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

theorem kraftLeft_le (t : Huff) (l : Nat) : kraftLeft t l ≤ 2 ^ l := by
  induction l with
  | zero => simp [kraftLeft]
  | succ l ih =>
      simp only [kraftLeft]
      have := count_nonneg t (l + 1)
      rw [Int.pow_succ]; omega

theorem sint32_small (n : Nat) (le : n ≤ 15) : sint32 (n : Int) = n := by
  unfold sint32
  have : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [norm_eq', this, Int.emod_eq_of_lt (by omega) (by omega)]; omega

end Facts_DecodeSymMSome_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_ReaderLocal_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_ReaderLocal_
end TinfP.Facts
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

abbrev F : ProcTable := LHL.Bench.Clib.Tinf.Specs.library.table
abbrev specs : List (PName × Contract) := LHL.Bench.Clib.Tinf.Specs.contractTable
abbrev Γ : Contracts := specContracts F specs

theorem withMemory_arrs_mem (γ : Globals) (M : List Int) : (withMemory γ M).arrs "mem" = M := by
  simp [withMemory, Globals.putArr]
theorem withMemory_vars (γ : Globals) (M : List Int) : (withMemory γ M).vars = γ.vars := rfl
theorem withMemory_withMemory (γ : Globals) (M M' : List Int) :
    withMemory (withMemory γ M) M' = withMemory γ M' := by
  simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
theorem withMemory_self (γ : Globals) : withMemory γ (memory γ) = γ := by
  cases γ; simp only [withMemory, Globals.putArr, memory, GlobalState.mk.injEq, true_and]
  funext a; simp [upd]; intro h; subst h; rfl
theorem memory_withMemory (γ : Globals) (M : List Int) : memory (withMemory γ M) = M :=
  withMemory_arrs_mem γ M
theorem withMemory_setVar (γ : Globals) (M : List Int) (x : GVar) (v : Int) :
    (withMemory γ M).setVar x v = withMemory (γ.setVar x v) M := rfl

/-- The state after a store into `mem`. -/
theorem updArr_mem (γ : Globals) (M : List Int) (l : Var → Int) (arr : List Int) :
    State.updArr ⟨withMemory γ M, l⟩ "mem" arr = ⟨withMemory γ arr, l⟩ := by
  simp only [State.updArr]; congr 1
  exact withMemory_withMemory γ M arr

/-- A read of `mem`: the cell under the bounds, a fault outside. -/
def readMem (M : List Int) (i : Int) : Except Fault Int :=
  if 0 ≤ i ∧ i.toNat < M.length then .ok (cell M i) else .error .readOutOfBounds

theorem readMem_ok {M : List Int} {i : Int} (h0 : 0 ≤ i) (h1 : i < M.length) :
    readMem M i = .ok (cell M i) := by
  unfold readMem; rw [if_pos ⟨h0, by omega⟩]

theorem ev_aread_mem {γ : Globals} {M : List Int} {l : Var → Int} {idx : Expr} :
    evalExpr (.aread "mem" idx) ⟨withMemory γ M, l⟩ =
      (evalExpr idx ⟨withMemory γ M, l⟩).bind fun i => readMem M i := by
  rw [Lib.evalExpr_aread]
  simp only [withMemory_arrs_mem, cell, List.getD_eq_getElem?_getD, readMem]

theorem ev_bvCast {σ : State} {w : Nat} {e : Expr} :
    evalExpr (.bvCast w e) σ = (evalExpr e σ).bind fun v => .ok (BV.norm w v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl
theorem ev_bvUnop {σ : State} {w : Nat} {op : BvUnOp} {e : Expr} :
    evalExpr (.bvUnop w op e) σ = (evalExpr e σ).bind fun v => .ok (BV.unary w op v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl
theorem ev_bvCmp {σ : State} {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
    evalBExpr (.bvCmp w op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => .ok (BV.relation w op v₁ v₂) :=
  Lib.evalBExpr_bvCmp

theorem ap_add {w : Nat} {a b : Int} : BvBinOp.apply w .add a b = .ok (BV.binaryTotal w .add a b) := rfl
theorem ap_sub {w : Nat} {a b : Int} : BvBinOp.apply w .sub a b = .ok (BV.binaryTotal w .sub a b) := rfl
theorem ap_mul {w : Nat} {a b : Int} : BvBinOp.apply w .mul a b = .ok (BV.binaryTotal w .mul a b) := rfl
theorem ap_and {w : Nat} {a b : Int} : BvBinOp.apply w .and a b = .ok (BV.binaryTotal w .and a b) := rfl
theorem ap_or {w : Nat} {a b : Int} : BvBinOp.apply w .or a b = .ok (BV.binaryTotal w .or a b) := rfl
theorem ap_xor {w : Nat} {a b : Int} : BvBinOp.apply w .xor a b = .ok (BV.binaryTotal w .xor a b) := rfl
theorem ap_shl {w : Nat} {a b : Int} : BvBinOp.apply w .shl a b = .ok (BV.binaryTotal w .shl a b) := rfl
theorem ap_lshr {w : Nat} {a b : Int} : BvBinOp.apply w .lshr a b = .ok (BV.binaryTotal w .lshr a b) := rfl
theorem ap_urem {w : Nat} {a b : Int} (h : b % 2 ^ w ≠ 0) :
    BvBinOp.apply w .urem a b = .ok (BV.binaryTotal w .urem a b) := by
  simp only [BV.binaryTotal, Lib.bvBinop_urem, h, if_false]
theorem ap_udiv {w : Nat} {a b : Int} (h : b % 2 ^ w ≠ 0) :
    BvBinOp.apply w .udiv a b = .ok (BV.binaryTotal w .udiv a b) := by
  simp only [BV.binaryTotal, Lib.bvBinop_udiv, h, if_false]

theorem ite_ok {ε α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (.ok a : Except ε α) else .ok b) = .ok (if c then a else b) := by
  split <;> rfl

section Steps
variable {F : ProcTable} {Γ : Contracts}

theorem lassign_seq' {g : Globals} {l : Var → Int} {x : Var} {e : Expr} {c : Cmd} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : WpD F Γ c Q ⟨g, upd l x v⟩) :
    WpD F Γ (.seq (.lassign x e) c) Q ⟨g, l⟩ := WpD.lassign_seq he k
theorem lassign' {g : Globals} {l : Var → Int} {x : Var} {e : Expr} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : Q (.ok ⟨g, upd l x v⟩)) :
    WpD F Γ (.lassign x e) Q ⟨g, l⟩ := WpD.lassign he k
theorem gassign_seq' {g : Globals} {l : Var → Int} {x : GVar} {e : Expr} {c : Cmd} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : WpD F Γ c Q ⟨g.setVar x v, l⟩) :
    WpD F Γ (.seq (.gassign x e) c) Q ⟨g, l⟩ := WpD.gassign_seq he k
theorem gassign' {g : Globals} {l : Var → Int} {x : GVar} {e : Expr} {Q : Exit → Prop}
    {v : Int} (he : evalExpr e ⟨g, l⟩ = .ok v) (k : Q (.ok ⟨g.setVar x v, l⟩)) :
    WpD F Γ (.gassign x e) Q ⟨g, l⟩ := WpD.gassign he k
theorem retv_seq' {σ : State} {e : Expr} {c : Cmd} {Q : Exit → Prop} {v : Int}
    (he : evalExpr e σ = .ok v) (k : Q (.ret (some v) σ)) : WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq_wp (.retv he k)
theorem retv' {σ : State} {e : Expr} {Q : Exit → Prop} {v : Int}
    (he : evalExpr e σ = .ok v) (k : Q (.ret (some v) σ)) : WpD F Γ (.retv e) Q σ := .retv he k
end Steps

theorem dataOk_d {γ : Globals} {d : Int} (ready : DataOk γ d) :
    0 ≤ d ∧ d + 8 ≤ (memory γ).length ∧ d + Data.size ≤ γ.vars "heap_top" ∧
      γ.vars "heap_top" ≤ (memory γ).length := by
  obtain ⟨-, -, ⟨dLow, -, dHigh, heap⟩, -⟩ := ready
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have dsize : Data.size = 618 := rfl
  refine ⟨by omega, by omega, dHigh, heap⟩

/-- A header advanced in place, `dest` kept: the memory advanced. -/
theorem advance_putHdr {contents : List Int} {d : Int} {h' : Hdr} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) (step : HdrAdvance (hdrOf contents d) h')
    (sameDest : h'.dest = (hdrOf contents d).dest) :
    Advance d contents (putHdr contents d h') := by
  have fits' : d.toNat + h'.cells.length ≤ contents.length := by
    simp only [Hdr.cells, List.length_cons, List.length_nil]; unfold hdrCells at fits; omega
  refine ⟨Support.writeBlock_length nonneg fits', ?_, ?_⟩
  · rw [Support.hdrOf_putHdr nonneg fits]; exact step
  · intro address addressNonneg below _
    exact Support.cell_writeBlock_outside nonneg fits' addressNonneg (Or.inl below)

theorem dataOk_putHdr {γ : Globals} {d : Int} {h' : Hdr} (ready : DataOk γ d)
    (adv : HdrAdvance (hdrOf (memory γ) d) h') (same : h'.dest = (hdrOf (memory γ) d).dest) :
    DataOk (withMemory γ (putHdr (memory γ) d h')) d ∧ hdrOf (putHdr (memory γ) d h') d = h' := by
  obtain ⟨d0, fits, -⟩ := dataOk_d ready
  exact ⟨Support.dataOk_advance ready (advance_putHdr d0 (by unfold hdrCells; omega) adv same),
    Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)⟩

theorem fold_sint32 (v : Int) : BV.norm 32 (v + 2147483648) - 2147483648 = sint32 v := rfl

theorem sint32_small {x : Int} (lo : 0 ≤ x) (hi : x < 2147483648) : sint32 x = x := by
  unfold sint32; bv_omega

theorem hdrAdvance_trans {a b c : Hdr} (left : HdrAdvance a b) (right : HdrAdvance b c) :
    HdrAdvance a c := by
  obtain ⟨e1, s1, ds1, de1, d1, -⟩ := left
  obtain ⟨e2, s2, ds2, de2, d2, sane⟩ := right
  exact ⟨e2.trans e1, Int.le_trans s1 s2, ds2.trans ds1, de2.trans de1, Int.le_trans d1 d2, sane⟩

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem call_void_seq' {g : Globals} {l : Var → Int} {p : PName} {args : List Expr} {c : Cmd}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ g', post (g, vs) g' → WpD F Γ c Q ⟨g', l⟩) :
    WpD F Γ (.seq (.call p args) c) Q ⟨g, l⟩ := by
  refine WpD.seq_wp (WpD.call_void hs ha hp hlen hpre fun g' hg' => ?_)
  exact k g' hg'

theorem call_void' {g : Globals} {l : Var → Int} {p : PName} {args : List Expr}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ g', post (g, vs) g' → Q (.ok ⟨g', l⟩)) :
    WpD F Γ (.call p args) Q ⟨g, l⟩ :=
  WpD.call_void hs ha hp hlen hpre k

theorem lcall_seq' {g : Globals} {l : Var → Int} {x : Var} {p : PName} {args : List Expr} {c : Cmd}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ v g', post (g, vs) v g' → WpD F Γ c Q ⟨g', upd l x v⟩) :
    WpD F Γ (.seq (.lcall x p args) c) Q ⟨g, l⟩ := by
  refine WpD.seq_wp (WpD.lcall_returning hs ha hp hlen hpre fun v g' hg' => ?_)
  exact k v g' hg'

theorem lcall' {g : Globals} {l : Var → Int} {x : Var} {p : PName} {args : List Expr}
    {Q : Exit → Prop} {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {vs : List Int} {proc : Proc}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args ⟨g, l⟩ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (g, vs))
    (k : ∀ v g', post (g, vs) v g' → Q (.ok ⟨g', upd l x v⟩)) :
    WpD F Γ (.lcall x p args) Q ⟨g, l⟩ :=
  WpD.lcall_returning hs ha hp hlen hpre k

section Stores
variable {F : ProcTable} {Γ : Contracts}

theorem store_mem_seq {γ : Globals} {M : List Int} {l : Var → Int} {idx val : Expr} {c : Cmd}
    {Q : Exit → Prop} {i v : Int}
    (hi : evalExpr idx ⟨withMemory γ M, l⟩ = .ok i) (hv : evalExpr val ⟨withMemory γ M, l⟩ = .ok v)
    (h0 : 0 ≤ i) (hlt : i < M.length) (k : WpD F Γ c Q ⟨withMemory γ (setCell M i v), l⟩) :
    WpD F Γ (.seq (.store "mem" idx val) c) Q ⟨withMemory γ M, l⟩ := by
  refine WpD.store_seq hi hv h0 (by simp only [withMemory_arrs_mem]; omega) ?_
  simp only [withMemory_arrs_mem, updArr_mem]; exact k

theorem store_mem {γ : Globals} {M : List Int} {l : Var → Int} {idx val : Expr}
    {Q : Exit → Prop} {i v : Int}
    (hi : evalExpr idx ⟨withMemory γ M, l⟩ = .ok i) (hv : evalExpr val ⟨withMemory γ M, l⟩ = .ok v)
    (h0 : 0 ≤ i) (hlt : i < M.length) (k : Q (.ok ⟨withMemory γ (setCell M i v), l⟩)) :
    WpD F Γ (.store "mem" idx val) Q ⟨withMemory γ M, l⟩ := by
  refine WpD.store hi hv h0 (by simp only [withMemory_arrs_mem]; omega) ?_
  simp only [withMemory_arrs_mem, updArr_mem]; exact k

end Stores

section Hdr
variable {M : List Int} {d : Int} {h : Hdr}

theorem putHdr_length (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : (putHdr M d h).length = M.length :=
  Support.writeBlock_length d0 (by simp [Hdr.cells]; omega)

theorem cell_putHdr_k (k : Nat) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (hk : k < 8) :
    cell (putHdr M d h) (d + k) = h.cells.getD k 0 :=
  Support.cell_writeBlock_inside d0 (by simp [Hdr.cells]; omega) (by simp [Hdr.cells]; omega)

theorem cell_putHdr0 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) d = h.source := by
  have := cell_putHdr_k (h := h) 0 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr1 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 1) = h.sourceEnd := by
  have := cell_putHdr_k (h := h) 1 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr2 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) (d + 2) = h.tag := by
  have := cell_putHdr_k (h := h) 2 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr3 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 3) = h.bitcount := by
  have := cell_putHdr_k (h := h) 3 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr4 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 4) = h.overflow := by
  have := cell_putHdr_k (h := h) 4 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr5 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 5) = h.destStart := by
  have := cell_putHdr_k (h := h) 5 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr6 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) : cell (putHdr M d h) (d + 6) = h.dest := by
  have := cell_putHdr_k (h := h) 6 d0 fits (by decide); simpa [Hdr.cells] using this
theorem cell_putHdr7 (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    cell (putHdr M d h) (d + 7) = h.destEnd := by
  have := cell_putHdr_k (h := h) 7 d0 fits (by decide); simpa [Hdr.cells] using this

theorem cell_putHdr_out {a : Int} (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (a0 : 0 ≤ a)
    (out : a < d ∨ d + 8 ≤ a) : cell (putHdr M d h) a = cell M a :=
  Support.cell_writeBlock_outside d0 (by simp [Hdr.cells]; omega) a0 (by simp [Hdr.cells]; omega)

theorem setCell_putHdr_k (k : Nat) (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) (hk : k < 8) :
    setCell (putHdr M d h) (d + k) v = writeBlock M d (h.cells.set k v) :=
  (Support.writeBlock_set (contents := M) (cells := h.cells) (index := k) (value := v) d0
    (by simp [Hdr.cells]; omega) (by simp [Hdr.cells]; omega)).symm

theorem setCell_putHdr0 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) d v = putHdr M d { h with source := v } := by
  have := setCell_putHdr_k (h := h) 0 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int, Int.add_zero] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr2 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 2) v = putHdr M d { h with tag := v } := by
  have := setCell_putHdr_k (h := h) 2 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr3 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 3) v = putHdr M d { h with bitcount := v } := by
  have := setCell_putHdr_k (h := h) 3 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr4 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 4) v = putHdr M d { h with overflow := v } := by
  have := setCell_putHdr_k (h := h) 4 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr6 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 6) v = putHdr M d { h with dest := v } := by
  have := setCell_putHdr_k (h := h) 6 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl

end Hdr

theorem writeBlock_length' {M xs : List Int} {b : Int} (fits : b.toNat + xs.length ≤ M.length) :
    (writeBlock M b xs).length = M.length := by
  unfold writeBlock; simp only [List.length_append, List.length_take, List.length_drop]; omega

theorem setCell_length (M : List Int) (a v : Int) : (setCell M a v).length = M.length :=
  List.length_set ..

/-- Side conditions of the evaluation lemmas: linear arithmetic, list lengths computed first. -/
macro "tlen0" : tactic => `(tactic| ((try simp only [setCell_length, List.length_map, List.length_range,
  List.length_set, List.length_append, List.length_cons, List.length_nil, List.length_singleton,
  Int.natCast_add]) <;> omega))

macro "tlen" : tactic => `(tactic| ((try simp (disch := tlen0) only [writeBlock_length', setCell_length,
  List.length_map, List.length_range, List.length_set, List.length_append, List.length_cons,
  List.length_nil, List.length_singleton, Int.natCast_add]) <;> omega))

macro "tdisch" : tactic => `(tactic| first
  | omega
  | ((try simp (disch := tlen) only [writeBlock_length', putHdr_length, setCell_length]) <;> tlen)
  | fail "tdisch")

/-- Evaluation of an expression or guard on a state `⟨withMemory γ M, l⟩`: the
operators as the models write them (`BV.norm`, `BV.binaryTotal`, `BV.relation`),
memory reads as `cell` under bounds that `omega` finds in the context. -/
syntax "tev" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tev $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| ((simp (disch := tdisch) only [↓ Lib.evalBExpr_not_eq, ↓ Lib.evalBExpr_and_eq_true,
      ↓ Lib.evalBExpr_and_eq_false, ↓ Lib.evalBExpr_or_eq_true, ↓ Lib.evalBExpr_or_eq_false, Lib.evalExpr_lit, Lib.evalExpr_lvar, Lib.evalExpr_gvar,
      ev_aread_mem, Lib.evalExpr_intBinop, Lib.intBinop_add, Lib.intBinop_sub, Lib.intBinop_mul,
      Lib.evalExpr_bvLit, ev_bvCast, ev_bvUnop, Lib.evalExpr_bvBinop, ap_add, ap_sub, ap_mul, ap_and,
      ap_or, ap_xor, ap_shl, ap_lshr, ap_urem, ap_udiv, ev_bvCmp, Lib.evalBExpr_intCmp, Lib.intCmp_eq,
      Lib.intCmp_ne, Lib.intCmp_lt, Lib.intCmp_le, Lib.intCmp_gt, Lib.intCmp_ge, Lib.evalBExpr_not,
      Lib.evalBExpr_and, Lib.evalBExpr_or, Lib.evalBExpr_tt, Lib.evalBExpr_ff, Lib.evalArgs_nil,
      Lib.evalArgs_cons, Lib.evalExpr_intUnop, Lib.intUnop_neg, Lib.bind_ok, Lib.ite_bind, ite_ok, readMem_ok, Lib.upd_apply, Var.mk.injEq, String.reduceEq, reduceIte,
      ite_true, ite_false, Except.ok.injEq, Int.reducePow, Int.reduceMod, Int.reduceAdd, Int.add_zero,
      Int.reduceNeg, Bool.not_true, Bool.not_false, Expr.ofNat_def, Expr.neg_def, Expr.add_def,
      Expr.sub_def, Expr.mul_def, Expr.div_def, Expr.mod_def, fold_sint32, sint32_small, putHdr_length, cell_putHdr0,
      cell_putHdr1, cell_putHdr2, cell_putHdr3, cell_putHdr4, cell_putHdr5, cell_putHdr6, cell_putHdr7,
      cell_putHdr_out, $xs,*]) <;> try rfl))

/-- A goal on fixed-width values (no hypothesis rewritten): the operations as `Int`
formulas, case splits on the signed readings, `omega`. -/
macro "bv_goal" : tactic => `(tactic| ((try simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult,
      bv_ule, bv_slt, bv_sle, Int.bmod_def, Bool.not_eq_false', Bool.not_eq_true', Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.not_false, Bool.or_eq_false_iff, Int.reducePow, Nat.reducePow, Int.cast_ofNat_Int,
      Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub, Int.reduceNeg,
      Int.zero_emod, decide_eq_decide, Bool.eq_not, ne_eq, sint32]) <;>
    (repeat' split) <;>
    (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]) <;> omega))

/-- A guard's value: `tev`, then `bv_goal`. -/
syntax "tguard" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tguard $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| (tev [$xs,*] <;> bv_goal))

/-- A store into `mem` (`store_mem_seq` or `store_mem`): index and value by `tev`, bounds by
`omega` after the lengths are rewritten. -/
syntax "tstore" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tstore $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | (apply store_mem_seq; tev [$xs,*]; tev [$xs,*]; omega;
          ((try simp (disch := tdisch) only [putHdr_length, $xs,*]); tdisch))
      | (apply store_mem; tev [$xs,*]; tev [$xs,*]; omega;
          ((try simp (disch := tdisch) only [putHdr_length, $xs,*]); tdisch))
      | fail "tstore")

/-- Header stores back into `putHdr` form. -/
macro "thdr" : tactic => `(tactic| simp (disch := tdisch) only [setCell_putHdr0, setCell_putHdr2,
  setCell_putHdr3, setCell_putHdr4, setCell_putHdr6, onOk_ok])

/-- One step of symbolic execution. -/
syntax "tstep" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tstep $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | refine WpD.seq_assoc ?_
      | refine WpD.skip_seq ?_
      | (apply lassign_seq'; tev [$xs,*])
      | (apply gassign_seq'; tev [$xs,*])
      | (tstore [$xs,*]; try thdr)
      | (apply retv_seq'; tev [$xs,*])
      | (apply lassign'; tev [$xs,*])
      | (apply gassign'; tev [$xs,*])
      | (apply retv'; tev [$xs,*])
      | refine WpD.skip ?_
      | (apply WpD.ite_true_seq; tguard [$xs,*])
      | (apply WpD.ite_false_seq; tguard [$xs,*])
      | (apply WpD.ite_true; tguard [$xs,*])
      | (apply WpD.ite_false; tguard [$xs,*])
      | fail "tstep")

/-- `tstep` as long as it applies. -/
syntax "tsteps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tsteps $[[$xs?,*]]?) => `(tactic| repeat (tstep $[[$xs?,*]]?))

/-- A call by contract (`lcall_seq'`, `call_void_seq'`, `lcall'`, `call_void'`): the contract,
the arguments by `tev`, the callee and the arity; the precondition and the continuation are
left, in that order. -/
syntax "tcall" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tcall $[[$xs?,*]]?) => do
    let xs := (xs?.map (·.getElems)).getD #[]
    `(tactic| first
      | (apply lcall_seq'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply call_void_seq'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply lcall'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | (apply call_void'; exact rfl; tev [$xs,*]; exact rfl; exact rfl)
      | fail "tcall")

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Meaning
namespace Meaning_AdlerMEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_AdlerMEq_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadBe32MEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_ReadBe32MEq_
end TinfP.Meaning
namespace TinfP.Facts
namespace Facts_BlockStepMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support

theorem norm32_eq (value : Int) : BV.norm 32 value = value % 4294967296 := by
  bv_omega

theorem sint32_eq (value : Int) :
    sint32 value = (value + 2147483648) % 4294967296 - 2147483648 := by
  simp only [sint32, norm32_eq]

/-- The cells a fold of `setCell` writes at `dest + i`, `i` in `indices`, are the only ones it
changes; it keeps the length. -/
theorem foldl_setCell_frame (f : List Int → Nat → Int) (dest : Int) (nonneg : 0 ≤ dest) :
    ∀ (indices : List Nat) (acc : List Int),
      (indices.foldl (fun acc (i : Nat) => setCell acc (dest + i) (f acc i)) acc).length =
          acc.length ∧
        ∀ address : Int, 0 ≤ address → (∀ i ∈ indices, address ≠ dest + i) →
          cell (indices.foldl (fun acc (i : Nat) => setCell acc (dest + i) (f acc i)) acc)
              address = cell acc address
  | [], acc => by simp
  | i :: rest, acc => by
      obtain ⟨len, frame⟩ := foldl_setCell_frame f dest nonneg rest
        (setCell acc (dest + i) (f acc i))
      refine ⟨by rw [List.foldl_cons, len]; simp [setCell], ?_⟩
      intro address addressNonneg apart
      simp only [List.foldl_cons]
      rw [frame address addressNonneg (fun j mem => apart j (List.mem_cons_of_mem _ mem))]
      have ne : address ≠ dest + i := apart i List.mem_cons_self
      simp only [cell, setCell]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
      have : (dest + (i : Int)).toNat ≠ address.toNat := by omega
      simp [this]

theorem copyMatchM_frame {contents : List Int} {dest offs length : Int}
    (nonneg : 0 ≤ dest) :
    (copyMatchM contents dest offs length).length = contents.length ∧
      ∀ address : Int, 0 ≤ address → ¬ (dest ≤ address ∧ address < dest + sint32 length) →
        cell (copyMatchM contents dest offs length) address = cell contents address := by
  obtain ⟨len, frame⟩ := foldl_setCell_frame
    (fun acc (i : Nat) =>
      BV.norm 8 (cell acc (dest + sint32 (BV.binaryTotal 32 .sub (i : Int) offs))))
    dest nonneg (List.range (sint32 length).toNat) contents
  refine ⟨len, fun address addressNonneg outside => frame address addressNonneg ?_⟩
  intro i mem
  have := List.mem_range.mp mem
  omega

/-- A step ending with `putHdr mid d newh` from a memory `mid` that changed only cells between
the old and the new `dest`. -/
theorem putHdr_frame {d : Int} {contents mid : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) (len : mid.length = contents.length)
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < newh.dest) →
      cell mid address = cell contents address) :
    Advance d contents (putHdr mid d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr mid d newh) d).dest) →
        cell (putHdr mid d newh) address = cell mid address ∧
          cell mid address = cell contents address) := by
  have size : Data.size = 618 := by decide
  have cellsLen : newh.cells.length = 8 := rfl
  have hdrFits : d + hdrCells ≤ mid.length := by simp only [hdrCells]; omega
  have blockFits : d.toNat + newh.cells.length ≤ mid.length := by
    simp only [hdrCells] at hdrFits; omega
  have back : hdrOf (putHdr mid d newh) d = newh := hdrOf_putHdr nonneg hdrFits
  have outside : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      cell (putHdr mid d newh) address = cell mid address := by
    intro address addressNonneg notHdr
    apply cell_writeBlock_outside nonneg blockFits addressNonneg
    simp only [hdrCells] at notHdr; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [putHdr, writeBlock_length nonneg blockFits, len]
  · rw [back]; exact advance
  · intro address addressNonneg below apart
    rw [back] at apart
    rw [outside address addressNonneg (by omega)]
    exact frame address addressNonneg apart
  · intro address addressNonneg notHdr apart
    rw [back] at apart
    exact ⟨outside address addressNonneg notHdr, frame address addressNonneg apart⟩

theorem lengthTables (s : Nat) (not29 : s ≠ 29) :
    0 ≤ StaticMemory.lengthBits.getD s 0 ∧ StaticMemory.lengthBits.getD s 0 ≤ 5 ∧
      0 ≤ StaticMemory.lengthBase.getD s 0 ∧ StaticMemory.lengthBase.getD s 0 ≤ 258 := by
  by_cases small : s < 30
  · have all : ∀ s : Nat, s < 30 → s ≠ 29 →
        0 ≤ StaticMemory.lengthBits.getD s 0 ∧ StaticMemory.lengthBits.getD s 0 ≤ 5 ∧
          0 ≤ StaticMemory.lengthBase.getD s 0 ∧ StaticMemory.lengthBase.getD s 0 ≤ 258 := by
      decide
    exact all s small not29
  · have bits : StaticMemory.lengthBits.length = 30 := rfl
    have base : StaticMemory.lengthBase.length = 30 := rfl
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show StaticMemory.lengthBits.length ≤ s by omega),
      List.getElem?_eq_none (show StaticMemory.lengthBase.length ≤ s by omega), Option.getD_none]
    decide

theorem distTables (s : Nat) :
    0 ≤ StaticMemory.distBits.getD s 0 ∧ StaticMemory.distBits.getD s 0 ≤ 13 := by
  by_cases small : s < 30
  · have all : ∀ s : Nat, s < 30 →
        0 ≤ StaticMemory.distBits.getD s 0 ∧ StaticMemory.distBits.getD s 0 ≤ 13 := by
      decide
    exact all s small
  · have bits : StaticMemory.distBits.length = 30 := rfl
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show StaticMemory.distBits.length ≤ s by omega), Option.getD_none]
    decide

theorem hdrAdvance_trans {first second third : Hdr} (left : HdrAdvance first second)
    (right : HdrAdvance second third) : HdrAdvance first third := by
  unfold HdrAdvance HdrSane at *
  omega

/-- What a step ending with `putHdr mid d newh` gives, the frame in one piece. -/
theorem conclude {d : Int} {contents mid : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) (len : mid.length = contents.length)
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < newh.dest) →
      cell mid address = cell contents address) :
    Advance d contents (putHdr mid d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr mid d newh) d).dest) →
        cell (putHdr mid d newh) address = cell contents address) := by
  obtain ⟨advance', frame'⟩ := putHdr_frame nonneg fits advance len frame
  refine ⟨advance', fun address addressNonneg notHdr apart => ?_⟩
  obtain ⟨first, second⟩ := frame' address addressNonneg notHdr apart
  rw [first, second]

/-- A step that only puts back an advanced header with the same `dest`. -/
theorem concludeDone {d : Int} {contents : List Int} {newh : Hdr}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length)
    (advance : HdrAdvance (hdrOf contents d) newh) :
    Advance d contents (putHdr contents d newh) ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr contents d newh) d).dest) →
        cell (putHdr contents d newh) address = cell contents address) :=
  conclude nonneg fits advance rfl (fun _ _ _ => rfl)

theorem blockStepM_advance {lt dt : Huff} {d : Int} {contents : List Int} {step : BlockStep}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (stepped : blockStepM lt dt d contents = some step) :
    Advance d contents step.contents ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf step.contents d).dest) →
        cell step.contents address = cell contents address) ∧
      (∀ result final, step = .done result final →
        result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  have destNonneg : 0 ≤ (hdrOf contents d).dest := by
    unfold IntermediateSpecs.Valid at destIn; unfold HdrSane at sane; omega
  unfold blockStepM at stepped
  split at stepped
  · cases stepped
  rename_i sym h1 decoded
  obtain ⟨adv1, dest1, symLo, symHi⟩ := decodeSymM_advance sane decoded
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · split at stepped
    · cases stepped
      exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
        fun _ _ eq => by cases eq; simp⟩
    · rename_i room
      cases stepped
      have adv : HdrAdvance (hdrOf contents d) { h1 with dest := h1.dest + 1 } := by
        unfold HdrAdvance HdrSane at *; simp only; omega
      have both := conclude (mid := setCell contents h1.dest (BV.norm 8 sym)) nonneg fits adv
        (by simp [setCell]) (by
          intro address addressNonneg apart
          simp only [cell, setCell]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
          have : h1.dest.toNat ≠ address.toNat := by simp only at apart; omega
          simp [this])
      exact ⟨both.1, both.2, fun _ _ eq => by cases eq⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv1).1, (concludeDone nonneg fits adv1).2,
      fun _ _ eq => by cases eq; simp⟩
  rename_i checks
  extract_lets s at stepped
  have hs : (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat = s := rfl
  clear_value s
  have sNot29 : s ≠ 29 := by
    intro is29
    apply checks
    have value : sint32 (BV.binaryTotal 32 .sub sym 257) = 29 := by
      have := Int.toNat_of_nonneg (a := sint32 (BV.binaryTotal 32 .sub sym 257))
      omega
    have lt29 : ∀ x : Int, sint32 x = 29 → BV.relation 32 .slt 28 x = true := by
      intro x hx; bv_omega
    simp only [lt29 _ value, Bool.or_true, Bool.true_or]
  obtain ⟨numLo, numHi, baseLo, baseHi⟩ := lengthTables s sNot29
  have sane1 : HdrSane h1 := adv1.2.2.2.2.2
  obtain ⟨adv2, dest2, range2⟩ := getbitsBaseM_advance (contents := contents) sane1 numLo
    (by omega) (base := StaticMemory.lengthBase.getD s 0)
  have pow : (2 : Int) ^ (StaticMemory.lengthBits.getD s 0).toNat ≤ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show (StaticMemory.lengthBits.getD s 0).toNat ≤ 5 by omega)
    have cast : (2 : Int) ^ (StaticMemory.lengthBits.getD s 0).toNat =
        ((2 ^ (StaticMemory.lengthBits.getD s 0).toNat : Nat) : Int) := by simp
    omega
  obtain ⟨lengthLo, lengthHi⟩ := range2 baseLo (by omega)
  split at stepped
  rename_i length h2 got2
  rw [got2] at adv2 dest2 lengthLo lengthHi
  simp only at adv2 dest2 lengthLo lengthHi
  have sintLength : sint32 length = length := by rw [sint32_eq]; omega
  have adv12 := hdrAdvance_trans adv1 adv2
  split at stepped
  · cases stepped
  rename_i dist h3 decoded3
  obtain ⟨adv3, dest3, distLo, distHi⟩ := decodeSymM_advance adv2.2.2.2.2.2 decoded3
  have adv13 := hdrAdvance_trans adv12 adv3
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv13).1, (concludeDone nonneg fits adv13).2,
      fun _ _ eq => by cases eq; simp⟩
  obtain ⟨dnumLo, dnumHi⟩ := distTables (sint32 dist).toNat
  obtain ⟨adv4, dest4, -⟩ := getbitsBaseM_advance (contents := contents) adv3.2.2.2.2.2 dnumLo
    (by omega) (base := StaticMemory.distBase.getD (sint32 dist).toNat 0)
  split at stepped
  rename_i offs h4 got4
  rw [got4] at adv4 dest4
  simp only at adv4 dest4
  have adv14 := hdrAdvance_trans adv13 adv4
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv14).1, (concludeDone nonneg fits adv14).2,
      fun _ _ eq => by cases eq; simp⟩
  split at stepped
  · cases stepped
    exact ⟨(concludeDone nonneg fits adv14).1, (concludeDone nonneg fits adv14).2,
      fun _ _ eq => by cases eq; simp⟩
  rename_i room
  cases stepped
  rw [sintLength] at room ⊢
  have destEq : h4.dest = (hdrOf contents d).dest := by omega
  have adv : HdrAdvance (hdrOf contents d) { h4 with dest := h4.dest + length } := by
    unfold HdrAdvance HdrSane at *; simp only; omega
  obtain ⟨copyLen, copyFrame⟩ := copyMatchM_frame (contents := contents) (offs := offs)
    (length := length) (show 0 ≤ h4.dest by omega)
  rw [sintLength] at copyFrame
  have both := conclude nonneg fits adv copyLen (by
    intro address addressNonneg apart
    apply copyFrame address addressNonneg
    simp only at apart; omega)
  exact ⟨both.1, both.2, fun _ _ eq => by cases eq⟩

end Facts_BlockStepMAdvance_
export Facts_BlockStepMAdvance_ (blockStepM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockRunAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem blockRun_advance {lt dt : Huff} {d : Int} {contents final : List Int} {result : Int}
    (nonneg : 0 ≤ d) (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (run : BlockRun lt dt d contents result final) :
    Advance d contents final ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf final d).dest) →
        cell final address = cell contents address) ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  induction run with
  | done stepped =>
      obtain ⟨adv, frame, codes⟩ := blockStepM_advance nonneg fits sane destIn stepped
      exact ⟨adv, frame, codes _ _ rfl⟩
  | @next contents middle result final stepped _ ih =>
      obtain ⟨adv, frame, _⟩ := blockStepM_advance nonneg fits sane destIn stepped
      have adv' := adv
      obtain ⟨len, ⟨_, _, ds, de, dst, sane'⟩, _⟩ := adv'
      simp only [BlockStep.contents] at adv frame len ds de dst sane'
      have fits' : d + Data.size ≤ middle.length := by omega
      have destIn' : Valid middle (hdrOf middle d).destStart
          ((hdrOf middle d).destEnd - (hdrOf middle d).destStart) := by
        obtain ⟨v1, v2, v3⟩ := destIn
        exact ⟨by omega, by omega, by rw [ds, de, len]; exact v3⟩
      obtain ⟨adv2, frame2, codes⟩ := ih fits' sane' destIn'
      have dst2 := adv2.2.1.2.2.2.2.1
      refine ⟨Support.advance_trans adv adv2, ?_, codes⟩
      intro address nonneg' outsideHdr outside
      rw [frame2 address nonneg' outsideHdr (by omega), frame address nonneg' outsideHdr (by omega)]

end Facts_BlockRunAdvance_
export Facts_BlockRunAdvance_ (blockRun_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BuildTreeM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace BuildTreeMFacts

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := by
  have hpos : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hne : (2 ^ width : Int) ≠ 0 := Int.ne_of_gt hpos
  unfold BV.relation
  have key : BitVec.ofInt width left = BitVec.ofInt width right ↔
      left % 2 ^ width = right % 2 ^ width := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofInt] at this
      have h1 := Int.emod_nonneg left hne
      have h2 := Int.emod_nonneg right hne
      push_cast at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      push_cast
      rw [h]
  show (BitVec.ofInt width left == BitVec.ofInt width right) = _
  by_cases hc : left % 2 ^ width = right % 2 ^ width
  · simp [key.mpr hc, hc]
  · simp only [hc, decide_false]
    simpa using fun h => hc (key.mp h)

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (init : β), P init → (∀ acc x, P acc → P (f acc x)) → P (l.foldl f init)
  | [], _, h0, _ => h0
  | x :: l, init, h0, step => foldl_inv P f l (f init x) (step init x h0) step

theorem sum_nonneg : ∀ (l : List Int), (∀ k, 0 ≤ l.getD k 0) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: l, h => by
      have ha := h 0
      have hl := sum_nonneg l (fun k => by simpa using h (k + 1))
      simp at ha ⊢; omega

theorem getD_le_sum : ∀ (l : List Int), (∀ k, 0 ≤ l.getD k 0) → ∀ k, l.getD k 0 ≤ l.sum
  | [], _, k => by simp
  | a :: l, h, k => by
      have ha : 0 ≤ a := by simpa using h 0
      have hl := sum_nonneg l (fun k => by simpa using h (k + 1))
      have hn : ∀ k, 0 ≤ l.getD k 0 := fun k => by simpa using h (k + 1)
      cases k with
      | zero => simp at ha ⊢; omega
      | succ k =>
          have := getD_le_sum l hn k
          simp only [List.getD_cons_succ, List.sum_cons] at this ⊢; omega

theorem sum_set : ∀ (l : List Int) (k : Nat) (v : Int), k < l.length →
    (l.set k v).sum = l.sum - l.getD k 0 + v
  | [], _, _, h => by simp at h
  | a :: l, 0, v, _ => by simp; omega
  | a :: l, k + 1, v, h => by
      have := sum_set l k v (by simpa using h)
      simp [this]; omega

theorem sum_range_getD : ∀ (l : List Int),
    ((List.range l.length).map (fun k => l.getD k 0)).sum = l.sum
  | [] => by simp
  | a :: l => by
      have ih := sum_range_getD l
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
        List.sum_cons]
      have : ((fun k => (a :: l).getD k 0) ∘ Nat.succ) = fun k => l.getD k 0 := by
        funext k; simp
      rw [this, ih]; simp

theorem getD_add_le_sum (l : List Int) (h : ∀ k, 0 ≤ l.getD k 0) (i j : Nat) (ne : i ≠ j) :
    l.getD i 0 + l.getD j 0 ≤ l.sum := by
  by_cases hi : i < l.length
  · have hs := sum_set l i 0 hi
    have hn : ∀ k, 0 ≤ (l.set i 0).getD k 0 := by
      intro k
      by_cases hk : i = k
      · subst hk; simp [List.getD_eq_getElem?_getD, hi]
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hk] using h k
    have := getD_le_sum _ hn j
    have hj : (l.set i 0).getD j 0 = l.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne ne]
    omega
  · have : l.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
    have := getD_le_sum l h j
    omega

def CountInv (n : Nat) (counts : List Int) (maxSym : Int) : Prop :=
  counts.length = 16 ∧ (∀ k, 0 ≤ counts.getD k 0) ∧ counts.getD 0 0 = 0 ∧ counts.sum ≤ n ∧
    (maxSym = 4294967295 ∨ (0 ≤ maxSym ∧ maxSym < n)) ∧ (maxSym ≠ 4294967295 → 1 ≤ counts.sum)

theorem countsM_inv (lengths : List Int) (num : Nat) (hnum : num ≤ 288)
    (small : ∀ i, i < num → lenAt lengths i ≤ 15) :
    ∀ n, n ≤ num → ∀ counts maxSym,
      (List.range n).foldl (countStepM lengths) (some (List.replicate 16 0, BV.norm 32 (-1))) =
        some (counts, maxSym) → CountInv n counts maxSym := by
  intro n
  induction n with
  | zero =>
      intro _ counts maxSym h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, ?_, ?_, by simp, Or.inl (by rw [norm_eq]; decide), ?_⟩
      · intro k; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
      · simp
      · intro hne; exact absurd (by rw [norm_eq]; decide) hne
  | succ n ih =>
      intro hn counts maxSym h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range n).foldl (countStepM lengths)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with
      | none => rw [hacc] at h; simp [countStepM] at h
      | some acc =>
        obtain ⟨c, m⟩ := acc
        obtain ⟨hlen, hnn, h0, hsum, hm, hm1⟩ := ih (by omega) c m hacc
        rw [hacc] at h
        have hl0 : 0 ≤ lenAt lengths n := by
          unfold lenAt; rw [norm_eq]; exact Int.emod_nonneg _ (by decide)
        have hl15 := small n (by omega)
        simp only [countStepM] at h
        split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hlen, hnn, h0, by omega, ?_, hm1⟩
            rcases hm with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨hm.1, by omega⟩
          · rename_i hne
            rw [relation_eq] at hne
            have hl1 : lenAt lengths n ≠ 0 := by intro e; rw [e] at hne; simp at hne
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hk : (lenAt lengths n).toNat < c.length := by omega
            have hck := getD_le_sum c hnn (lenAt lengths n).toNat
            have hc0 := hnn (lenAt lengths n).toNat
            have hval : BV.binaryTotal 16 .add (BV.norm 16 (c.getD (lenAt lengths n).toNat 0)) 1 =
                c.getD (lenAt lengths n).toNat 0 + 1 := by
              rw [binaryTotal_add, norm_eq, small_mod hc0 (by omega),
                small_mod (by omega) (by omega)]
            rw [hval]
            have hs := sum_set c (lenAt lengths n).toNat (c.getD (lenAt lengths n).toNat 0 + 1) hk
            have hsn := sum_nonneg c hnn
            have hmn : BV.norm 32 (n : Int) = n := by
              rw [norm_eq]; exact small_mod (by omega) (by omega)
            rw [hmn]
            refine ⟨by simp [hlen], ?_, ?_, by omega, Or.inr ⟨by omega, by omega⟩, fun _ => by omega⟩
            · intro k
              by_cases e : (lenAt lengths n).toNat = k
              · subst e
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]
                rw [List.getD_eq_getElem?_getD] at hc0
                omega
              · simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne e] using hnn k
            · have e : (lenAt lengths n).toNat ≠ 0 := by omega
              simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne e] using h0
        · simp at h

theorem count_nonneg (h : Huff) (l : Nat) : 0 ≤ h.count l := by
  unfold Huff.count; rw [norm_eq]; exact Int.emod_nonneg _ (by decide)

theorem kraftLeft_le (h : Huff) : ∀ l, kraftLeft h l ≤ ((2 ^ l : Nat) : Int)
  | 0 => by simp [kraftLeft]
  | l + 1 => by
      have ih := kraftLeft_le h l
      have hc := count_nonneg h (l + 1)
      simp only [kraftLeft]
      rw [Nat.pow_succ]
      generalize 2 ^ l = P at *
      push_cast
      omega

theorem kraftLeft_le15 (h : Huff) (l : Nat) (hl : l ≤ 15) : kraftLeft h l ≤ 32768 := by
  have h1 := kraftLeft_le h l
  have h2 : 2 ^ l ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hl
  generalize 2 ^ l = P at *
  have : (P : Int) ≤ 32768 := by simp at h2; omega
  omega

def offStep (counts : List Int) (acc : Option (Int × Int × List Int)) (i : Nat) :
    Option (Int × Int × List Int) :=
  match acc with
  | none => none
  | some (available, numCodes, offs) =>
      let used := BV.norm 16 (counts.getD i 0)
      if BV.relation 32 .ult available used then none
      else
        some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
          BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes))

theorem offsetsM_eq (counts : List Int) :
    offsetsM counts = (List.range 16).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) :=
  rfl

theorem offsets_inv (h : Huff) (counts : List Int) (hc : h.counts = counts)
    (nonneg : ∀ k, 0 ≤ counts.getD k 0) (bnd : ∀ k, counts.getD k 0 ≤ 288)
    (c0 : counts.getD 0 0 = 0) :
    ∀ n, n ≤ 15 → ∀ a nc offs,
      (List.range (n + 1)).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) =
        some (a, nc, offs) →
      a = 2 * kraftLeft h n ∧ nc = ((List.range (n + 1)).map (fun k => counts.getD k 0)).sum ∧
        0 ≤ nc ∧ nc ≤ 288 * (n + 1) ∧ (∀ l, l ≤ n → 0 ≤ kraftLeft h l) := by
  intro n
  induction n with
  | zero =>
      intro _ a nc offs H
      have c0' : counts[0]?.getD 0 = 0 := by simpa [List.getD_eq_getElem?_getD] using c0
      simp [offStep, c0', norm_eq, relation_ult, binaryTotal_mul, binaryTotal_sub,
        binaryTotal_add] at H
      obtain ⟨rfl, rfl, rfl⟩ := H
      refine ⟨by simp [kraftLeft], by simp [c0'], by omega, by omega, ?_⟩
      intro l hl
      have : l = 0 := by omega
      subst this; simp [kraftLeft]
  | succ n ih =>
      intro hn a nc offs H
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at H
      cases hacc : (List.range (n + 1)).foldl (offStep counts)
          (some (1, 0, List.replicate 16 0)) with
      | none => rw [hacc] at H; simp [offStep] at H
      | some acc =>
        obtain ⟨a0, nc0, offs0⟩ := acc
        obtain ⟨ha, hnc, hnc0, hnc1, hK⟩ := ih (by omega) a0 nc0 offs0 hacc
        rw [hacc] at H
        have hu0 := nonneg (n + 1)
        have hu1 := bnd (n + 1)
        have hu : BV.norm 16 (counts.getD (n + 1) 0) = counts.getD (n + 1) 0 := by
          rw [norm_eq]; exact small_mod hu0 (by omega)
        have hcnt : h.count (n + 1) = counts.getD (n + 1) 0 := by
          unfold Huff.count; rw [hc, hu]
        have hKb := kraftLeft_le15 h n (by omega)
        have hK0 := hK n (by omega)
        simp only [offStep, hu] at H
        split at H
        · simp at H
        · rename_i hnot
          rw [relation_ult] at hnot
          simp only [decide_eq_true_eq] at hnot
          rw [small_mod (by omega) (by omega), small_mod hu0 (by omega)] at hnot
          simp only [Option.some.injEq, Prod.mk.injEq] at H
          obtain ⟨rfl, rfl, rfl⟩ := H
          rw [binaryTotal_mul, binaryTotal_sub, binaryTotal_add,
            small_mod (v := a0 - counts.getD (n + 1) 0) (by omega) (by omega),
            small_mod (by omega) (by omega), small_mod (by omega) (by omega)]
          have hk1 : kraftLeft h (n + 1) = 2 * kraftLeft h n - h.count (n + 1) := rfl
          refine ⟨by omega, ?_, by omega, by omega, ?_⟩
          · rw [List.range_succ, List.map_append, List.sum_append, ← hnc]; simp
          · intro l hl
            by_cases e : l = n + 1
            · subst e; omega
            · exact hK l (by omega)

theorem fillM_length (lengths : List Int) (num : Nat) (offs symbols : List Int) :
    (fillM lengths num offs symbols).2.length = symbols.length := by
  unfold fillM
  apply foldl_inv (fun acc : List Int × List Int => acc.2.length = symbols.length)
  · rfl
  · intro acc x h
    unfold fillStepM
    dsimp only
    split
    · exact h
    · simp [h]

theorem sint32_minus_one : sint32 4294967295 = -1 := by
  unfold sint32; rw [norm_eq]; rfl

theorem sint32_small {m : Int} (h0 : 0 ≤ m) (h1 : m < 288) : sint32 m = m := by
  unfold sint32; rw [norm_eq, small_mod (by omega) (by omega)]; omega

theorem ok_ne_error : TINF_OK ≠ TINF_DATA_ERROR := by decide

end BuildTreeMFacts

open BuildTreeMFacts in
theorem buildTreeM_facts {t t' : Huff} {lengths : List Int} {num result : Int}
    (sized : t.WellSized) (low : 0 ≤ num) (high : num ≤ 288)
    (small : ∀ i, i < num.toNat → lenAt lengths i ≤ 15)
    (built : buildTreeM t lengths num = some (result, t')) :
    (result = TINF_OK ∨ result = TINF_DATA_ERROR) ∧ t'.WellSized ∧
      (result = TINF_OK → -1 ≤ t'.maxSymValue ∧ t'.maxSymValue < num ∧
        (BV.relation 32 .eq (BV.norm 32 t'.maxSym) (BV.norm 32 (-1)) = false → Decodable t')) := by
  have hnum : num.toNat ≤ 288 := by omega
  unfold buildTreeM at built
  split at built
  case isFalse => exact absurd built (by simp)
  cases hc : countsM lengths num.toNat with
  | none => rw [hc] at built; simp at built
  | some cm =>
    obtain ⟨counts, maxSym⟩ := cm
    rw [hc] at built
    obtain ⟨hlen, hnn, h0, hsum, hm, hm1⟩ :=
      countsM_inv lengths num.toNat hnum small num.toNat (Nat.le_refl _) counts maxSym hc
    have hbnd : ∀ k, counts.getD k 0 ≤ 288 := fun k => by
      have := getD_le_sum counts hnn k; omega
    have hms : -1 ≤ sint32 maxSym ∧ sint32 maxSym < num := by
      rcases hm with hm | hm
      · rw [hm, sint32_minus_one]; omega
      · rw [sint32_small hm.1 (by omega)]; omega
    have hrel : BV.relation 32 .eq (BV.norm 32 maxSym) (BV.norm 32 (-1)) = false →
        1 ≤ counts.sum := by
      intro e
      apply hm1
      intro e'
      rw [e'] at e
      revert e
      decide
    have syms : ∀ offs, (fillM lengths num.toNat offs t.symbols).2.length = 288 := by
      intro offs; rw [fillM_length]; exact sized.2
    have hsum16 : ((List.range 16).map (fun k => counts.getD k 0)).sum = counts.sum := by
      rw [← hlen]; exact sum_range_getD counts
    simp only at built
    cases ho : offsetsM counts with
    | none =>
        rw [ho] at built
        simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        exact ⟨Or.inr rfl, ⟨hlen, sized.2⟩, fun e => absurd e ok_ne_error.symm⟩
    | some o =>
      obtain ⟨avail, nc, offs⟩ := o
      rw [ho] at built
      simp only at built
      let t2 : Huff := ⟨counts, (fillM lengths num.toNat offs t.symbols).2, maxSym⟩
      obtain ⟨ha, hnc, hnc0, _, hK⟩ :=
        offsets_inv t2 counts rfl hnn hbnd h0 15 (by omega) avail nc offs
          (by rw [← offsetsM_eq]; exact ho)
      have hncs : nc = counts.sum := by rw [hnc, hsum16]
      have hKb := kraftLeft_le15 t2 15 (by omega)
      split at built
      · simp only [Option.some.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl⟩ := built
        exact ⟨Or.inr rfl, ⟨hlen, sized.2⟩, fun e => absurd e ok_ne_error.symm⟩
      · rename_i hcheck
        simp only [buildCheckFails, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          not_or, not_and] at hcheck
        obtain ⟨hc1, hc2⟩ := hcheck
        rw [relation_ult, relation_ult, small_mod (by omega) (by omega),
          small_mod (by omega) (by omega)] at hc1
        rw [relation_eq, relation_eq, small_mod (by omega) (by omega), norm_eq,
          small_mod (hnn 1) (by have := hbnd 1; omega)] at hc2
        simp only [decide_eq_true_eq] at hc1 hc2
        have hK15 := hK 15 (by omega)
        have hc1' : nc ≤ 1 ∨ avail = 0 := by
          by_cases e : 1 < nc
          · right
            have := hc1 (by omega)
            omega
          · left; omega
        split at built
        · rename_i hone
          rw [relation_eq, small_mod (by omega) (by omega)] at hone
          simp only [decide_eq_true_eq] at hone
          have hc1v : counts.getD 1 0 = 1 := by
            have := hc2 (by omega)
            simp only [decide_eq_false_iff_not, Classical.not_not] at this
            have := hnn 1
            have := hbnd 1
            omega
          have hz : ∀ k, k ≠ 1 → counts.getD k 0 = 0 := by
            intro k hk
            have := getD_add_le_sum counts hnn k 1 hk
            have := hnn k
            omega
          simp only [Option.some.injEq, Prod.mk.injEq] at built
          obtain ⟨rfl, rfl⟩ := built
          have hcnt : ∀ l, (singleCodeM t2).count l = if l = 1 then 2 else 0 := by
            intro l
            show BV.norm 16 ((counts.set 1 2).getD l 0) = _
            by_cases e : l = 1
            · subst e
              simp [List.getD_eq_getElem?_getD, hlen]
              rw [norm_eq]; rfl
            · rw [if_neg e]
              have := hz l e
              rw [List.getD_eq_getElem?_getD] at this
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), this, norm_eq]
              rfl
          have hkr : ∀ l, kraftLeft (singleCodeM t2) l = if l = 0 then 1 else 0 := by
            intro l
            induction l with
            | zero => rfl
            | succ l ih =>
                rcases l with _ | l
                · simp [kraftLeft, hcnt]
                · simp only [kraftLeft] at ih ⊢
                  rw [ih, hcnt]
                  simp
          refine ⟨Or.inl rfl, ⟨by simp [singleCodeM, hlen], by simp [singleCodeM, syms]⟩,
            fun _ => ⟨hms.1, hms.2, fun _ => ?_⟩⟩
          refine ⟨fun l _ => by rw [hkr]; split <;> omega, by rw [hkr]; rfl, ?_⟩
          show ((List.range 15).map fun l => (singleCodeM t2).count (l + 1)).sum ≤ 288
          rw [List.map_congr_left (fun l _ => hcnt (l + 1))]
          simp [List.range_succ]
        · rename_i hone
          rw [relation_eq, small_mod (by omega) (by omega)] at hone
          simp only [decide_eq_true_eq] at hone
          simp only [Option.some.injEq, Prod.mk.injEq] at built
          obtain ⟨rfl, rfl⟩ := built
          refine ⟨Or.inl rfl, ⟨hlen, syms offs⟩, fun _ => ⟨hms.1, hms.2, fun e => ?_⟩⟩
          have h1 := hrel e
          have havail : avail = 0 := by omega
          have hz : kraftLeft t2 15 = 0 := by omega
          refine ⟨hK, hz, ?_⟩
          have hmap : (List.range 15).map (fun l => t2.count (l + 1)) =
              (List.range 15).map (fun l => counts.getD (l + 1) 0) := by
            apply List.map_congr_left
            intro l _
            show BV.norm 16 (counts.getD (l + 1) 0) = _
            rw [norm_eq, small_mod (hnn _) (by have := hbnd (l + 1); omega)]
          rw [hmap]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons] at hsum16
          have : ((fun k => counts.getD k 0) ∘ Nat.succ) = fun l => counts.getD (l + 1) 0 := rfl
          rw [this] at hsum16
          omega

end Facts_BuildTreeM_
export Facts_BuildTreeM_ (buildTreeM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeTreesM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem norm_eq32 (value : Int) : BV.norm 32 value = value % 4294967296 :=
  norm_eqw 32 value

theorem norm_eq8 (value : Int) : BV.norm 8 value = value % 256 :=
  norm_eqw 8 value

theorem rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

theorem rel_slt32 (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h := by
  unfold HdrAdvance; exact ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem hdrAdvance_trans {h1 h2 h3 : Hdr} (a : HdrAdvance h1 h2) (b : HdrAdvance h2 h3) :
    HdrAdvance h1 h3 := by
  unfold HdrAdvance at *
  obtain ⟨a1, a2, a3, a4, a5, _⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  exact ⟨by rw [b1, a1], by omega, by rw [b3, a3], by rw [b4, a4], by omega, b6⟩

theorem hdrAdvance_sane {h1 h2 : Hdr} (a : HdrAdvance h1 h2) : HdrSane h2 := a.2.2.2.2.2

/-- Every length is in `[0, 15]`. -/
def Small (l : List Int) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ 15

theorem small_set {l : List Int} (s : Small l) (i : Nat) {v : Int} (v0 : 0 ≤ v)
    (v1 : v ≤ 15) : Small (l.set i v) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | hx
  · exact s x hx
  · subst hx; exact ⟨v0, v1⟩

theorem small_take {l : List Int} (s : Small l) (n : Nat) : Small (l.take n) :=
  fun x hx => s x (List.mem_of_mem_take hx)

theorem small_drop {l : List Int} (s : Small l) (n : Nat) : Small (l.drop n) :=
  fun x hx => s x (List.mem_of_mem_drop hx)

theorem getD_small {l : List Int} (s : Small l) (i : Nat) :
    0 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 15 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp
  | some x => simpa using s x (List.mem_of_getElem? hx)

theorem lenAt_small {l : List Int} (s : Small l) (i : Nat) :
    0 ≤ lenAt l i ∧ lenAt l i ≤ 15 := by
  have := getD_small s i
  unfold lenAt
  rw [norm_eq8, Int.emod_eq_of_lt (by omega) (by omega)]
  exact this

theorem small_replicate (n : Nat) : Small (List.replicate n 0) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  decide

theorem codeLengths_facts (contents : List Int) :
    ∀ (l : List Nat) (h : Hdr) (lengths : List Int), HdrSane h → Small lengths →
      HdrAdvance h (l.foldl (codeLengthStepM contents) (h, lengths)).1 ∧
        (l.foldl (codeLengthStepM contents) (h, lengths)).1.dest = h.dest ∧
        Small (l.foldl (codeLengthStepM contents) (h, lengths)).2
  | [], h, lengths, sane, small => ⟨hdrAdvance_refl sane, rfl, small⟩
  | i :: l, h, lengths, sane, small => by
      obtain ⟨a1, a2, a3, a4⟩ := getbitsM_advance (contents := contents) (num := 3) sane
        (by decide) (by decide)
      have e : BV.norm 8 (getbitsM contents h 3).1 = (getbitsM contents h 3).1 := by
        rw [norm_eq8]; exact Int.emod_eq_of_lt a3 (by simp at a4; omega)
      have small' : Small (codeLengthStepM contents (h, lengths) i).2 := by
        simp only [codeLengthStepM]
        rw [e]
        exact small_set small _ a3 (by simp at a4; omega)
      obtain ⟨b1, b2, b3⟩ := codeLengths_facts contents l _ _ (hdrAdvance_sane a1) small'
      exact ⟨hdrAdvance_trans a1 b1, b2.trans a2, b3⟩

theorem repeat_small (num value : Int) (v0 : 0 ≤ value) (v1 : value ≤ 15) :
    ∀ (l : List Nat) (lengths : List Int), Small lengths →
      Small (l.foldl (fun acc j => acc.set (num.toNat + j) (BV.norm 8 value)) lengths)
  | [], _, small => small
  | j :: l, lengths, small => by
      have e : BV.norm 8 value = value := by
        rw [norm_eq8]; exact Int.emod_eq_of_lt v0 (by omega)
      simp only [List.foldl_cons]
      apply repeat_small num value v0 v1 l
      rw [e]
      exact small_set small _ v0 v1

theorem repeatLengthsM_small {lengths : List Int} (small : Small lengths) (num length value : Int)
    (v0 : 0 ≤ value) (v1 : value ≤ 15) : Small (repeatLengthsM lengths num length value) :=
  repeat_small num value v0 v1 _ lengths small

theorem countsM_maxSym (lengths : List Int) :
    ∀ (k : Nat) {counts : List Int} {m : Int}, countsM lengths k = some (counts, m) →
      (∀ i, i < k → lenAt lengths i = 0) ∨ ∃ j : Nat, j < k ∧ m = BV.norm 32 (j : Int)
  | 0, _, _, _ => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1, counts, m, hc => by
      unfold countsM at hc
      rw [List.range_succ, List.foldl_append] at hc
      simp only [List.foldl_cons, List.foldl_nil] at hc
      rcases hprev : (List.range k).foldl (countStepM lengths)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with _ | ⟨c0, m0⟩
      · rw [hprev] at hc; simp [countStepM] at hc
      · rw [hprev] at hc
        have ih := countsM_maxSym lengths k (counts := c0) (m := m0) hprev
        simp only [countStepM] at hc
        have l0 : 0 ≤ lenAt lengths k := by unfold lenAt; rw [norm_eq8]; omega
        have l1 : lenAt lengths k < 256 := by unfold lenAt; rw [norm_eq8]; omega
        split at hc
        · split at hc
          · rename_i h2
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, rfl⟩ := hc
            rw [rel_eq32] at h2
            simp at h2
            have z : lenAt lengths k = 0 := by omega
            rcases ih with h | ⟨j, hj, e⟩
            · left; intro i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
              · exact h i hi
              · rw [hi]; exact z
            · right; exact ⟨j, by omega, e⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, rfl⟩ := hc
            right; exact ⟨k, by omega, rfl⟩
        · simp at hc

theorem buildTreeM_maxSym {t t' : Huff} {lengths : List Int} {num : Int}
    (low : 0 ≤ num) (high : num ≤ 288) (built : buildTreeM t lengths num = some (TINF_OK, t'))
    (nz : ∃ i, i < num.toNat ∧ lenAt lengths i ≠ 0) :
    BV.relation 32 .eq (BV.norm 32 t'.maxSym) (BV.norm 32 (-1)) = false := by
  unfold buildTreeM at built
  split at built
  · rcases hc : countsM lengths num.toNat with _ | ⟨counts, m⟩
    · rw [hc] at built; simp at built
    · rw [hc] at built
      have hm : t'.maxSym = m := by
        simp only at built
        split at built
        · simp [TINF_OK, TINF_DATA_ERROR] at built
        · split at built
          · simp [TINF_OK, TINF_DATA_ERROR] at built
          · split at built
            · simp only [Option.some.injEq, Prod.mk.injEq] at built
              rw [← built.2]; rfl
            · simp only [Option.some.injEq, Prod.mk.injEq] at built
              rw [← built.2]
      rcases countsM_maxSym lengths num.toNat hc with h | ⟨j, hj, e⟩
      · obtain ⟨i, hi, hne⟩ := nz
        exact absurd (h i hi) hne
      · rw [hm, e, rel_eq32, norm_eq32, norm_eq32, norm_eq32]
        simp
        omega
  · simp at built

theorem head_facts {contents : List Int} {h : Hdr} {lt : Huff}
    {r : Sum (Int × Hdr × Huff) (Hdr × Int × Int × List Int × Huff)}
    (sane : HdrSane h) (ltSized : lt.WellSized) (head : decodeTreesHeadM contents h lt = some r) :
    match r with
    | .inl (res, h', lt') => HdrAdvance h h' ∧ h'.dest = h.dest ∧ res = TINF_DATA_ERROR ∧ lt'.WellSized
    | .inr (h', hlit, hdist, lengths, lt') =>
        HdrAdvance h h' ∧ h'.dest = h.dest ∧ 257 ≤ hlit ∧ hlit < 289 ∧ 1 ≤ hdist ∧ hdist < 33 ∧
          Small lengths ∧ lt'.WellSized ∧ 0 ≤ BV.norm 32 lt'.maxSym ∧ BV.norm 32 lt'.maxSym ≤ 18 := by
  unfold decodeTreesHeadM at head
  obtain ⟨a1, a2, a3⟩ := getbitsBaseM_advance (contents := contents) (num := 5) (base := 257) sane
    (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := getbitsBaseM_advance (contents := contents) (num := 5) (base := 1)
    (hdrAdvance_sane a1) (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := getbitsBaseM_advance (contents := contents) (num := 4) (base := 4)
    (hdrAdvance_sane b1) (by decide) (by decide)
  simp only at head
  generalize getbitsBaseM contents h 5 257 = g1 at head a1 a2 a3 b1 b2 b3 c1 c2 c3
  generalize getbitsBaseM contents g1.2 5 1 = g2 at head b1 b2 b3 c1 c2 c3
  generalize getbitsBaseM contents g2.2 4 4 = g3 at head c1 c2 c3
  obtain ⟨d1, d2, d3⟩ := codeLengths_facts contents (List.range g3.1.toNat) g3.2
    (List.replicate 320 0) (hdrAdvance_sane c1) (small_replicate 320)
  generalize List.foldl (codeLengthStepM contents) (g3.2, List.replicate 320 0)
    (List.range g3.1.toNat) = F at head d1 d2 d3
  have adv : HdrAdvance h F.1 := hdrAdvance_trans (hdrAdvance_trans (hdrAdvance_trans a1 b1) c1) d1
  have dest : F.1.dest = h.dest := by rw [d2, c2, b2, a2]
  have adv3 : HdrAdvance h g3.2 := hdrAdvance_trans (hdrAdvance_trans a1 b1) c1
  have dest3 : g3.2.dest = h.dest := by rw [c2, b2, a2]
  split at head
  · simp only [Option.some.injEq] at head
    subst head
    exact ⟨adv3, dest3, rfl, ltSized⟩
  · rcases hb : buildTreeM lt (List.take 19 F.2) 19 with _ | ⟨res, lt1⟩
    · rw [hb] at head; simp at head
    · rw [hb] at head
      obtain ⟨e1, e2, e3⟩ := buildTreeM_facts ltSized (by decide) (by decide)
        (fun i _ => (lenAt_small (small_take d3 19) i).2) hb
      simp only at head
      split at head
      · simp only [Option.some.injEq] at head
        subst head
        rcases e1 with e1 | e1
        · contradiction
        · exact ⟨adv, dest, e1, e2⟩
      · rename_i ok
        have ok : res = TINF_OK := by simpa using ok
        split at head
        · simp only [Option.some.injEq] at head
          subst head
          exact ⟨adv, dest, rfl, e2⟩
        · rename_i nm
          simp only [Option.some.injEq] at head
          subst head
          obtain ⟨f1, f2, _⟩ := e3 ok
          have g1lo := (a3 (by decide) (by decide)).1
          have g1hi := (a3 (by decide) (by decide)).2
          have g2lo := (b3 (by decide) (by decide)).1
          have g2hi := (b3 (by decide) (by decide)).2
          simp at g1hi g2hi
          rw [rel_eq32, norm_eq32, norm_eq32] at nm
          simp at nm
          unfold Huff.maxSymValue sint32 at f1 f2
          rw [norm_eq32] at f1 f2
          refine ⟨adv, dest, g1lo, g1hi, g2lo, g2hi, d3, e2, ?_, ?_⟩ <;> rw [norm_eq32] <;> omega

theorem loop_facts (contents : List Int) (lt : Huff) (total : Int)
    (m0 : 0 ≤ BV.norm 32 lt.maxSym) (m1 : BV.norm 32 lt.maxSym ≤ 18) :
    ∀ (fuel : Nat) (num : Int) (h : Hdr) (lengths : List Int) (e : LengthsEnd), HdrSane h →
      Small lengths → lengthsLoopM contents lt total fuel num h lengths = some e →
      match e with
      | .error res h' => res = TINF_DATA_ERROR ∧ HdrAdvance h h' ∧ h'.dest = h.dest
      | .done h' lengths' => HdrAdvance h h' ∧ h'.dest = h.dest ∧ Small lengths'
  | 0, _, _, _, _, _, _, hl => by simp [lengthsLoopM] at hl
  | fuel + 1, num, h, lengths, e, sane, small, hl => by
      simp only [lengthsLoopM] at hl
      split at hl
      · rcases hd : decodeSymM contents h lt with _ | ⟨sym, h1⟩
        · rw [hd] at hl; simp at hl
        · rw [hd] at hl
          obtain ⟨a1, a2, a3, a4⟩ := decodeSymM_advance sane hd
          simp only at hl
          split at hl
          · simp only [Option.some.injEq] at hl
            subst hl
            exact ⟨rfl, a1, a2⟩
          · rename_i nslt
            rw [rel_slt32 _ _ ⟨m0, by omega⟩ ⟨a3, by omega⟩] at nslt
            simp at nslt
            have s1 := hdrAdvance_sane a1
            obtain ⟨g2a, g2d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 2) (base := 3)
              s1 (by decide) (by decide)
            obtain ⟨g3a, g3d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 3) (base := 3)
              s1 (by decide) (by decide)
            obtain ⟨g7a, g7d, _⟩ := getbitsBaseM_advance (contents := contents) (num := 7) (base := 11)
              s1 (by decide) (by decide)
            split at hl
            · rename_i res h2 heq
              have key : res = TINF_DATA_ERROR ∧ h2 = h1 := by
                repeat' split at heq
                all_goals simp only [Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq] at heq
                exact ⟨heq.1.symm, heq.2.symm⟩
              obtain ⟨rfl, rfl⟩ := key
              simp only [Option.some.injEq] at hl
              subst hl
              exact ⟨rfl, a1, a2⟩
            · rename_i value length h2 heq
              have key : 0 ≤ value ∧ value ≤ 15 ∧ HdrAdvance h1 h2 ∧ h2.dest = h1.dest := by
                repeat' split at heq
                all_goals simp only [Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at heq
                all_goals obtain ⟨rfl, rfl, rfl⟩ := heq
                · exact ⟨(lenAt_small small _).1, (lenAt_small small _).2, g2a, g2d⟩
                · exact ⟨by decide, by decide, g3a, g3d⟩
                · exact ⟨by decide, by decide, g7a, g7d⟩
                · rename_i n16 n17 n18
                  rw [rel_eq32] at n16 n17 n18
                  simp at n16 n17 n18
                  refine ⟨a3, ?_, hdrAdvance_refl s1, rfl⟩
                  omega
              obtain ⟨v0, v1, k1, k2⟩ := key
              have adv := hdrAdvance_trans a1 k1
              have dst : h2.dest = h.dest := k2.trans a2
              split at hl
              · simp only [Option.some.injEq] at hl
                subst hl
                exact ⟨rfl, adv, dst⟩
              · have ih := loop_facts contents lt total m0 m1 fuel _ h2 _ e (hdrAdvance_sane adv)
                  (repeatLengthsM_small small num length value v0 v1) hl
                split at ih
                · obtain ⟨i1, i2, i3⟩ := ih
                  exact ⟨i1, hdrAdvance_trans adv i2, i3.trans dst⟩
                · obtain ⟨i1, i2, i3⟩ := ih
                  exact ⟨hdrAdvance_trans adv i1, i2.trans dst, i3⟩
      · simp only [Option.some.injEq] at hl
        subst hl
        exact ⟨hdrAdvance_refl sane, rfl, small⟩

theorem decodeTreesM_facts {contents : List Int} {h h' : Hdr} {lt dt lt' dt' : Huff} {result : Int}
    (sane : HdrSane h) (ltSized : lt.WellSized) (dtSized : dt.WellSized)
    (decoded : decodeTreesM contents h lt dt = some (result, h', lt', dt')) :
    HdrAdvance h h' ∧ h'.dest = h.dest ∧ (result = TINF_OK ∨ result = TINF_DATA_ERROR) ∧
      lt'.WellSized ∧ dt'.WellSized ∧
      (result = TINF_OK → Decodable lt' ∧
        (BV.relation 32 .eq (BV.norm 32 dt'.maxSym) (BV.norm 32 (-1)) = false → Decodable dt')) :=
by
  have okne : TINF_OK ≠ TINF_DATA_ERROR := by decide
  unfold decodeTreesM at decoded
  rcases hhead : decodeTreesHeadM contents h lt with _ | r
  · rw [hhead] at decoded; simp at decoded
  · rw [hhead] at decoded
    have hf := head_facts sane ltSized hhead
    rcases r with ⟨res, h1, lt1⟩ | ⟨h1, hlit, hdist, lengths, lt1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
      obtain ⟨f1, f2, f3, f4⟩ := hf
      exact ⟨f1, f2, Or.inr f3, f4, dtSized, fun ok => absurd (ok.symm.trans f3) okne⟩
    · obtain ⟨f1, f2, hl0, hl1, hd0, hd1, f3, f4, f5, f6⟩ := hf
      simp only at decoded
      rcases hloop : lengthsLoopM contents lt1 (BV.binaryTotal 32 .add hlit hdist) 320 0 h1 lengths
        with _ | e
      · rw [hloop] at decoded; simp at decoded
      · rw [hloop] at decoded
        have lf := loop_facts contents lt1 _ f5 f6 320 0 h1 lengths e (hdrAdvance_sane f1) f3 hloop
        rcases e with ⟨res, h2⟩ | ⟨h2, lengths2⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
          obtain ⟨l1, l2, l3⟩ := lf
          exact ⟨hdrAdvance_trans f1 l2, l3.trans f2, Or.inr l1, f4, dtSized,
            fun ok => absurd (ok.symm.trans l1) okne⟩
        · obtain ⟨l1, l2, l3⟩ := lf
          have adv := hdrAdvance_trans f1 l1
          have dst := l2.trans f2
          simp only at decoded
          unfold decodeTreesTailM at decoded
          split at decoded
          · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
            obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
            exact ⟨adv, dst, Or.inr rfl, f4, dtSized, fun ok => absurd ok (by decide)⟩
          · rename_i n256
            rcases hb : buildTreeM lt1 (List.take hlit.toNat lengths2) hlit with _ | ⟨res1, lt2⟩
            · rw [hb] at decoded; simp at decoded
            · rw [hb] at decoded
              obtain ⟨b1, b2, b3⟩ := buildTreeM_facts f4 (by omega) (by omega)
                (fun i _ => (lenAt_small (small_take l3 _) i).2) hb
              simp only at decoded
              split at decoded
              · rename_i nok
                simp only [Option.some.injEq, Prod.mk.injEq] at decoded
                obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
                exact ⟨adv, dst, b1, b2, dtSized, fun ok => absurd ok nok⟩
              · rename_i ok1
                have ok1 : res1 = TINF_OK := by simpa using ok1
                subst ok1
                have ltDec : Decodable lt2 := by
                  apply (b3 rfl).2.2
                  apply buildTreeM_maxSym (by omega) (by omega) hb
                  refine ⟨256, by omega, ?_⟩
                  have e : lenAt (List.take hlit.toNat lengths2) 256 = lenAt lengths2 256 := by
                    unfold lenAt
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
                    rw [if_pos (by omega)]
                  rw [e]
                  intro z
                  rw [z] at n256
                  exact n256 rfl
                rcases hd : buildTreeM dt (List.take hdist.toNat (List.drop hlit.toNat lengths2)) hdist
                  with _ | ⟨res2, dt2⟩
                · rw [hd] at decoded; simp at decoded
                · rw [hd] at decoded
                  obtain ⟨c1, c2, c3⟩ := buildTreeM_facts dtSized (by omega) (by omega)
                    (fun i _ => (lenAt_small (small_take (small_drop l3 _) _) i).2) hd
                  simp only [Option.some.injEq, Prod.mk.injEq] at decoded
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
                  exact ⟨adv, dst, c1, b2, c2, fun ok => ⟨ltDec, (c3 ok).2.2⟩⟩

end Facts_DecodeTreesM_
export Facts_DecodeTreesM_ (decodeTreesM_facts)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_FixedTrees_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- `Decodable` reads only the counts. -/
theorem decodable_of_counts {t t' : Huff} (h : t.counts = t'.counts)
    (ht : Decodable t) : Decodable t' := by
  have hc : t.count = t'.count := by funext l; simp [Huff.count, h]
  have hk : ∀ l, kraftLeft t l = kraftLeft t' l := by
    intro l; induction l with
    | zero => rfl
    | succ l ih => simp [kraftLeft, ih, hc]
  unfold Decodable at *
  simpa [hk, hc] using ht

theorem fixedTrees_ok :
    Decodable fixedLtree ∧ fixedLtree.WellSized ∧
      ∀ old : Huff, old.WellSized → Decodable (fixedDtree old) ∧ (fixedDtree old).WellSized := by
  refine ⟨?_, ?_, fun old hold => ⟨?_, ?_⟩⟩
  · unfold Decodable; decide
  · unfold Huff.WellSized fixedLtree; simp
  · exact decodable_of_counts (t := fixedDtree ⟨[], [], 0⟩) rfl (by unfold Decodable; decide)
  · obtain ⟨_, h2⟩ := hold
    unfold Huff.WellSized fixedDtree; simp [h2]

end Facts_FixedTrees_
export Facts_FixedTrees_ (fixedTrees_ok)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_UncompressedMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem binaryTotal_nonneg' (width : Nat) (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal width op left right := by
  exact TinfP.binaryTotal_nonneg _ _ _ _

theorem readLe16M_nonneg (contents : List Int) (p : Int) : 0 ≤ readLe16M contents p :=
  binaryTotal_nonneg' _ _ _ _

theorem putHdr_facts {d : Int} {contents c : List Int} {h' : Hdr} (nonneg : 0 ≤ d)
    (fits : d + hdrCells ≤ contents.length) (len : c.length = contents.length)
    (adv : HdrAdvance (hdrOf contents d) h')
    (frame : ∀ address : Int, 0 ≤ address →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < h'.dest) →
      cell c address = cell contents address) :
    Advance d contents (putHdr c d h') ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (putHdr c d h') d).dest) →
        cell (putHdr c d h') address = cell contents address) := by
  have cl : h'.cells.length = 8 := rfl
  have hc : hdrCells = 8 := rfl
  have fitsC : d.toNat + h'.cells.length ≤ c.length := by rw [cl]; omega
  have hh : hdrOf (putHdr c d h') d = h' := Support.hdrOf_putHdr nonneg (by omega)
  have outer : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < h'.dest) →
      cell (putHdr c d h') address = cell contents address := by
    intro address an notHdr notDest
    unfold putHdr
    rw [Support.cell_writeBlock_outside nonneg fitsC an (by rw [cl]; omega)]
    exact frame address an notDest
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold putHdr; rw [Support.writeBlock_length nonneg fitsC, len]
  · rw [hh]; exact adv
  · intro address an below notDest
    rw [hh] at notDest
    exact outer address an (by omega) notDest
  · intro address an notHdr notDest
    rw [hh] at notDest
    exact outer address an notHdr notDest

theorem uncompressedM_advance {d : Int} {contents : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart)) :
    Advance d contents (uncompressedM contents d).2 ∧
      (∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf (uncompressedM contents d).2 d).dest) →
        cell (uncompressedM contents d).2 address = cell contents address) ∧
      ((uncompressedM contents d).1 = TINF_OK ∨ (uncompressedM contents d).1 = TINF_DATA_ERROR ∨
        (uncompressedM contents d).1 = TINF_BUF_ERROR) := by
  have fits8 : d + hdrCells ≤ contents.length := by
    have : Data.size = 618 := rfl
    have : hdrCells = 8 := rfl
    omega
  obtain ⟨bc0, bc32, srcLe, dsLe, dLe⟩ := sane
  obtain ⟨dsNonneg, _, destFits⟩ := destIn
  have selfAdv : Advance d contents contents :=
    ⟨rfl, ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, ⟨bc0, bc32, srcLe, dsLe, dLe⟩⟩,
      fun _ _ _ _ => rfl⟩
  have selfFrame : ∀ address : Int, 0 ≤ address → ¬ (d ≤ address ∧ address < d + hdrCells) →
      ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents d).dest) →
      cell contents address = cell contents address := fun _ _ _ _ => rfl
  have lenNonneg := readLe16M_nonneg contents ((hdrOf contents d).source)
  unfold uncompressedM
  simp only []
  split
  · exact ⟨selfAdv, selfFrame, Or.inr (Or.inl rfl)⟩
  split
  · exact ⟨selfAdv, selfFrame, Or.inr (Or.inl rfl)⟩
  split
  · rename_i c1 _ _
    refine ⟨(putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).1,
      (putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).2, Or.inr (Or.inl rfl)⟩ <;>
    exact ⟨rfl, by simp only []; omega, rfl, rfl, Int.le_refl _,
      ⟨bc0, bc32, by simp only []; omega, dsLe, dLe⟩⟩
  split
  · rename_i c1 _ _ _
    refine ⟨(putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).1,
      (putHdr_facts nonneg fits8 rfl ?_ (fun _ _ _ => rfl)).2, Or.inr (Or.inr rfl)⟩ <;>
    exact ⟨rfl, by simp only []; omega, rfl, rfl, Int.le_refl _,
      ⟨bc0, bc32, by simp only []; omega, dsLe, dLe⟩⟩
  · rename_i c1 _ c3 c4
    generalize hL : readLe16M contents (hdrOf contents d).source = L at *
    generalize hcells : List.map (BV.norm 8) (slice contents ((hdrOf contents d).source + 4) L)
      = cells
    have cellsLen : cells.length ≤ L.toNat := by
      rw [← hcells]; simp only [List.length_map, slice, List.length_take]; omega
    have destNonneg : 0 ≤ (hdrOf contents d).dest := by omega
    have wfits : (hdrOf contents d).dest.toNat + cells.length ≤ contents.length := by omega
    have adv : HdrAdvance (hdrOf contents d)
        { source := (hdrOf contents d).source + 4 + L,
          sourceEnd := (hdrOf contents d).sourceEnd, tag := 0, bitcount := 0,
          overflow := (hdrOf contents d).overflow, destStart := (hdrOf contents d).destStart,
          dest := (hdrOf contents d).dest + L, destEnd := (hdrOf contents d).destEnd } :=
      ⟨rfl, by simp only []; omega, rfl, rfl, by simp only []; omega,
        ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega,
          by simp only []; omega, by simp only []; omega⟩⟩
    have frame : ∀ address : Int, 0 ≤ address →
        ¬ ((hdrOf contents d).dest ≤ address ∧ address < (hdrOf contents d).dest + L) →
        cell (writeBlock contents (hdrOf contents d).dest cells) address = cell contents address := by
      intro address an notDest
      exact Support.cell_writeBlock_outside destNonneg wfits an (by omega)
    have both := putHdr_facts nonneg fits8 (Support.writeBlock_length destNonneg wfits) adv frame
    exact ⟨both.1, both.2, Or.inl rfl⟩

end Facts_UncompressedMAdvance_
export Facts_UncompressedMAdvance_ (uncompressedM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockOfMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

open LHL.Task.TinfP.Support

theorem tree_cells_length {tree : Huff} (sized : tree.WellSized) :
    tree.cells.length = 305 := by
  obtain ⟨h1, h2⟩ := sized
  simp [Huff.cells, h1, h2]

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem advance_of_frame {d : Int} {c c' : List Int} (sane : HdrSane (hdrOf c d))
    (len : c'.length = c.length) (hdr : hdrOf c' d = hdrOf c d)
    (below : ∀ a : Int, 0 ≤ a → a < d → cell c' a = cell c a) : Advance d c c' := by
  refine ⟨len, ?_, fun a ha hb _ => below a ha hb⟩
  rw [hdr]; exact hdrAdvance_refl sane

theorem putTree_frame {c : List Int} {t d : Int} {tree : Huff} (nonneg : 0 ≤ d)
    (above : d + hdrCells ≤ t) (fits : t + Tree.size ≤ c.length) (sized : tree.WellSized) :
    (putTree c t tree).length = c.length ∧ hdrOf (putTree c t tree) d = hdrOf c d ∧
      ∀ a : Int, 0 ≤ a → a < t → cell (putTree c t tree) a = cell c a := by
  have hl := tree_cells_length sized
  have hc : hdrCells = 8 := rfl
  have hs : Tree.size = 305 := rfl
  have tnn : 0 ≤ t := by omega
  have fitsN : t.toNat + tree.cells.length ≤ c.length := by omega
  refine ⟨writeBlock_length tnn fitsN, ?_, ?_⟩
  · unfold hdrOf putTree
    congr 1
    exact slice_writeBlock_apart (start := d) (length := hdrCells) tnn fitsN nonneg (by unfold Disjoint; omega)
  · intro a ha hb
    exact cell_writeBlock_outside tnn fitsN ha (Or.inl hb)

theorem advance_of_agree {d : Int} {m middle : List Int} (nonneg : 0 ≤ d)
    (sane : HdrSane (hdrOf m d)) (agree : AgreeBelow middle m (d + Data.size)) :
    Advance d m middle := by
  have hc : hdrCells = 8 := rfl
  have hs : Data.size = 618 := rfl
  obtain ⟨sl, _⟩ := agreeBelow_slice agree nonneg (base := d) (length := hdrCells) (by omega)
  obtain ⟨_, cl⟩ := agreeBelow_slice agree (Int.le_refl 0) (base := 0) (length := 0) (by omega)
  refine advance_of_frame sane agree.1 ?_ ?_
  · unfold hdrOf; rw [sl]
  · intro a ha hb; exact cl a ha (by omega)

theorem blockOfM_advance {d btype result : Int} {contents final : List Int} (nonneg : 0 ≤ d)
    (fits : d + Data.size ≤ contents.length) (sane : HdrSane (hdrOf contents d))
    (destIn : Valid contents (hdrOf contents d).destStart
      ((hdrOf contents d).destEnd - (hdrOf contents d).destStart))
    (run : BlockOfM d btype contents result final) :
    Advance d contents final ∧
      (result = TINF_OK ∨ result = TINF_DATA_ERROR ∨ result = TINF_BUF_ERROR) := by
  have hc : hdrCells = 8 := rfl
  have hs : Data.size = 618 := rfl
  have hts : Tree.size = 305 := rfl
  have hlt : Data.ltree = 8 := rfl
  have hdt : Data.dtree = 313 := rfl
  have oldLt : (treeOf contents (d + Data.ltree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  have oldDt : (treeOf contents (d + Data.dtree)).WellSized :=
    (putTree_treeOf (by omega) (by omega)).2
  unfold BlockOfM at run
  by_cases h0 : BV.relation 32 .eq btype 0 = true
  · simp only [h0, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
    obtain ⟨a, _, r⟩ := uncompressedM_advance nonneg fits sane destIn
    exact ⟨a, r⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at run
  by_cases h1 : BV.relation 32 .eq btype 1 = true
  · simp only [h1, ↓reduceIte] at run
    obtain ⟨-, fl, fd⟩ := fixedTrees_ok
    obtain ⟨-, fdSized⟩ := fd _ oldDt
    dsimp only [FixedRun] at run
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := contents) (t := d + Data.ltree) nonneg (by omega)
      (by omega) fl
    obtain ⟨l2, h2', b2⟩ := putTree_frame (c := putTree contents (d + Data.ltree) fixedLtree)
      (t := d + Data.dtree) nonneg (by omega) (by omega) fdSized
    generalize hc' : putTree (putTree contents (d + Data.ltree) fixedLtree) (d + Data.dtree)
      (fixedDtree (treeOf contents (d + Data.dtree))) = c' at run l2 h2' b2
    have hdr : hdrOf c' d = hdrOf contents d := h2'.trans h1'
    have len : c'.length = contents.length := l2.trans l1
    have adv1 : Advance d contents c' := advance_of_frame sane len hdr
      (fun a ha hb => (b2 a ha (by omega)).trans (b1 a ha (by omega)))
    have destIn' : Valid c' (hdrOf c' d).destStart
        ((hdrOf c' d).destEnd - (hdrOf c' d).destStart) := by
      rw [hdr]; obtain ⟨x, y, z⟩ := destIn; exact ⟨x, y, by rw [len]; exact z⟩
    obtain ⟨a, -, r⟩ := blockRun_advance nonneg (by omega) (hdr ▸ sane) destIn' run
    exact ⟨advance_trans adv1 a, r⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at run
  by_cases h2 : BV.relation 32 .eq btype 2 = true
  · simp only [h2, ↓reduceIte] at run
    obtain ⟨code, h, lt, dt, middle, dec, agree, err, ok⟩ := run
    obtain ⟨ha, -, codes, ltS, dtS, -⟩ := decodeTreesM_facts sane oldLt oldDt dec
    have hSane : HdrSane h := ha.2.2.2.2.2
    have pl : (putHdr contents d h).length = contents.length :=
      writeBlock_length nonneg (by simp [Hdr.cells]; omega)
    have ph : hdrOf (putHdr contents d h) d = h := hdrOf_putHdr nonneg (by omega)
    obtain ⟨l1, h1', b1⟩ := putTree_frame (c := putHdr contents d h) (t := d + Data.ltree) nonneg
      (by omega) (by omega) ltS
    obtain ⟨l2, h2', b2⟩ := putTree_frame (c := putTree (putHdr contents d h) (d + Data.ltree) lt)
      (t := d + Data.dtree) nonneg (by omega) (by omega) dtS
    generalize hm : putTree (putTree (putHdr contents d h) (d + Data.ltree) lt) (d + Data.dtree) dt
      = m at agree l2 h2' b2
    have hdrM : hdrOf m d = h := h2'.trans (h1'.trans ph)
    have lenM : m.length = contents.length := l2.trans (l1.trans pl)
    have advM : Advance d contents m := by
      refine ⟨lenM, hdrM ▸ ha, fun a an ab _ => ?_⟩
      rw [b2 a an (by omega), b1 a an (by omega)]
      exact cell_writeBlock_outside nonneg (by simp [Hdr.cells]; omega) an (Or.inl ab)
    have advMid : Advance d contents middle :=
      advance_trans advM (advance_of_agree nonneg (hdrM ▸ hSane) agree)
    by_cases hcode : code = TINF_OK
    · have br := ok hcode
      have lenMid : middle.length = contents.length := agree.1.trans lenM
      have hdrMid : hdrOf middle d = h := by
        obtain ⟨sl, _⟩ := agreeBelow_slice agree nonneg (base := d) (length := hdrCells)
          (by omega)
        unfold hdrOf at hdrM ⊢; rw [sl]; exact hdrM
      have destIn' : Valid middle (hdrOf middle d).destStart
          ((hdrOf middle d).destEnd - (hdrOf middle d).destStart) := by
        rw [hdrMid, ha.2.2.1, ha.2.2.2.1]; obtain ⟨x, y, z⟩ := destIn
        exact ⟨x, y, by rw [lenMid]; exact z⟩
      obtain ⟨a, -, r⟩ := blockRun_advance nonneg (by omega) (hdrMid ▸ hSane) destIn' br
      exact ⟨advance_trans advMid a, r⟩
    · obtain ⟨rfl, rfl⟩ := err hcode
      refine ⟨advMid, ?_⟩
      rcases codes with c | c
      · exact absurd c hcode
      · exact Or.inr (Or.inl c)
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨advance_of_frame sane rfl rfl (fun _ _ _ => rfl), Or.inr (Or.inl rfl)⟩

end Facts_BlockOfMAdvance_
export Facts_BlockOfMAdvance_ (blockOfM_advance)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlocksRunAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_BlocksRunAdvance_
end TinfP.Facts
namespace TinfP.Meaning
namespace Meaning_GetbitsMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem add8 {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) :
    BV.binaryTotal 32 .add (BV.norm 32 b) 8 = b + 8 := by
  bv_omega

theorem slt_iff {b n : Int} (h0 : 0 ≤ b) (h1 : b ≤ 32) (n0 : 0 ≤ n) (n1 : n ≤ 25) :
    BV.relation 32 .slt (BV.norm 32 b) n = decide (b < n) := by
  bv_omega

end Meaning_GetbitsMReader_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeSymMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

end Meaning_DecodeSymMReader_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_SymbolForCanonical_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

abbrev P (L : List Nat) (w : Nat) (i : Nat) : Bool := L.getD i 0 == w

end Meaning_SymbolForCanonical_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_TinfDecodeFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_TinfDecodeFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeSymFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem symbolFor_len {L : List Nat} {w v s : Nat} (hw : w ≠ 0)
    (h : ZlibFormat.symbolFor L w v = some s) : L.getD s 0 ≠ 0 := by
  unfold ZlibFormat.symbolFor at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  omega

theorem loop_facts {L : List Nat} :
    ∀ (fuel w obs : Nat) (rd : ZlibFormat.Reader) (sym : Nat) (r : ZlibFormat.Reader),
      ZlibFormat.decodeSymbolLoop L fuel w obs rd = some (sym, r) →
      r.pos ≤ rd.bits.length ∧ L.getD sym 0 ≠ 0 ∧ r.bits = rd.bits ∧ rd.pos ≤ r.pos := by
  intro fuel
  induction fuel with
  | zero => intro w obs rd sym r h; simp [ZlibFormat.decodeSymbolLoop] at h
  | succ fuel ih =>
    intro w obs rd sym r h
    simp only [ZlibFormat.decodeSymbolLoop] at h
    cases hb : rd.readBit with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨bit, next⟩ := p
      have hnext : next.bits = rd.bits ∧ next.pos = rd.pos + 1 ∧ rd.pos < rd.bits.length := by
        unfold ZlibFormat.Reader.readBit at hb
        cases hg : rd.bits[rd.pos]? with
        | none => simp [hg] at hb
        | some b =>
          have hlt : rd.pos < rd.bits.length := by
            rcases List.getElem?_eq_some_iff.mp hg with ⟨hl, _⟩; exact hl
          by_cases hb1 : b ≤ 1
          · simp [hg, hb1, guard, failure] at hb
            obtain ⟨_, rfl⟩ := hb
            exact ⟨rfl, rfl, hlt⟩
          · simp [hg, hb1, guard, failure] at hb
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      cases hs : ZlibFormat.symbolFor L (w + 1) (obs + bit * 2 ^ w) with
      | some s =>
        simp [hs] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, symbolFor_len (by omega) hs, hnext.1, by omega⟩
      | none =>
        simp only [hs] at h
        have := ih _ _ _ _ _ h
        rw [hnext.1] at this
        exact ⟨by omega, this.2.1, this.2.2.1, by omega⟩

end Meaning_DecodeSymFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FormatPrefix_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_FormatPrefix_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepLiteral_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_BlockStepLiteral_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_CopyMatchFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_CopyMatchFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_GetbitsBaseMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_GetbitsBaseMReader_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadBits_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_ReadBits_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepMatch_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support

theorem norm32_eq (x : Int) : BV.norm 32 x = x % 4294967296 := by
  bv_omega

theorem sint32_small {n : Nat} (hi : n < 2147483648) : sint32 (n : Int) = n := by
  simp only [sint32, norm32_eq]
  omega

end Meaning_BlockStepMatch_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockStepFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_BlockStepFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_BlockRunFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_CountsMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_small {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < (2 ^ w : Nat)) :
    BV.norm w v = v := by
  bv_omega

def C (L : List Nat) (k : Nat) : List Int :=
  (List.range 16).map (fun l => if l = 0 then 0 else (countOf (L.take k) l : Int))

end Meaning_CountsMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FillMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem filter_range_take (L : List Nat) (p : Nat → Bool) :
    ∀ n, n ≤ L.length →
      ((List.range n).filter (fun x => p (L.getD x 0))).length = ((L.take n).filter p).length
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_range_take L p n (by omega),
      List.take_add_one, List.filter_append, List.length_append]
    simp [List.filter_cons, List.getElem?_eq_getElem (show n < L.length by omega)]
    split <;> rfl

theorem symsOfLength_length (L : List Nat) (w : Nat) :
    (symsOfLength L w).length = countOf L w := by
  have := filter_range_take L (· == w) L.length (Nat.le_refl _)
  simp only [List.take_length] at this
  exact this

theorem syms_get (L : List Nat) (i w : Nat) (hi : i < L.length) (hw : L.getD i 0 = w) :
    (symsOfLength L w)[countOf (L.take i) w]? = some i := by
  have gen : ∀ n, i < n → n ≤ L.length →
      ((List.range n).filter (fun x => L.getD x 0 == w))[countOf (L.take i) w]? = some i := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h1 h2
      have len := filter_range_take L (· == w) i (by omega)
      rw [List.range_succ, List.filter_append]
      by_cases e : i = n
      · subst e
        rw [List.getElem?_append_right (by simp only [countOf] at *; omega)]
        simp [List.getD_eq_getElem?_getD] at hw
        simp [countOf, ← len, hw]
      · have lt : countOf (L.take i) w < ((List.range n).filter (fun x => L.getD x 0 == w)).length := by
          have := ih (by omega) (by omega)
          exact (List.getElem?_eq_some_iff.mp this).1
        rw [List.getElem?_append_left lt]
        exact ih (by omega) (by omega)
  exact gen L.length hi (Nat.le_refl _)

def off (L : List Nat) (l : Nat) : Nat :=
  ((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum

def F (L : List Nat) (m : Nat) : List Nat :=
  (List.range m).flatMap fun l => symsOfLength L (l + 1)

theorem F_succ (L : List Nat) (m : Nat) : F L (m + 1) = F L m ++ symsOfLength L (m + 1) := by
  simp [F, List.range_succ, List.flatMap_append]

theorem off_succ (L : List Nat) (m : Nat) :
    off L (m + 1) = off L m + (if m = 0 then 0 else countOf L m) := by
  simp [off, List.range_succ]

theorem F_length (L : List Nat) (m : Nat) : (F L m).length = off L (m + 1) := by
  induction m with
  | zero => simp [F, off]
  | succ m ih => rw [F_succ, List.length_append, ih, symsOfLength_length, off_succ (m := m + 1)]; simp

theorem F_prefix (L : List Nat) (m j : Nat) (hj : j < (F L m).length) :
    ∀ d, (F L (m + d))[j]? = (F L m)[j]? ∧ (F L m).length ≤ (F L (m + d)).length := by
  intro d
  induction d with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, List.getElem?_append_left (by omega), List.length_append]
    exact ⟨ih.1, by omega⟩

def pos (L : List Nat) (i : Nat) : Nat :=
  off L (L.getD i 0) + countOf (L.take i) (L.getD i 0)

theorem key (L : List Nat) (i : Nat) (hi : i < L.length) (h0 : L.getD i 0 ≠ 0)
    (h15 : L.getD i 0 ≤ 15) : (sortedSyms L)[pos L i]? = some i := by
  have hF : (F L (L.getD i 0))[pos L i]? = some i := by
    have e : L.getD i 0 = (L.getD i 0 - 1) + 1 := by omega
    have lenF := F_length L (L.getD i 0 - 1)
    rw [← e] at lenF
    have sg := syms_get L i (L.getD i 0) hi rfl
    rw [e, F_succ, ← e, List.getElem?_append_right (by rw [lenF, pos]; omega), lenF]
    simpa [pos] using sg
  have lt : pos L i < (F L (L.getD i 0)).length := (List.getElem?_eq_some_iff.mp hF).1
  have := (F_prefix L (L.getD i 0) (pos L i) lt (15 - L.getD i 0)).1
  rw [show L.getD i 0 + (15 - L.getD i 0) = 15 by omega, hF] at this
  exact this

theorem getD_small {L : List Nat} (small : ∀ v ∈ L, v ≤ 15) (x : Nat) : L.getD x 0 ≤ 15 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[x]? with
  | none => simp
  | some v => exact small v (List.mem_of_getElem? h)

end Meaning_FillMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_OffsetsMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_small {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : BV.norm w x = x := by
  bv_omega

def cnt (L : List Nat) (j : Nat) : Nat := if j = 0 then 0 else countOf L j
def offsN (counts : List Int) (n : Nat) : Option (Int × Int × List Int) :=
  (List.range n).foldl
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

theorem offsetsM_eq (counts : List Int) : offsetsM counts = offsN counts 16 := rfl

end Meaning_OffsetsMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BuildTreeMShape_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_BuildTreeMShape_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ValidCodeLengths_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_ValidCodeLengths_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeTreesHeadFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace DecodeTreesHeadFormat

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := by
  have hpos : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  have hne : (2 ^ width : Int) ≠ 0 := Int.ne_of_gt hpos
  unfold BV.relation
  have key : BitVec.ofInt width left = BitVec.ofInt width right ↔
      left % 2 ^ width = right % 2 ^ width := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofInt] at this
      have h1 := Int.emod_nonneg left hne
      have h2 := Int.emod_nonneg right hne
      push_cast at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      push_cast
      rw [h]
  show (BitVec.ofInt width left == BitVec.ofInt width right) = _
  by_cases hc : left % 2 ^ width = right % 2 ^ width
  · simp [key.mpr hc, hc]
  · simp only [hc, decide_false]
    simpa using fun h => hc (key.mp h)

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

end DecodeTreesHeadFormat

end Meaning_DecodeTreesHeadFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_LengthsLoopFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem rel_eq32 (a b : Int) :
    BV.relation 32 .eq a b = decide (a % 4294967296 = b % 4294967296) := by
  bv_omega

end Meaning_LengthsLoopFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeTreesFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_DecodeTreesFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FixedBlockTrees_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_FixedBlockTrees_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ReadLe16MEq_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_ReadLe16MEq_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressedFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_UncompressedFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlockOfFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

open LHL.Task.TinfP.Support LHL.Task.TinfP.Facts

theorem tree_cells_length {tree : Huff} (sized : tree.WellSized) :
    tree.cells.length = 305 := by
  obtain ⟨h1, h2⟩ := sized
  simp [Huff.cells, h1, h2]

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem advance_of_frame {d : Int} {c c' : List Int} (sane : HdrSane (hdrOf c d))
    (len : c'.length = c.length) (hdr : hdrOf c' d = hdrOf c d)
    (below : ∀ a : Int, 0 ≤ a → a < d → cell c' a = cell c a) : Advance d c c' := by
  refine ⟨len, ?_, fun a ha hb _ => below a ha hb⟩
  rw [hdr]; exact hdrAdvance_refl sane

theorem putTree_frame {c : List Int} {t d : Int} {tree : Huff} (nonneg : 0 ≤ d)
    (above : d + hdrCells ≤ t) (fits : t + Tree.size ≤ c.length) (sized : tree.WellSized) :
    (putTree c t tree).length = c.length ∧ hdrOf (putTree c t tree) d = hdrOf c d ∧
      ∀ a : Int, 0 ≤ a → a < t → cell (putTree c t tree) a = cell c a := by
  have hl := tree_cells_length sized
  have hc : hdrCells = 8 := rfl
  have hs : Tree.size = 305 := rfl
  have tnn : 0 ≤ t := by omega
  have fitsN : t.toNat + tree.cells.length ≤ c.length := by omega
  refine ⟨writeBlock_length tnn fitsN, ?_, ?_⟩
  · unfold hdrOf putTree
    congr 1
    exact slice_writeBlock_apart (start := d) (length := hdrCells) tnn fitsN nonneg (by unfold Disjoint; omega)
  · intro a ha hb
    exact cell_writeBlock_outside tnn fitsN ha (Or.inl hb)

end Meaning_BlockOfFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_BlocksRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib
open LHL.Task.TinfP.Support LHL.Task.TinfP.Facts

end Meaning_BlocksRunFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FormatBits_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Meaning_FormatBits_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressRunFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

set_option maxRecDepth 10000 in
theorem image_length : (StaticMemory.image.length : Int) = StaticMemory.firstFree := by
  decide

end Meaning_UncompressRunFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_UncompressRunFrame_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

end Meaning_UncompressRunFrame_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ZlibRunCorrect_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eqw (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := by
  bv_omega

end Meaning_ZlibRunCorrect_
end TinfP.Meaning
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section Hdr2
variable {M : List Int} {d : Int} {h : Hdr}
theorem setCell_putHdr1 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 1) v = putHdr M d { h with sourceEnd := v } := by
  have := setCell_putHdr_k (h := h) 1 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr5 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 5) v = putHdr M d { h with destStart := v } := by
  have := setCell_putHdr_k (h := h) 5 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
theorem setCell_putHdr7 (v : Int) (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    setCell (putHdr M d h) (d + 7) v = putHdr M d { h with destEnd := v } := by
  have := setCell_putHdr_k (h := h) 7 v d0 fits (by decide)
  simp only [Int.cast_ofNat_Int] at this
  rw [this]; cases h; rfl
end Hdr2

set_option maxRecDepth 10000 in
theorem image_length_int : (StaticMemory.image.length : Int) = StaticMemory.firstFree := by
  decide

theorem staticTables_writeBlock {c cells : List Int} {d : Int} (st : StaticTables c)
    (lo : StaticMemory.firstFree ≤ d) (hi : d ≤ c.length) : StaticTables (writeBlock c d cells) := by
  have img := image_length_int
  unfold StaticTables writeBlock at *
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left (by omega)]
  exact st

theorem advance_refl {d : Int} {c : List Int} (sane : HdrSane (hdrOf c d)) : Advance d c c :=
  ⟨rfl, hdrAdvance_refl sane, fun _ _ _ _ => rfl⟩

theorem setVar_setVar_self (γ : Globals) (x : GVar) (a : Int) :
    Globals.setVar (Globals.setVar γ x a) x (γ.vars x) = γ := by
  cases γ; simp only [Globals.setVar, GlobalState.mk.injEq, and_true]
  funext y; simp only [Lib.upd_apply]; split <;> simp_all

theorem uncompress_wp : ProcWp Γ Uncompress.contract F "tinf_uncompress" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨dest, _ | ⟨destLen, _ | ⟨source, _ | ⟨sourceLen, _ | _⟩⟩⟩⟩ <;>
    simp [tinf_uncompress] at hlen
  simp only [Uncompress.contract, ReturnSpec.toContract, Contract.returning,
    Uncompress.spec] at hpre ⊢
  obtain ⟨capEq, regions⟩ := hpre
  have regions0 := regions
  obtain ⟨static, stack, ffSrc, srcLen0, srcEnd, ffDestLen, destLenTop, ffDest, destEnd, disj⟩ :=
    regions0
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have dsize : Data.size = 618 := rfl
  have ssize : stackCells = 618 + 320 + 16 := rfl
  have normNonneg : 0 ≤ BV.norm 32 (cell (memory γ) destLen) := norm_nonneg _ _
  generalize hM : memory γ = M at *
  generalize hH : γ.vars "heap_top" = H at *
  have H0 : 0 ≤ H := by omega
  have Hfit : H + 8 ≤ M.length := by omega
  show WpD F Γ tinf_uncompressBody _
    ⟨γ, assignParams ["dest", "destLen", "source", "sourceLen"] [dest, destLen, source, sourceLen]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (upd (upd (fun _ => (0 : Int)) ("sourceLen" : Var) sourceLen)
    ("source" : Var) source) ("destLen" : Var) destLen) ("dest" : Var) dest = l0
  have l0a : l0 "dest" = dest := by rw [← hl0]; rfl
  have l0b : l0 "destLen" = destLen := by rw [← hl0]; rfl
  have l0c : l0 "source" = source := by rw [← hl0]; rfl
  have l0e : l0 "sourceLen" = sourceLen := by rw [← hl0]; rfl
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ M, l0⟩ by rw [← hM, withMemory_self]]
  unfold tinf_uncompressBody
  tstep [withMemory_vars, hH]
  tcall
  · trivial
  intro dv g1 hg1
  simp only [ArenaAlloc.spec, withMemory_vars, hH, capEq] at hg1
  rw [if_neg (by omega)] at hg1
  obtain ⟨hdv, rfl⟩ := hg1
  subst dv
  rw [withMemory_setVar]
  generalize hγ1 : Globals.setVar γ "heap_top" (H + 618) = γ1
  have γ1top : γ1.vars "heap_top" = H + 618 := by rw [← hγ1]; simp [Globals.setVar]
  have γ1cap : γ1.vars "mem_cap" = M.length := by rw [← hγ1]; simp [Globals.setVar, capEq]
  generalize hl1 : upd (upd l0 "mark" H) "d" H = l1
  have l1a : l1 "dest" = dest := by rw [← hl1]; simp [l0a]
  have l1b : l1 "destLen" = destLen := by rw [← hl1]; simp [l0b]
  have l1c : l1 "source" = source := by rw [← hl1]; simp [l0c]
  have l1e : l1 "sourceLen" = sourceLen := by rw [← hl1]; simp [l0e]
  have l1d : l1 "d" = H := by rw [← hl1]; simp
  have l1m : l1 "mark" = H := by rw [← hl1]; simp
  refine WpD.ite_false_seq (by tguard [l1d]) ?_
  refine WpD.skip_seq ?_
  rw [show withMemory γ1 M = withMemory γ1 (putHdr M H (hdrOf M H)) by
    rw [Support.putHdr_hdrOf H0 (by unfold hdrCells; omega)]]
  repeat (tstore [l1a, l1b, l1c, l1d, l1e]; simp (disch := tdisch) only [setCell_putHdr0,
    setCell_putHdr1, setCell_putHdr2, setCell_putHdr3, setCell_putHdr4, setCell_putHdr5,
    setCell_putHdr6, setCell_putHdr7])
  generalize hC0 : putHdr M H (initHdr M dest destLen source sourceLen) = C0
  have fitsI : H.toNat + (initHdr M dest destLen source sourceLen).cells.length ≤ M.length := by
    simp [Hdr.cells]; omega
  have C0len : C0.length = M.length := by rw [← hC0]; exact Support.writeBlock_length H0 fitsI
  have hdr0 : hdrOf C0 H = initHdr M dest destLen source sourceLen := by
    rw [← hC0]; exact Support.hdrOf_putHdr H0 (by unfold hdrCells; omega)
  have ready0 : DataOk (withMemory γ1 C0) H := by
    unfold DataOk Owned
    simp only [memory_withMemory, withMemory_vars, hdr0, γ1top, γ1cap, C0len]
    refine ⟨by rw [← hC0]; exact staticTables_writeBlock static (by omega) (by omega), by trivial,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨Int.le_refl _, by show (0 : Int) ≤ 32; omega, ?_, Int.le_refl _, ?_⟩, ?_, ?_, ?_⟩
    · show source ≤ source + sourceLen; omega
    · show dest ≤ dest + BV.norm 32 (cell M destLen); omega
    · simp only [initHdr]; omega
    · simp only [initHdr]; omega
    · simp only [initHdr, PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true] at disj ⊢
      omega
  have room : ∀ C : List Int, C.length = M.length →
      ArenaRoom (withMemory γ1 C) (lengthsCells + offsCells) := by
    intro C hC
    unfold ArenaRoom
    simp only [memory_withMemory, withMemory_vars, γ1top, γ1cap, hC]
    refine ⟨rfl, by omega, ?_⟩
    have : lengthsCells + offsCells = 336 := rfl
    omega
  tstep
  generalize hl2 : upd l1 "bfinal" 0 = l2
  refine WpD.while_seq (fun τ => ∃ (C : List Int) (l : Var → Int),
      τ = ⟨withMemory γ1 C, l⟩ ∧ l "d" = H ∧ l "mark" = H ∧ l "destLen" = destLen ∧
      Advance H C0 C ∧
      (BV.relation 32 .eq (l "bfinal") 0 = true →
        ∀ r f, BlocksRun H C r f → BlocksRun H C0 r f) ∧
      (BV.relation 32 .eq (l "bfinal") 0 = false → BlocksRun H C0 TINF_OK C))
    ⟨C0, l2, by rw [← hC0]; rfl, by rw [← hl2]; simp [l1d], by rw [← hl2]; simp [l1m],
      by rw [← hl2]; simp [l1b], advance_refl (by simpa [memory_withMemory, hdr0] using ready0.2.2.2.1),
      fun _ _ _ h => h, fun h => by rw [← hl2] at h; simp at h; exact absurd h (by decide)⟩ ?_ ?_ ?_
  · rintro τ ⟨C, l, rfl, hd, hm, hdl, adv, k1, k2⟩
    exact ⟨BV.relation 32 .eq (l "bfinal") 0, by tev⟩
  · rintro τ ⟨C, l, rfl, hd, hm, hdl, adv, k1, k2⟩ hg
    have hb0 : BV.relation 32 .eq (l "bfinal") 0 = true := by
      have hv : evalBExpr (BV.eq 32 (V "bfinal") 0) ⟨withMemory γ1 C, l⟩ =
          .ok (BV.relation 32 .eq (l "bfinal") 0) := by tev
      rw [hv] at hg; simpa using hg
    have readyC : DataOk (withMemory γ1 C) H := by
      have := Support.dataOk_advance ready0 (by rw [memory_withMemory]; exact adv)
      rwa [withMemory_withMemory] at this
    have Clen : C.length = M.length := by rw [adv.1, C0len]
    tcall [hd]
    · exact ⟨readyC, by omega, by omega⟩
    intro v g1 hg1
    simp only [Getbits.spec, memory_withMemory] at hg1
    obtain ⟨hv, rfl⟩ := hg1
    rw [withMemory_withMemory]
    have sane := readyC.2.2.2.1
    simp only [memory_withMemory] at sane
    obtain ⟨adv1, same1, -⟩ := Facts.getbitsM_advance (contents := C) sane (num := 1) (by omega) (by omega)
    obtain ⟨ready1, hdr1⟩ := dataOk_putHdr readyC (by rw [memory_withMemory]; exact adv1)
      (by rw [memory_withMemory]; exact same1)
    simp only [memory_withMemory, withMemory_withMemory] at ready1 hdr1
    generalize hC1 : putHdr C H (getbitsM C (hdrOf C H) 1).2 = C1 at ready1 hdr1
    have get1 : getbitsAt C H 1 = (v, C1) := by rw [← hC1, hv]; rfl
    have advC1 : Advance H C C1 := by
      rw [← hC1]; exact advance_putHdr H0 (by unfold hdrCells; omega) adv1 same1
    tcall [hd]
    · exact ⟨ready1, by omega, by omega⟩
    intro bt g2 hg2
    simp only [Getbits.spec, memory_withMemory] at hg2
    obtain ⟨hbt, rfl⟩ := hg2
    rw [withMemory_withMemory]
    have sane1 := ready1.2.2.2.1
    simp only [memory_withMemory] at sane1
    have C1len : C1.length = M.length := by rw [advC1.1, Clen]
    obtain ⟨adv2, same2, -⟩ := Facts.getbitsM_advance (contents := C1) sane1 (num := 2) (by omega) (by omega)
    obtain ⟨ready2, hdr2⟩ := dataOk_putHdr ready1 (by rw [memory_withMemory]; exact adv2)
      (by rw [memory_withMemory]; exact same2)
    simp only [memory_withMemory, withMemory_withMemory] at ready2 hdr2
    generalize hC2 : putHdr C1 H (getbitsM C1 (hdrOf C1 H) 2).2 = C2 at ready2 hdr2
    have get2 : getbitsAt C1 H 2 = (bt, C2) := by rw [← hC2, hbt]; rfl
    have advC2 : Advance H C1 C2 := by
      rw [← hC2]; exact advance_putHdr H0 (by unfold hdrCells; omega) adv2 same2
    have C2len : C2.length = M.length := by rw [advC2.1, C1len]
    generalize hl3 : upd (upd l "bfinal" v) "btype" bt = l3
    have l3d : l3 "d" = H := by rw [← hl3]; simp [hd]
    have l3m : l3 "mark" = H := by rw [← hl3]; simp [hm]
    have l3dl : l3 "destLen" = destLen := by rw [← hl3]; simp [hdl]
    have l3t : l3 "btype" = bt := by rw [← hl3]; simp
    have l3f : l3 "bfinal" = v := by rw [← hl3]; simp
    refine WpD.seq_ok (P := fun τ => ∃ r C3, BlockOfM H bt C2 r C3 ∧
      τ = ⟨withMemory γ1 C3, upd l3 "res" r⟩) ?_ ?_
    · cases h0 : BV.relation 32 .eq bt 0
      · refine WpD.ite_false (by tev [l3t, h0]) ?_
        cases h1 : BV.relation 32 .eq bt 1
        · refine WpD.ite_false (by tev [l3t, h1]) ?_
          cases h2 : BV.relation 32 .eq bt 2
          · refine WpD.ite_false (by tev [l3t, h2]) ?_
            apply lassign'
            · tev
            · refine ⟨-3, C2, ?_, rfl⟩
              unfold BlockOfM
              simp only [h0, h1, h2, Bool.false_eq_true, if_false]
              exact ⟨rfl, trivial⟩
          · refine WpD.ite_true (by tev [l3t, h2]) ?_
            tcall [l3d]
            · exact ⟨ready2, room C2 C2len⟩
            intro r g3 hg3
            simp only [InflateDynamicBlock.spec, memory_withMemory] at hg3
            obtain ⟨C3, run, rfl⟩ := hg3
            refine ⟨r, C3, ?_, by rw [withMemory_withMemory]⟩
            unfold BlockOfM
            simp only [h0, h1, h2, Bool.false_eq_true, if_false, if_true]
            exact run
        · refine WpD.ite_true (by tev [l3t, h1]) ?_
          tcall [l3d]
          · exact ready2
          intro r g3 hg3
          simp only [InflateFixedBlock.spec, memory_withMemory] at hg3
          obtain ⟨C3, run, rfl⟩ := hg3
          refine ⟨r, C3, ?_, by rw [withMemory_withMemory]⟩
          unfold BlockOfM
          simp only [h0, h1, Bool.false_eq_true, if_false, if_true]
          exact run
      · refine WpD.ite_true (by tev [l3t, h0]) ?_
        tcall [l3d]
        · exact ready2
        intro r g3 hg3
        simp only [InflateUncompressedBlock.spec, memory_withMemory] at hg3
        obtain ⟨hr, rfl⟩ := hg3
        refine ⟨r, (uncompressedM C2 H).2, ?_, by rw [withMemory_withMemory]⟩
        unfold BlockOfM
        simp only [h0, if_true]
        rw [hr]
    rintro τ ⟨r, C3, blk, rfl⟩
    have sane2 := ready2.2.2.2.1
    simp only [memory_withMemory] at sane2
    have destIn2 : Valid C2 (hdrOf C2 H).destStart ((hdrOf C2 H).destEnd - (hdrOf C2 H).destStart) := by
      obtain ⟨-, -, -, -, -, ⟨a1, a2, a3, a4⟩, -⟩ := ready2
      simp only [memory_withMemory, withMemory_vars] at a1 a2 a3 a4
      unfold IntermediateSpecs.Valid; omega
    obtain ⟨advC3, -⟩ := Facts.blockOfM_advance H0 (by rw [C2len]; omega) sane2 destIn2 blk
    have advAll : Advance H C0 C3 :=
      Support.advance_trans (Support.advance_trans (Support.advance_trans adv advC1) advC2) advC3
    by_cases hr : r = 0
    · subst hr
      refine WpD.ite_false (by tguard) (.skip ?_)
      refine ⟨C3, upd l3 "res" 0, rfl, by simp [l3d], by simp [l3m], by simp [l3dl], advAll, ?_, ?_⟩
      · intro hv0 r' f run
        simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, if_false, ite_false, l3f] at hv0
        exact k1 hb0 r' f (BlocksRun.more get1 get2 blk hv0 run)
      · intro hv0
        simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, if_false, ite_false, l3f] at hv0
        exact k1 hb0 _ _ (BlocksRun.last get1 get2 blk hv0)
    · refine WpD.ite_true (by tguard) ?_
      tsteps [l3m]
      refine ⟨C3, ?_, ?_⟩
      · refine ⟨r, C3, by rw [hC0]; exact k1 hb0 r C3 (BlocksRun.stop get1 get2 blk hr), fun _ => ⟨rfl, rfl⟩,
          fun h => absurd h hr⟩
      · show Globals.setVar (withMemory γ1 C3) "heap_top" H = withMemory γ C3
        rw [withMemory_setVar, ← hγ1, ← hH, setVar_setVar_self]
  · rintro τ ⟨C, l, rfl, hd, hm, hdl, adv, k1, k2⟩ hg
    have hb0 : BV.relation 32 .eq (l "bfinal") 0 = false := by
      have hv : evalBExpr (BV.eq 32 (V "bfinal") 0) ⟨withMemory γ1 C, l⟩ =
          .ok (BV.relation 32 .eq (l "bfinal") 0) := by tev
      rw [hv] at hg; simpa using hg
    have run := k2 hb0
    rw [hC0.symm] at run
    have Clen : C.length = M.length := by rw [adv.1, C0len]
    have hCC : putHdr C H (hdrOf C H) = C := Support.putHdr_hdrOf H0 (by unfold hdrCells; omega)
    rw [show withMemory γ1 C = withMemory γ1 (putHdr C H (hdrOf C H)) by rw [hCC]]
    have back : ∀ C' : List Int,
        Globals.setVar (withMemory γ1 C') "heap_top" H = withMemory γ C' := by
      intro C'; rw [withMemory_setVar, ← hγ1, ← hH, setVar_setVar_self]
    cases hov : BV.relation 32 .eq (BV.norm 32 (hdrOf C H).overflow) 0
    · refine WpD.ite_true_seq (by tev [hd, hov]) ?_
      tsteps [hm]
      refine ⟨C, ⟨0, C, run, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩
      · simp only [hov, Bool.false_eq_true, if_false]
        exact ⟨rfl, trivial⟩
      · show Globals.setVar (withMemory γ1 (putHdr C H (hdrOf C H))) "heap_top" H = _
        rw [hCC, back]
    · refine WpD.ite_false_seq (by tev [hd, hov]) ?_
      refine WpD.skip_seq ?_
      tstore [hd, hdl]
      tsteps [hm]
      refine ⟨setCell C destLen (BV.norm 32 ((hdrOf C H).dest - (hdrOf C H).destStart)),
        ⟨0, C, run, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩
      · simp only [hov, if_true]
        exact ⟨rfl, trivial⟩
      · show Globals.setVar (withMemory γ1 (setCell (putHdr C H (hdrOf C H)) destLen _)) "heap_top" H = _
        rw [hCC, back]

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section TreeMem
variable {M : List Int} {t : Int} {T : Huff}

end TreeMem

end TinfP.Code
namespace TinfP.BuildTree
namespace BuildTree_FillPure_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace FillPhaseProof

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := bv_norm _ _

theorem relation_eq (width : Nat) (left right : Int) :
    BV.relation width .eq left right = decide (left % 2 ^ width = right % 2 ^ width) := bv_eq _ _ _

theorem relation_ult (width : Nat) (left right : Int) :
    BV.relation width .ult left right = decide (left % 2 ^ width < right % 2 ^ width) := bv_ult _ _ _

theorem binaryTotal_add (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := bv_add _ _ _

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

theorem norm_small {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : BV.norm w v = v := by
  rw [norm_eq]; exact small_mod h0 h1

theorem lenAt_range (L : List Int) (j : Nat) : 0 ≤ lenAt L j ∧ lenAt L j < 256 := by
  unfold lenAt; rw [norm_eq]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

def cnt (L : List Int) (k l : Nat) : Nat :=
  ((List.range k).filter (fun j => decide (lenAt L j = (l : Int)))).length

theorem cnt_zero (L : List Int) (l : Nat) : cnt L 0 l = 0 := by simp [cnt]

theorem cnt_succ (L : List Int) (k l : Nat) :
    cnt L (k + 1) l = cnt L k l + if lenAt L k = (l : Int) then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases e : lenAt L k = (l : Int) <;> simp [e]

def sumTo (c : List Int) (m : Nat) : Int := ((List.range m).map (fun j => c.getD j 0)).sum

theorem sumTo_zero (c : List Int) : sumTo c 0 = 0 := by simp [sumTo]

theorem sumTo_succ (c : List Int) (m : Nat) : sumTo c (m + 1) = sumTo c m + c.getD m 0 := by
  simp [sumTo, List.range_succ]

theorem sumTo_mono {c : List Int} (nonneg : ∀ j, 0 ≤ c.getD j 0) {m : Nat} :
    ∀ m', m ≤ m' → sumTo c m ≤ sumTo c m'
  | 0, h => by have : m = 0 := by omega
               subst this; exact Int.le_refl _
  | m' + 1, h => by
      rcases Nat.lt_or_eq_of_le h with h | h
      · have := sumTo_mono nonneg (m := m) m' (by omega)
        rw [sumTo_succ]; have := nonneg m'; omega
      · subst h; exact Int.le_refl _

theorem getD_set (c : List Int) (p j : Nat) (v : Int) :
    (c.set p v).getD j 0 = if j = p ∧ p < c.length then v else c.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : p = j
  · subst e
    by_cases hp : p < c.length
    · simp [hp]
    · simp [hp]
  · simp [e, Ne.symm e]

theorem sumTo_zeroes {c : List Int} (h : ∀ j, c.getD j 0 = 0) : ∀ m, sumTo c m = 0
  | 0 => sumTo_zero c
  | m + 1 => by rw [sumTo_succ, sumTo_zeroes h m, h]; rfl

theorem sumTo_set (c : List Int) (p : Nat) (v : Int) (hp : p < c.length) :
    ∀ m, sumTo (c.set p v) m = sumTo c m + if p < m then v - c.getD p 0 else 0
  | 0 => by simp [sumTo_zero]
  | m + 1 => by
      rw [sumTo_succ, sumTo_succ, sumTo_set c p v hp m, getD_set]
      by_cases e : m = p
      · subst e; simp [hp]; omega
      · by_cases h : p < m
        · simp [e, h, show p < m + 1 by omega]; omega
        · simp [e, h, show ¬ p < m + 1 by omega]

theorem countsM_inv (L : List Int) (n : Nat) (hn : n ≤ 288)
    (small : ∀ i, i < n → lenAt L i ≤ 15) :
    ∀ k, k ≤ n → ∀ counts maxSym,
      (List.range k).foldl (countStepM L) (some (List.replicate 16 0, BV.norm 32 (-1))) =
        some (counts, maxSym) →
      counts.length = 16 ∧ counts.getD 0 0 = 0 ∧ (∀ j, 0 ≤ counts.getD j 0) ∧
        sumTo counts 16 ≤ k ∧ ∀ l, 1 ≤ l → l ≤ 15 → counts.getD l 0 = cnt L k l := by
  intro k
  induction k with
  | zero =>
      intro _ counts maxSym h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have g : ∀ j, (List.replicate 16 (0 : Int)).getD j 0 = 0 := by
        intro j; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
      refine ⟨by simp, g 0, fun j => by rw [g]; decide, ?_, fun l _ _ => by rw [g, cnt_zero]; rfl⟩
      rw [sumTo_zeroes g]; decide
  | succ k ih =>
      intro hk counts maxSym h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range k).foldl (countStepM L)
          (some (List.replicate 16 0, BV.norm 32 (-1))) with
      | none => rw [hacc] at h; simp [countStepM] at h
      | some acc =>
        obtain ⟨c, m⟩ := acc
        obtain ⟨hlen, h0, hnn, hsum, hcnt⟩ := ih (by omega) c m hacc
        rw [hacc] at h
        have hl := lenAt_range L k
        have hl15 := small k (by omega)
        simp only [countStepM] at h
        split at h
        · split at h
          · rename_i _ heq
            rw [relation_eq] at heq
            simp only [decide_eq_true_eq] at heq
            have hz : lenAt L k = 0 := by
              rw [small_mod hl.1 (by omega)] at heq; simpa using heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hlen, h0, hnn, by omega, fun l h1 h2 => ?_⟩
            rw [cnt_succ, hcnt l h1 h2, hz, if_neg (by omega)]
            simp
          · rename_i _ hne
            rw [relation_eq] at hne
            have hl1 : lenAt L k ≠ 0 := by intro e; rw [e] at hne; simp at hne
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hp : (lenAt L k).toNat < c.length := by omega
            have hc0 := hnn (lenAt L k).toNat
            have hle : c.getD (lenAt L k).toNat 0 ≤ sumTo c 16 := by
              have a1 := sumTo_mono hnn (m := (lenAt L k).toNat + 1) 16 (by omega)
              have a2 := sumTo_mono hnn (m := 0) (lenAt L k).toNat (by omega)
              rw [sumTo_succ] at a1; rw [sumTo_zero] at a2; omega
            have hval : BV.binaryTotal 16 .add (BV.norm 16 (c.getD (lenAt L k).toNat 0)) 1 =
                c.getD (lenAt L k).toNat 0 + 1 := by
              rw [binaryTotal_add, norm_small (w := 16) hc0 (by omega),
                small_mod (w := 16) (v := c.getD (lenAt L k).toNat 0 + 1) (by omega) (by omega)]
            rw [hval]
            refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
            · rw [getD_set]; simp only [show ¬ (0 = (lenAt L k).toNat) by omega, false_and,
                if_false]; exact h0
            · intro j; rw [getD_set]; split
              · omega
              · exact hnn j
            · rw [sumTo_set c _ _ hp]; simp only [show (lenAt L k).toNat < 16 by omega, if_true]
              omega
            · intro l h1 h2
              rw [getD_set, cnt_succ, Int.natCast_add, ← hcnt l h1 h2]
              by_cases e : l = (lenAt L k).toNat
              · rw [if_pos ⟨e, hp⟩, if_pos (by omega), e]; simp
              · rw [if_neg (fun h => e h.1), if_neg (by omega)]; simp
        · simp at h

def offStep (counts : List Int) (acc : Option (Int × Int × List Int)) (i : Nat) :
    Option (Int × Int × List Int) :=
  match acc with
  | none => none
  | some (available, numCodes, offs) =>
      let used := BV.norm 16 (counts.getD i 0)
      if BV.relation 32 .ult available used then none
      else
        some (BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub available used),
          BV.binaryTotal 32 .add numCodes used, offs.set i (BV.norm 16 numCodes))

theorem offsetsM_eq (counts : List Int) :
    offsetsM counts = (List.range 16).foldl (offStep counts) (some (1, 0, List.replicate 16 0)) :=
  rfl

theorem offsets_inv (c : List Int) (nonneg : ∀ j, 0 ≤ c.getD j 0) (tot : sumTo c 16 ≤ 288) :
    ∀ m, m ≤ 16 → ∀ a nc o,
      (List.range m).foldl (offStep c) (some (1, 0, List.replicate 16 0)) = some (a, nc, o) →
      nc = sumTo c m ∧ o.length = 16 ∧ ∀ l, l < m → o.getD l 0 = sumTo c l := by
  intro m
  induction m with
  | zero =>
      intro _ a nc o h
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp [sumTo_zero], by simp, fun l h => by omega⟩
  | succ m ih =>
      intro hm a nc o h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases hacc : (List.range m).foldl (offStep c) (some (1, 0, List.replicate 16 0)) with
      | none => rw [hacc] at h; simp [offStep] at h
      | some acc =>
        obtain ⟨a0, nc0, o0⟩ := acc
        obtain ⟨hnc, hlen, ho⟩ := ih (by omega) a0 nc0 o0 hacc
        rw [hacc] at h
        have s1 := sumTo_mono nonneg (m := m + 1) 16 hm
        have s0 := sumTo_mono nonneg (m := 0) m (by omega)
        rw [sumTo_succ] at s1; rw [sumTo_zero] at s0
        have hu0 := nonneg m
        have hu : BV.norm 16 (c.getD m 0) = c.getD m 0 := norm_small hu0 (by omega)
        simp only [offStep, hu] at h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          rw [binaryTotal_add, hnc, small_mod (by omega) (by omega),
            norm_small (by omega) (by omega)]
          refine ⟨by rw [sumTo_succ], by simp [hlen], fun l hl => ?_⟩
          rw [getD_set]
          by_cases e : l = m
          · subst e; simp [show l < o0.length by omega]
          · simp [e]; exact ho l (by omega)

end FillPhaseProof

end BuildTree_FillPure_
end TinfP.BuildTree
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (cnt cnt_succ offStep offsetsM_eq)
section Model
variable {T0 : Huff} {L : List Int} {num : Int} {cs : List Int} {ms : Int}

end Model

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (offsetsM_eq cnt_succ)
end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtModel
variable {C : List Int} {h0 h1 h2 h3 h4 : Hdr} {LT DT cl : Huff} {hlit hdist hclen res : Int}
  {Ls : List Int}

end DtModel

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtRef
variable {C : List Int} {d : Int} {h h' : Hdr} {LT DT LT' DT' : Huff}

variable (d0 : 0 ≤ d) (fit : d + 618 ≤ C.length) (sL : LT.WellSized) (sD : DT.WellSized)
include d0 fit sL sD

end DtRef

section DtInv
variable {C X : List Int} {d H : Int} {h h' : Hdr} {LT LT' : Huff}
variable (d0 : 0 ≤ d) (dH : d + 618 ≤ H) (HC : H ≤ C.length)
include d0 dH HC

end DtInv

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- The globals of `tinf_decode_trees` once `lengths` is allocated. -/
abbrev g1 (γ : Globals) : Globals := γ.setVar "heap_top" (γ.vars "heap_top" + 320)

section DtCalls
variable {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} {l : Var → Int} {x : Var}
  {args : List Expr} {c : Cmd} {Q : Exit → Prop}
end DtCalls

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code
end TinfP.Code

theorem tinf_tinf_uncompress_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.Uncompress.contract Tinf.Specs.library.table "tinf_uncompress" := by
  exact TinfP.Code.uncompress_wp
