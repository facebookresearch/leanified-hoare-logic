set_option linter.unusedVariables false

namespace TinfP

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- The memory a block step ends with. -/
def _root_.LHL.Bench.Clib.Tinf.IntermediateSpecs.BlockStep.contents : BlockStep → List Int
  | .done _ contents => contents
  | .next contents => contents

theorem _root_.LHL.Bench.Clib.Zlib.ZlibFormat.adlerSums_cons (initial : Nat × Nat) (byte : Nat)
    (bytes : List Nat) :
    ZlibFormat.adlerSums initial (byte :: bytes) =
      ZlibFormat.adlerSums (ZlibFormat.adlerStep initial byte) bytes := rfl

theorem _root_.LHL.Bench.Clib.Zlib.ZlibFormat.adlerSums_append (initial : Nat × Nat)
    (left right : List Nat) :
    ZlibFormat.adlerSums initial (left ++ right) =
      ZlibFormat.adlerSums (ZlibFormat.adlerSums initial left) right := by
  simp [ZlibFormat.adlerSums, List.foldl_append]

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

/-- The symbols of code length `w`, in order. -/
def symsOfLength (L : List Nat) (w : Nat) : List Nat :=
  (List.range L.length).filter fun i => L.getD i 0 == w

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

end Support_AdvanceTrans_
end TinfP.Support
namespace TinfP.Support
namespace Support_AgreeBelowSlice_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_AgreeBelowSlice_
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

end Support_PutTreeTreeOf_
end TinfP.Support
namespace TinfP.Support
namespace Support_SliceWriteBlockApart_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_SliceWriteBlockApart_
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

theorem writeBlock_writeBlock {contents first second : List Int} {base : Int} (nonneg : 0 ≤ base)
    (same : first.length = second.length) (fits : base.toNat + first.length ≤ contents.length) :
    writeBlock (writeBlock contents base first) base second = writeBlock contents base second := by
  have _ := nonneg
  have hb : (contents.take base.toNat).length = base.toNat := by simp; omega
  simp only [writeBlock, List.append_assoc, List.take_append, List.drop_append, hb, ← same]
  simp [List.take_take, List.drop_drop]
  omega

end Support_WriteBlockWriteBlock_
export Support_WriteBlockWriteBlock_ (writeBlock_writeBlock)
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

end Facts_GetbitsBaseMAdvance_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_DecodeSymMAdvance_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeSymMSome_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem binaryTotal_add' (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub' (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul' (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem relation_slt32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem relation_sle32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .sle left right = decide (left ≤ right) := by
  bv_omega

/-- Codes of length `1 .. l`: the `base` of `tinf_decode_symbol` at length `l + 1`. -/
def codesBelow (t : Huff) (l : Nat) : Int :=
  ((List.range l).map fun i => t.count (i + 1)).sum

theorem codesBelow_succ (t : Huff) (l : Nat) :
    codesBelow t (l + 1) = codesBelow t l + t.count (l + 1) := by
  simp [codesBelow, List.range_succ, List.sum_append]

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

theorem count_lt (t : Huff) (l : Nat) : t.count l < 65536 := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_lt_of_pos _ (by decide)

theorem codesBelow_mono (t : Huff) (l k : Nat) (le : l ≤ k) :
    codesBelow t l ≤ codesBelow t k := by
  induction k with
  | zero => have : l = 0 := by omega
            subst this; exact Int.le_refl _
  | succ k ih =>
      rcases Nat.lt_or_ge l (k + 1) with lt | ge
      · rw [codesBelow_succ]; have := ih (by omega); have := count_nonneg t (k + 1); omega
      · have : l = k + 1 := by omega
        subst this; exact Int.le_refl _

theorem codesBelow_nonneg (t : Huff) (l : Nat) : 0 ≤ codesBelow t l :=
  codesBelow_mono t 0 l (Nat.zero_le _)

theorem kraftLeft_le (t : Huff) (l : Nat) : kraftLeft t l ≤ 2 ^ l := by
  induction l with
  | zero => simp [kraftLeft]
  | succ l ih =>
      simp only [kraftLeft]
      have := count_nonneg t (l + 1)
      rw [Int.pow_succ]; omega

theorem kraftLeft_le_small (t : Huff) (l : Nat) (le : l ≤ 14) :
    kraftLeft t l ≤ 16384 := by
  have k := kraftLeft_le t l
  have : (2 : Int) ^ l ≤ 2 ^ 14 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) le
    exact_mod_cast this
  exact Int.le_trans k this

theorem len_sle (n : Nat) (le : n ≤ 15) : BV.relation 32 .sle (n : Int) 15 = true := by
  rw [relation_sle32' _ _ (by omega) (by omega)]; simp; omega

theorem len_add (n : Nat) (le : n ≤ 15) :
    BV.binaryTotal 32 .add (n : Int) 1 = ((n + 1 : Nat) : Int) := by
  rw [binaryTotal_add']
  have : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [this, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl

theorem sint32_small (n : Nat) (le : n ≤ 15) : sint32 (n : Int) = n := by
  unfold sint32
  have : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [norm_eq', this, Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem loop_some {contents : List Int} {t : Huff} (decodable : Decodable t) :
    ∀ k l : Nat, l + k = 15 → ∀ (offs : Int) (h : Hdr), HdrSane h → 0 ≤ offs →
      offs < kraftLeft t l →
      ∃ base' offs' h', decodeLoopM contents t (k + 1) (codesBelow t l) offs (l + 1) h =
        some (base', offs', h') ∧ 0 ≤ base' ∧ 0 ≤ offs' ∧ base' + offs' < 288 := by
  obtain ⟨kraftNonneg, kraftEnd, total⟩ := decodable
  have totalBelow : codesBelow t 15 ≤ 288 := total
  intro k
  induction k with
  | zero =>
      intro l hl offs h _ offsLow offsHigh
      have : l = 15 := by omega
      subst this; omega
  | succ k ih =>
      intro l hl offs h sane offsLow offsHigh
      have l14 : l ≤ 14 := by omega
      obtain ⟨advance, _, bitLow, bitHigh⟩ :=
        getbitsM_advance (contents := contents) (num := 1) sane (by decide) (by decide)
      have sane' : HdrSane (getbitsM contents h 1).2 := advance.2.2.2.2.2
      have bitHigh' : (getbitsM contents h 1).1 < 2 := by simpa using bitHigh
      have kl := kraftLeft_le_small t l (by omega)
      have cnt0 := count_nonneg t (l + 1)
      have cnt1 := count_lt t (l + 1)
      have bl0 := codesBelow_nonneg t l
      have blSucc := codesBelow_succ t l
      have blMono := codesBelow_mono t (l + 1) 15 (by omega)
      have kNext : kraftLeft t (l + 1) = 2 * kraftLeft t l - t.count (l + 1) := rfl
      have offsEq : BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul 2 offs)
          (getbitsM contents h 1).1 = 2 * offs + (getbitsM contents h 1).1 := by
        rw [binaryTotal_add', binaryTotal_mul', Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
      have sint := sint32_small (l + 1) (Nat.succ_le_succ l14)
      have cEq : BV.norm 16 (t.counts.getD (sint32 ((l + 1 : Nat) : Int)).toNat 0) =
          t.count (l + 1) := by
        rw [sint]; rfl
      have lenLe := len_sle (l + 1) (Nat.succ_le_succ l14)
      simp only [decodeLoopM]
      push_cast at cEq lenLe
      rw [offsEq, lenLe, if_pos rfl, cEq]
      clear sint cEq lenLe
      rw [relation_slt32' _ _ (by omega) (by omega)]
      by_cases stop : 2 * offs + (getbitsM contents h 1).1 < t.count (l + 1)
      · rw [if_pos (by simpa using stop)]
        exact ⟨_, _, _, rfl, bl0, by omega, by omega⟩
      · rw [if_neg (by simpa using stop)]
        have baseEq : BV.binaryTotal 32 .add (codesBelow t l) (t.count (l + 1)) =
            codesBelow t (l + 1) := by
          rw [binaryTotal_add', Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have offsEq' : BV.binaryTotal 32 .sub (2 * offs + (getbitsM contents h 1).1)
            (t.count (l + 1)) = 2 * offs + (getbitsM contents h 1).1 - t.count (l + 1) := by
          rw [binaryTotal_sub', Int.emod_eq_of_lt (by omega) (by omega)]
        have lenEq : BV.binaryTotal 32 .add ((l : Int) + 1) 1 = ((l + 1 + 1 : Nat) : Int) := by
          have := len_add (l + 1) (by omega); push_cast at this; exact this
        rw [baseEq, offsEq', lenEq]
        exact ih (l + 1) (by omega) _ _ sane' (by omega) (by omega)

theorem decodeSymM_some {contents : List Int} {h : Hdr} {t : Huff} (sane : HdrSane h)
    (decodable : Decodable t) :
    ∃ sym h', decodeSymM contents h t = some (sym, h') := by
  obtain ⟨base, offs, h', run, base0, offs0, bound⟩ :=
    loop_some (contents := contents) decodable 15 0 rfl 0 h sane (Int.le_refl _)
      (by simp [kraftLeft])
  have run' : decodeLoopM contents t 16 0 0 1 h = some (base, offs, h') := run
  have index : BV.binaryTotal 32 .add base offs = base + offs := by
    rw [binaryTotal_add', Int.emod_eq_of_lt (by omega) (by omega)]
  unfold decodeSymM
  rw [run']
  simp only [index, relation_sle32' 0 (base + offs) (by omega) (by omega),
    relation_slt32' (base + offs) 288 (by omega) (by omega)]
  simp only [decide_eq_true (by omega : (0 : Int) ≤ base + offs),
    decide_eq_true (by omega : base + offs < 288), Bool.and_self, if_true]
  exact ⟨_, _, rfl⟩

end Facts_DecodeSymMSome_
export Facts_DecodeSymMSome_ (decodeSymM_some)
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_ReaderLocal_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def Inside (lo hi : Int) (h : Hdr) : Prop :=
  lo ≤ h.source ∧ h.source ≤ hi ∧ h.sourceEnd = hi

theorem step_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    {h : Hdr} (hin : Inside lo hi h) :
    refillStepM c h = refillStepM c' h ∧ Inside lo hi (refillStepM c h) := by
  obtain ⟨h1, h2, h3⟩ := hin
  unfold refillStepM
  by_cases hne : h.source ≠ h.sourceEnd
  · have hlt : h.source < hi := by omega
    rw [same h.source h1 hlt]
    simp only [if_pos hne]
    exact ⟨trivial, by simp only [Inside]; omega⟩
  · simp only [if_neg hne]
    exact ⟨trivial, by simp only [Inside]; omega⟩

theorem loop_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    (num : Int) : ∀ (fuel : Nat) (h : Hdr), Inside lo hi h →
    refillLoopM c num fuel h = refillLoopM c' num fuel h ∧ Inside lo hi (refillLoopM c num fuel h)
  | 0, h, hin => ⟨rfl, hin⟩
  | fuel + 1, h, hin => by
    simp only [refillLoopM]
    split
    · obtain ⟨e, hin'⟩ := step_eq same hin
      rw [← e]
      exact loop_eq same num fuel _ hin'
    · exact ⟨rfl, hin⟩

theorem getbits_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    (num : Int) (h : Hdr) (hin : Inside lo hi h) :
    getbitsM c h num = getbitsM c' h num ∧ Inside lo hi (getbitsM c h num).2 := by
  obtain ⟨e, hin'⟩ := loop_eq same num 5 h hin
  simp only [getbitsM, refillM]
  rw [← e]
  exact ⟨rfl, hin'⟩

theorem decode_eq {c c' : List Int} {lo hi : Int}
    (same : ∀ address : Int, lo ≤ address → address < hi → cell c address = cell c' address)
    (t : Huff) : ∀ (fuel : Nat) (base offs len : Int) (h : Hdr), Inside lo hi h →
    decodeLoopM c t fuel base offs len h = decodeLoopM c' t fuel base offs len h
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, base, offs, len, h, hin => by
    obtain ⟨e, hin'⟩ := getbits_eq same 1 h hin
    simp only [decodeLoopM]
    rw [← e]
    split
    · split
      · rfl
      · exact decode_eq same t fuel _ _ _ _ hin'
    · rfl

theorem reader_local {c c' : List Int} {h : Hdr} (ordered : h.source ≤ h.sourceEnd)
    (same : ∀ address : Int, h.source ≤ address → address < h.sourceEnd →
      cell c address = cell c' address) :
    (∀ num, refillM c h num = refillM c' h num) ∧ (∀ num, getbitsM c h num = getbitsM c' h num) ∧
      (∀ num base, getbitsBaseM c h num base = getbitsBaseM c' h num base) ∧
      (∀ t, decodeSymM c h t = decodeSymM c' h t) := by
  have hin : Inside h.source h.sourceEnd h := ⟨Int.le_refl _, ordered, rfl⟩
  refine ⟨fun num => (loop_eq same num 5 h hin).1, fun num => (getbits_eq same num h hin).1,
    fun num base => ?_, fun t => ?_⟩
  · simp only [getbitsBaseM]
    rw [(getbits_eq same num h hin).1]
  · simp only [decodeSymM]
    rw [decode_eq same t 16 0 0 1 h hin]

end Facts_ReaderLocal_
export Facts_ReaderLocal_ (reader_local)
end TinfP.Facts
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

abbrev F : ProcTable := LHL.Bench.Clib.Tinf.Specs.library.table
abbrev specs : List (PName × Contract) := LHL.Bench.Clib.Tinf.Specs.contractTable
abbrev Γ : Contracts := specContracts F specs

theorem withMemory_arrs_mem (γ : Globals) (M : List Int) : (withMemory γ M).arrs "mem" = M := by
  simp [withMemory, Globals.putArr]
theorem withMemory_withMemory (γ : Globals) (M M' : List Int) :
    withMemory (withMemory γ M) M' = withMemory γ M' := by
  simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
theorem withMemory_self (γ : Globals) : withMemory γ (memory γ) = γ := by
  cases γ; simp only [withMemory, Globals.putArr, memory, GlobalState.mk.injEq, true_and]
  funext a; simp [upd]; intro h; subst h; rfl
theorem memory_withMemory (γ : Globals) (M : List Int) : memory (withMemory γ M) = M :=
  withMemory_arrs_mem γ M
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

/-- A guard known true, read as a proposition. -/
theorem guard_true {b : BExpr} {σ : State} {p : Prop} [Decidable p]
    (hv : evalBExpr b σ = .ok (decide p)) (hg : evalBExpr b σ = .ok true) : p := by
  rw [hv] at hg; simpa using hg
/-- A guard known false, read as a proposition. -/
theorem guard_false {b : BExpr} {σ : State} {p : Prop} [Decidable p]
    (hv : evalBExpr b σ = .ok (decide p)) (hg : evalBExpr b σ = .ok false) : ¬ p := by
  rw [hv] at hg; simpa using hg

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

theorem entry_state {γ : Globals} {d : Int} (ready : DataOk γ d) (l : Var → Int) :
    (⟨γ, l⟩ : State) = ⟨withMemory γ (putHdr (memory γ) d (hdrOf (memory γ) d)), l⟩ := by
  obtain ⟨d0, fits, -⟩ := dataOk_d ready
  rw [Support.putHdr_hdrOf d0 (by unfold hdrCells; omega), withMemory_self]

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

theorem putHdr_putHdr {M : List Int} {d : Int} {h h' : Hdr} (d0 : 0 ≤ d) (fits : d + 8 ≤ M.length) :
    putHdr (putHdr M d h) d h' = putHdr M d h' :=
  Support.writeBlock_writeBlock d0 rfl (by simp only [Hdr.cells, List.length_cons, List.length_nil]; omega)

theorem count_read {c : List Int} {t : Int} {k : Nat} (ht : 0 ≤ t)
    (fits : t + 305 ≤ c.length) (hk : k < 16) :
    (treeOf c t).counts.getD k 0 = cell c (t + k) := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), if_pos (by omega)]
  congr 2
  omega

theorem symbol_read {c : List Int} {t : Int} {k : Nat} (ht : 0 ≤ t)
    (fits : t + 305 ≤ c.length) (hk : k < 288) :
    (treeOf c t).symbols.getD k 0 = cell c (t + 16 + k) := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), if_pos (by omega)]
  congr 2
  omega

theorem fold_sint32 (v : Int) : BV.norm 32 (v + 2147483648) - 2147483648 = sint32 v := rfl

theorem sint32_small {x : Int} (lo : 0 ≤ x) (hi : x < 2147483648) : sint32 x = x := by
  unfold sint32; bv_omega

/-- The header put back advanced, `dest` kept: `DataOk` still holds (any earlier
advance of the same data). -/
theorem dataOk_putHdr' {γ : Globals} {d : Int} {M : List Int} {h0 hk : Hdr}
    (ready : DataOk (withMemory γ M) d) (hM : hdrOf M d = h0) (adv : HdrAdvance h0 hk)
    (same : hk.dest = h0.dest) :
    DataOk (withMemory γ (putHdr M d hk)) d := by
  have := (dataOk_putHdr (h' := hk) ready (by rw [memory_withMemory, hM]; exact adv)
    (by rw [memory_withMemory, hM]; exact same)).1
  rwa [memory_withMemory, withMemory_withMemory] at this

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

theorem add_nat (a b : Nat) (h : a + b < 2 ^ 32) :
    BV.binaryTotal 32 .add (a : Int) (b : Int) = ((a + b : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem urem_nat (a : Nat) (h : a < 2 ^ 32) :
    BV.binaryTotal 32 .urem (a : Int) 65521 = ((a % 65521 : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

theorem norm8 (b : Int) (h0 : 0 ≤ b) (h1 : b < 256) : BV.norm 8 b = ((b.toNat : Nat) : Int) := by
  simp only [bv_norm, bv_add, bv_sub, bv_mul, bv_eq, bv_ult, bv_ule, bv_slt, bv_sle, bv_shl, bv_lshr,
    bv_urem, bv_udiv, bv_not, Int.bmod_def, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    sint32, Int.reducePow, Int.reduceAdd, Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceSub,
    Int.reduceToNat, Int.reduceNeg, Nat.reducePow, Int.natCast_pow, Int.cast_ofNat_Int] at *
  repeat' split
  all_goals omega

def rawSums (init : Nat × Nat) (bytes : List Nat) : Nat × Nat :=
  bytes.foldl (fun s b => (s.1 + b, s.2 + (s.1 + b))) init

theorem adlerSums_mod (bytes : List Nat) : ∀ x y : Nat,
    ZlibFormat.adlerSums (x % 65521, y % 65521) bytes =
      ((rawSums (x, y) bytes).1 % 65521, (rawSums (x, y) bytes).2 % 65521) := by
  induction bytes with
  | nil => intro x y; rfl
  | cons b rest ih =>
    intro x y
    rw [ZlibFormat.adlerSums_cons]
    have : ZlibFormat.adlerStep (x % 65521, y % 65521) b =
        ((x + b) % 65521, (y + (x + b)) % 65521) := by
      simp only [ZlibFormat.adlerStep, Prod.mk.injEq]
      omega
    rw [this, ih]
    rfl

theorem adlerSums_lt (bytes : List Nat) : ∀ s : Nat × Nat, s.1 < 65521 → s.2 < 65521 →
    (ZlibFormat.adlerSums s bytes).1 < 65521 ∧ (ZlibFormat.adlerSums s bytes).2 < 65521 := by
  induction bytes with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons b rest ih =>
    intro s _ _
    rw [ZlibFormat.adlerSums_cons]
    exact ih (ZlibFormat.adlerStep s b) (by simp only [ZlibFormat.adlerStep]; omega)
      (by simp only [ZlibFormat.adlerStep]; omega)

theorem fold_eq (chunk : List Int) (bytes : ByteString chunk) : ∀ x y k : Nat,
    x ≤ 65520 + 255 * k → 2 * y ≤ 131040 * (k + 1) + 255 * (k * (k + 1)) →
    k + chunk.length ≤ 5552 →
    chunk.foldl adlerByteM ((x : Int), (y : Int)) =
        (((rawSums (x, y) (chunk.map Int.toNat)).1 : Int),
          ((rawSums (x, y) (chunk.map Int.toNat)).2 : Int)) ∧
      (rawSums (x, y) (chunk.map Int.toNat)).1 < 2 ^ 32 ∧
      (rawSums (x, y) (chunk.map Int.toNat)).2 < 2 ^ 32 := by
  induction chunk with
  | nil =>
    intro x y k hx hy hk
    have hkk : k * (k + 1) ≤ 5552 * 5553 := Nat.mul_le_mul (by simp at hk; omega) (by simp at hk; omega)
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [rawSums, List.map_nil, List.foldl_nil] <;> omega
  | cons b rest ih =>
    intro x y k hx hy hk
    have hb := bytes b List.mem_cons_self
    have hrest : ByteString rest := fun v hv => bytes v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons] at hk
    have hkk : k * (k + 1) ≤ 5551 * 5552 := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hbt : b = ((b.toNat : Nat) : Int) := by omega
    have step : adlerByteM ((x : Int), (y : Int)) b =
        (((x + b.toNat : Nat) : Int), ((y + (x + b.toNat) : Nat) : Int)) := by
      simp only [adlerByteM]
      rw [norm8 b hb.1 hb.2, add_nat _ _ (by omega), add_nat _ _ (by omega)]
    rw [List.foldl_cons, step, List.map_cons]
    exact ih hrest _ _ (k + 1) (by omega) (by rw [hsq]; omega) (by omega)

theorem chunk_eq (chunk : List Int) (bytes : ByteString chunk)
    (short : chunk.length ≤ 5552) (x y : Nat) (hx : x < 65521) (hy : y < 65521) :
    adlerChunkM ((x : Int), (y : Int)) chunk =
      (((ZlibFormat.adlerSums (x, y) (chunk.map Int.toNat)).1 : Int),
        ((ZlibFormat.adlerSums (x, y) (chunk.map Int.toNat)).2 : Int)) := by
  obtain ⟨he, h1, h2⟩ := fold_eq chunk bytes x y 0 (by omega) (by omega) (by omega)
  simp only [adlerChunkM, Adler32.A32_BASE]
  rw [he, urem_nat _ h1, urem_nat _ h2]
  have := adlerSums_mod (chunk.map Int.toNat) x y
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  rw [this]

theorem loop_eq : ∀ (n : Nat) (bytes : List Int), bytes.length ≤ n → ByteString bytes →
    ∀ x y : Nat, x < 65521 → y < 65521 →
    adlerLoopM ((x : Int), (y : Int)) bytes =
      (((ZlibFormat.adlerSums (x, y) (bytes.map Int.toNat)).1 : Int),
        ((ZlibFormat.adlerSums (x, y) (bytes.map Int.toNat)).2 : Int)) := by
  intro n
  induction n with
  | zero =>
    intro bytes hlen _ x y _ _
    have : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [adlerLoopM]
    rfl
  | succ n ih =>
    intro bytes hlen hbytes x y hx hy
    by_cases hnil : bytes = []
    · subst hnil
      rw [adlerLoopM]
      rfl
    · rw [adlerLoopM, if_neg hnil]
      have htake : ByteString (bytes.take 5552) := fun v hv => hbytes v (List.mem_of_mem_take hv)
      have hdrop : ByteString (bytes.drop 5552) := fun v hv => hbytes v (List.mem_of_mem_drop hv)
      have hne : bytes.length ≠ 0 := fun h => hnil (List.eq_nil_of_length_eq_zero h)
      have hlt := adlerSums_lt ((bytes.take 5552).map Int.toNat) (x, y) hx hy
      rw [chunk_eq _ htake (by simp; omega) x y hx hy]
      rw [ih _ (by simp; omega) hdrop _ _ hlt.1 hlt.2]
      rw [← ZlibFormat.adlerSums_append, ← List.map_append, List.take_append_drop]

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

theorem hdrAdvance_trans {first second third : Hdr} (left : HdrAdvance first second)
    (right : HdrAdvance second third) : HdrAdvance first third := by
  unfold HdrAdvance HdrSane at *
  omega

end Facts_BlockStepMAdvance_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockRunAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_BlockRunAdvance_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BuildTreeM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

namespace BuildTreeMFacts

theorem norm_eq (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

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

theorem sint32_small {m : Int} (h0 : 0 ≤ m) (h1 : m < 288) : sint32 m = m := by
  unfold sint32; rw [norm_eq, small_mod (by omega) (by omega)]; omega

end BuildTreeMFacts

end Facts_BuildTreeM_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_DecodeTreesM_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h := by
  unfold HdrAdvance; exact ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

theorem hdrAdvance_trans {h1 h2 h3 : Hdr} (a : HdrAdvance h1 h2) (b : HdrAdvance h2 h3) :
    HdrAdvance h1 h3 := by
  unfold HdrAdvance at *
  obtain ⟨a1, a2, a3, a4, a5, _⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  exact ⟨by rw [b1, a1], by omega, by rw [b3, a3], by rw [b4, a4], by omega, b6⟩

end Facts_DecodeTreesM_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_FixedTrees_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_FixedTrees_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_UncompressedMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Facts_UncompressedMAdvance_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_BlockOfMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

open LHL.Task.TinfP.Support

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

end Facts_BlockOfMAdvance_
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

theorem binaryTotal_add' (width : Nat) (left right : Int) :
    BV.binaryTotal width .add left right = (left + right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_sub' (width : Nat) (left right : Int) :
    BV.binaryTotal width .sub left right = (left - right) % 2 ^ width := by
  bv_omega

theorem binaryTotal_mul' (width : Nat) (left right : Int) :
    BV.binaryTotal width .mul left right = left * right % 2 ^ width := by
  bv_omega

theorem relation_slt32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .slt left right = decide (left < right) := by
  bv_omega

theorem relation_sle32' (left right : Int) (leftRange : 0 ≤ left ∧ left < 2147483648)
    (rightRange : 0 ≤ right ∧ right < 2147483648) :
    BV.relation 32 .sle left right = decide (left ≤ right) := by
  bv_omega

theorem count_nonneg (t : Huff) (l : Nat) : 0 ≤ t.count l := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_nonneg _ (by decide)

theorem count_lt (t : Huff) (l : Nat) : t.count l < 65536 := by
  unfold Huff.count; rw [norm_eq']; exact Int.emod_lt_of_pos _ (by decide)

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

theorem norm8 {s : Nat} (h : s < 256) : BV.norm 8 (s : Int) = s := by
  bv_omega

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

end Meaning_CountsMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FillMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def F (L : List Nat) (m : Nat) : List Nat :=
  (List.range m).flatMap fun l => symsOfLength L (l + 1)

end Meaning_FillMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_OffsetsMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def cnt (L : List Nat) (j : Nat) : Nat := if j = 0 then 0 else countOf L j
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

end DecodeTreesHeadFormat

end Meaning_DecodeTreesHeadFormat_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_LengthsLoopFormat_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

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

theorem hdrAdvance_refl {h : Hdr} (sane : HdrSane h) : HdrAdvance h h :=
  ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane⟩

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

end Meaning_UncompressRunFrame_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_ZlibRunCorrect_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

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
end Hdr2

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

/-- Reading the source through a header put back at `d`: the source lies apart. -/
theorem getbitsM_putHdr {M : List Int} {d : Int} {hk : Hdr} {n : Int} (d0 : 0 ≤ d)
    (fits : d + 8 ≤ M.length) (ordered : hk.source ≤ hk.sourceEnd)
    (apart : hk.sourceEnd ≤ d ∨ d + 8 ≤ hk.source) (s0 : 0 ≤ hk.source) :
    getbitsM (putHdr M d hk) hk n = getbitsM M hk n :=
  (Facts.reader_local ordered (fun a lo hi => cell_putHdr_out d0 fits (by omega) (by omega))).2.1 n

theorem decodeSymbol_wp : ProcWp Γ DecodeSymbol.contract F "tinf_decode_symbol" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨d, _ | ⟨t, _ | _⟩⟩ <;> simp [tinf_decode_symbol] at hlen
  simp only [DecodeSymbol.contract, ReturnSpec.toContract, Contract.returning,
    DecodeSymbol.spec] at hpre ⊢
  obtain ⟨ready, treeIn, decodable⟩ := hpre
  obtain ⟨d0, fits, dtop, topLen⟩ := dataOk_d ready
  have dsize : Data.size = 618 := rfl
  have tt : t = d + 8 ∨ t = d + 313 := treeIn
  have sane := ready.2.2.2.1
  have apart : d + 618 ≤ (hdrOf (memory γ) d).source ∨
      (hdrOf (memory γ) d).source + ((hdrOf (memory γ) d).sourceEnd - (hdrOf (memory γ) d).source) ≤ d := by
    have := ready.2.2.2.2.2.2.1 (_, _) (List.mem_cons_self ..); simpa [Disjoint, dsize] using this
  have srcFF : StaticMemory.firstFree ≤ (hdrOf (memory γ) d).source := ready.2.2.2.2.1.1
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  obtain ⟨sym, h', dec⟩ := Facts.decodeSymM_some (contents := memory γ) sane decodable
  obtain ⟨⟨bF, oF, hF⟩, run⟩ : ∃ r, decodeLoopM (memory γ) (treeOf (memory γ) t) 16 0 0 1
      (hdrOf (memory γ) d) = some r := by
    cases hr : decodeLoopM (memory γ) (treeOf (memory γ) t) 16 0 0 1 (hdrOf (memory γ) d) with
    | none => simp [decodeSymM, hr] at dec
    | some r => exact ⟨r, rfl⟩
  have dec' := dec
  simp only [decodeSymM, run] at dec'
  split at dec'
  rotate_left
  · cases dec'
  rename_i check
  simp only [Option.some.injEq, Prod.mk.injEq] at dec'
  obtain ⟨rfl, rfl⟩ := dec'
  show WpD F Γ tinf_decode_symbolBody _ ⟨γ, assignParams ["d", "t"] [d, t]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (fun _ => (0 : Int)) ("t" : Var) t) ("d" : Var) d = l0
  have l0d : l0 "d" = d := by rw [← hl0]; rfl
  have l0t : l0 "t" = t := by rw [← hl0]; rfl
  rw [entry_state ready]
  generalize hM : memory γ = M at *
  generalize hh0 : hdrOf M d = h0 at *
  generalize hT : treeOf M t = T at *
  unfold tinf_decode_symbolBody
  tsteps
  refine WpD.while_seq (fun τ => ∃ hk : Hdr, τ.glob = withMemory γ (putHdr M d hk) ∧
      HdrAdvance h0 hk ∧ hk.dest = h0.dest ∧ τ.loc "d" = d ∧ τ.loc "t" = t ∧
      ((τ.loc "go" = 1 ∧ 1 ≤ τ.loc "len" ∧ τ.loc "len" ≤ 16 ∧
        ∃ n, decodeLoopM M T n (τ.loc "base") (τ.loc "offs") (τ.loc "len") hk = some (bF, oF, hF)) ∨
       (τ.loc "go" = 0 ∧ (bF, oF, hF) = (τ.loc "base", τ.loc "offs", hk))))
    ⟨h0, rfl, hdrAdvance_refl sane, rfl, by simp [l0d], by simp [l0t], Or.inl ⟨by simp, by simp, by simp, 16,
      by simpa using run⟩⟩ ?_ ?_ ?_
  · rintro ⟨g, l⟩ -
    exact ⟨_, by tev⟩
  · rintro ⟨g, l⟩ ⟨hk, rfl, adv, kdest, hd, ht, inv⟩ hg
    simp only at hd ht inv
    rcases inv with ⟨go1, l1, l16, n, loop⟩ | ⟨go0, -⟩
    rotate_left
    · have := guard_true (p := l "go" = 1) (by tev) hg; omega
    cases n with
    | zero => simp [decodeLoopM] at loop
    | succ n =>
    obtain ⟨e1, s1, ds1, de1, dd1, sk⟩ := adv
    obtain ⟨sk0, sk1, sk2, sk3, sk4⟩ := sk
    have readyK : DataOk (withMemory γ (putHdr M d hk)) d :=
      dataOk_putHdr' (by rw [← hM, withMemory_self]; exact ready) hh0
        ⟨e1, s1, ds1, de1, dd1, sk0, sk1, sk2, sk3, sk4⟩ (by omega)
    have gbEq := getbitsM_putHdr (n := 1) d0 fits sk2 (by omega) (by omega)
    obtain ⟨advG, destG, gb0, gb1⟩ := Facts.getbitsM_advance (contents := M) (num := 1)
      ⟨sk0, sk1, sk2, sk3, sk4⟩ (by decide) (by decide)
    simp only [decodeLoopM] at loop
    split at loop
    rotate_left
    · cases loop
    rename_i hle
    tcall [hd]
    · exact ⟨readyK, by decide, by decide⟩
    intro v g' hpost
    simp only [Getbits.spec, memory_withMemory, Support.hdrOf_putHdr d0 (show d + hdrCells ≤ M.length
      by unfold hdrCells; omega), gbEq, withMemory_withMemory, putHdr_putHdr d0 fits] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have l15 : l "len" ≤ 15 := by revert hle; bv_goal
    have tfits : t + 305 ≤ M.length := by omega
    have cnt : T.counts.getD (l "len").toNat 0 = cell M (t + l "len") := by
      rw [← hT, count_read (k := (l "len").toNat) (by omega) tfits (by omega),
        Int.toNat_of_nonneg (by omega)]
    rw [sint32_small (by omega) (by omega), cnt] at loop
    have advK : HdrAdvance h0 hk := ⟨e1, s1, ds1, de1, dd1, sk0, sk1, sk2, sk3, sk4⟩
    tstep [hd, ht]
    refine WpD.ite_false_seq (by tguard) (WpD.skip_seq ?_)
    by_cases stop : BV.relation 32 .slt (BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul 2 (l "offs"))
      (getbitsM M hk 1).1) (BV.norm 16 (cell M (t + l "len"))) = true
    · rw [if_pos stop] at loop
      refine WpD.ite_true (by tguard [ht, stop]) ?_
      refine lassign' (by tev) ?_
      simp only [onOk_ok]
      cases loop
      refine ⟨_, rfl, hdrAdvance_trans advK advG, by omega, by simp [hd], by simp [ht], Or.inr ⟨by simp, by simp⟩⟩
    · rw [if_neg stop] at loop
      refine WpD.ite_false (by tguard [ht, stop]) ?_
      tsteps [ht]
      simp only [onOk_ok]
      have lenEq : BV.binaryTotal 32 .add (l "len") 1 = l "len" + 1 := by bv_goal
      refine ⟨_, rfl, hdrAdvance_trans advK advG, by omega, by simp [hd], by simp [ht], Or.inl ⟨by simp [go1],
        by simp [lenEq]; omega, by simp [lenEq]; omega, n, ?_⟩⟩
      simpa using loop
  · rintro ⟨g, l⟩ ⟨hk, rfl, adv, kdest, hd, ht, inv⟩ hg
    simp only at hd ht inv
    rcases inv with ⟨go1, -⟩ | ⟨go0, hR⟩
    · have := guard_false (p := l "go" = 1) (by tev) hg; omega
    simp only [Prod.mk.injEq] at hR
    obtain ⟨eb, eo, rfl⟩ := hR
    rw [Bool.and_eq_true] at check
    obtain ⟨c0, c288⟩ := check
    have i0 : 0 ≤ sint32 (BV.binaryTotal 32 .add bF oF) := by revert c0; bv_goal
    have i1 : sint32 (BV.binaryTotal 32 .add bF oF) < 288 := by revert c288; bv_goal
    generalize hix : sint32 (BV.binaryTotal 32 .add bF oF) = ix at *
    have sym := symbol_read (c := M) (t := t) (k := ix.toNat) (by omega) (by omega) (by omega)
    rw [Int.toNat_of_nonneg i0, hT] at sym
    tsteps [← eb, ← eo, c0, c288, ht, hix]
    refine ⟨_, ?_, rfl⟩
    rw [dec, sym]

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

theorem small_mod {w : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ w) : v % 2 ^ w = v :=
  Int.emod_eq_of_lt h0 h1

def cnt (L : List Int) (k l : Nat) : Nat :=
  ((List.range k).filter (fun j => decide (lenAt L j = (l : Int)))).length

end FillPhaseProof

end BuildTree_FillPure_
end TinfP.BuildTree
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (cnt)
section Model
variable {T0 : Huff} {L : List Int} {num : Int} {cs : List Int} {ms : Int}

end Model

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtModel
end DtModel

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtRef
end DtRef

section DtInv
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

theorem tinf_tinf_decode_symbol_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.DecodeSymbol.contract Tinf.Specs.library.table "tinf_decode_symbol" := by
  exact TinfP.Code.decodeSymbol_wp
