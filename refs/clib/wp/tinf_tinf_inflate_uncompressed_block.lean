set_option linter.unusedVariables false

namespace TinfP

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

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
theorem apply_range {w : Nat} {op : BvBinOp} {a b r : Int} (h : BvBinOp.apply w op a b = .ok r) :
    0 ≤ r ∧ r < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨Lib.val_nonneg _, Lib.val_lt _⟩
theorem binaryTotal_nonneg (w : Nat) (op : BvBinOp) (a b : Int) : 0 ≤ BV.binaryTotal w op a b := by
  unfold BV.binaryTotal; split
  · exact (apply_range ‹_›).1
  · exact Int.le_refl 0
theorem binaryTotal_lt (w : Nat) (op : BvBinOp) (a b : Int) : BV.binaryTotal w op a b < 2 ^ w := by
  unfold BV.binaryTotal; split
  · exact (apply_range ‹_›).2
  · exact Lib.two_pow_pos w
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

end Support_DataOkAdvance_
end TinfP.Support
namespace TinfP.Support
namespace Support_HdrOfPutHdr_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

end Support_HdrOfPutHdr_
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

theorem getElem?_writeBlock {contents cells : List Int} {base : Int} {i : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells)[i]? =
      if base.toNat ≤ i ∧ i < base.toNat + cells.length then cells[i - base.toNat]?
      else contents[i]? := by
  unfold writeBlock
  have htake : (contents.take base.toNat).length = base.toNat := by
    simp [List.length_take]; omega
  by_cases h1 : i < base.toNat
  · rw [if_neg (by omega), List.append_assoc, List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt h1]
  · by_cases h2 : i < base.toNat + cells.length
    · rw [if_pos (by omega), List.getElem?_append_left (by simp [htake]; omega),
        List.getElem?_append_right (by omega), htake]
    · rw [if_neg (by omega), List.getElem?_append_right (by simp [htake]; omega),
        List.getElem?_drop]
      simp only [List.length_append, htake]
      congr 1
      omega

theorem writeBlock_length' {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp [List.length_append, List.length_take, List.length_drop]
  omega

theorem writeBlock_comm {contents first second : List Int} {a b : Int} (aNonneg : 0 ≤ a)
    (bNonneg : 0 ≤ b) (fitsA : a.toNat + first.length ≤ contents.length)
    (fitsB : b.toNat + second.length ≤ contents.length)
    (apart : Disjoint a first.length b second.length) :
    writeBlock (writeBlock contents a first) b second =
      writeBlock (writeBlock contents b second) a first := by
  have fitsA' : a.toNat + first.length ≤ (writeBlock contents b second).length := by
    rw [writeBlock_length' fitsB]; exact fitsA
  have fitsB' : b.toNat + second.length ≤ (writeBlock contents a first).length := by
    rw [writeBlock_length' fitsA]; exact fitsB
  apply List.ext_getElem?
  intro i
  rw [getElem?_writeBlock fitsB', getElem?_writeBlock fitsA', getElem?_writeBlock fitsA,
    getElem?_writeBlock fitsB]
  unfold Disjoint at apart
  by_cases inA : a.toNat ≤ i ∧ i < a.toNat + first.length
  · have outB : ¬(b.toNat ≤ i ∧ i < b.toNat + second.length) := by omega
    rw [if_neg outB, if_pos inA, if_pos inA]
  · rw [if_neg inA, if_neg inA]

end Support_WriteBlockComm_
export Support_WriteBlockComm_ (writeBlock_comm)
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

end Facts_RefillM_
end TinfP.Facts
namespace TinfP.Facts
namespace Facts_GetbitsMAdvance_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_of_range {w : Nat} {v : Int} (lo : 0 ≤ v) (hi : v < 2 ^ w) :
    BV.norm w v = v := by
  exact TinfP.norm_of_range lo hi

end Facts_GetbitsMAdvance_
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

theorem fold_sint32 (v : Int) : BV.norm 32 (v + 2147483648) - 2147483648 = sint32 v := rfl

theorem sint32_small {x : Int} (lo : 0 ≤ x) (hi : x < 2147483648) : sint32 x = x := by
  unfold sint32; bv_omega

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

theorem writeBlock_nil' (M : List Int) (b : Int) (fits : b.toNat ≤ M.length) : writeBlock M b [] = M := by
  unfold writeBlock; simp

/-- A block extended by one cell at its end. -/
theorem writeBlock_snoc {M xs : List Int} {b v : Int} (b0 : 0 ≤ b)
    (h : b + xs.length < M.length) :
    setCell (writeBlock M b xs) (b + xs.length) v = writeBlock M b (xs ++ [v]) := by
  unfold setCell writeBlock
  have h1 : (M.take b.toNat ++ xs).length = b.toNat + xs.length := by simp; omega
  rw [show (b + (xs.length : Int)).toNat = b.toNat + xs.length by omega]
  rw [← h1, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.drop_eq_getElem_cons (by rw [h1]; omega)]
  simp [h1, Nat.add_assoc]

theorem writeBlock_snoc' {M xs : List Int} {b v n : Int} (b0 : 0 ≤ b) (hn : (xs.length : Int) = n)
    (h : b + xs.length < M.length) :
    setCell (writeBlock M b xs) (b + n) v = writeBlock M b (xs ++ [v]) := by
  rw [← hn]; exact writeBlock_snoc b0 h

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

theorem setCell_eq_writeBlock {M : List Int} {a v : Int} (a0 : 0 ≤ a) (h : a < M.length) :
    setCell M a v = writeBlock M a [v] := by
  have := writeBlock_snoc (M := M) (xs := []) (b := a) (v := v) a0 (by simpa using h)
  rw [writeBlock_nil' M a (by omega)] at this
  simpa using this

theorem setCell_putHdr_out {X : List Int} {d a v : Int} {H : Hdr} (d0 : 0 ≤ d) (a0 : 0 ≤ a)
    (fits : d + 8 ≤ X.length) (ha : a < X.length) (out : a < d ∨ d + 8 ≤ a) :
    setCell (putHdr X d H) a v = putHdr (setCell X a v) d H := by
  have hl : (putHdr X d H).length = X.length := putHdr_length d0 fits
  rw [setCell_eq_writeBlock a0 (by omega), setCell_eq_writeBlock a0 ha]
  have hc : H.cells.length = 8 := rfl
  have := Support.writeBlock_comm (contents := X) (first := H.cells) (second := [v]) (a := d) (b := a)
    d0 a0 (by rw [hc]; omega) (by simp only [List.length_singleton]; omega)
    (by unfold Disjoint; rw [hc]; simp only [List.length_singleton]; omega)
  unfold putHdr
  exact this

theorem slice_snoc {M : List Int} {S : Int} {k : Nat} (S0 : 0 ≤ S) (h : S + k < M.length) :
    slice M S ((k + 1 : Nat) : Int) = slice M S (k : Int) ++ [cell M (S + k)] := by
  unfold slice cell
  rw [show ((k + 1 : Nat) : Int).toNat = k + 1 by omega, show ((k : Nat) : Int).toNat = k by omega,
    show (S + (k : Int)).toNat = S.toNat + k by omega, List.take_add_one]
  rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show S.toNat + k < M.length by omega)]

theorem inflateUncompressedBlock_wp :
    ProcWp Γ InflateUncompressedBlock.contract F "tinf_inflate_uncompressed_block" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨d, _ | _⟩ <;> simp [tinf_inflate_uncompressed_block] at hlen
  simp only [InflateUncompressedBlock.contract, ReturnSpec.toContract, Contract.returning,
    InflateUncompressedBlock.spec] at hpre ⊢
  obtain ⟨static, memCap, ⟨dLow, -, dHigh, heap⟩, sane, ⟨sLow, sLen, sHigh, -⟩,
    ⟨tLow, tLen, tHigh, -⟩, disjoint⟩ := hpre
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have dsize : Data.size = 618 := rfl
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true] at disjoint
  obtain ⟨⟨apS, apT⟩, apST, -⟩ := disjoint
  generalize hmem : memory γ = M at *
  generalize hh0 : hdrOf M d = h0 at *
  have d0 : 0 ≤ d := by omega
  have fits : d + 8 ≤ M.length := by omega
  have hM : putHdr M d h0 = M := by
    rw [← hh0]; exact Support.putHdr_hdrOf d0 (by unfold hdrCells; omega)
  obtain ⟨b0, b1, sse, dsd, dde⟩ := sane
  show WpD F Γ tinf_inflate_uncompressed_blockBody _ ⟨γ, assignParams ["d"] [d]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (fun _ => (0 : Int)) ("d" : Var) d = l0
  have l0d : l0 "d" = d := by rw [← hl0]; rfl
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ (putHdr M d h0), l0⟩ by
    rw [hM, ← hmem, withMemory_self]]
  unfold tinf_inflate_uncompressed_blockBody
  by_cases g1 : h0.sourceEnd - h0.source < 4
  · refine WpD.ite_true_seq (by tguard [l0d]) ?_
    tsteps
    simp only [uncompressedM, hh0, if_pos g1]
    exact ⟨rfl, by rw [hM]⟩
  refine WpD.ite_false_seq (by tguard [l0d]) ?_
  refine WpD.skip_seq ?_
  tcall [l0d]
  · simp only [ReadLe16.spec, memory_withMemory, hM, IntermediateSpecs.Valid]; omega
  intro L g2 hg2
  simp only [ReadLe16.spec, memory_withMemory] at hg2
  obtain ⟨hL, rfl⟩ := hg2
  rw [hM] at hL
  tcall [l0d]
  · simp only [ReadLe16.spec, memory_withMemory, hM, IntermediateSpecs.Valid]; omega
  intro INV g3 hg3
  simp only [ReadLe16.spec, memory_withMemory] at hg3
  obtain ⟨hINV, rfl⟩ := hg3
  rw [hM] at hINV
  generalize hl1 : upd (upd l0 "length" L) "invlength" INV = l1
  have l1d : l1 "d" = d := by rw [← hl1]; simp [l0d]
  have l1L : l1 "length" = L := by rw [← hl1]; simp
  have l1I : l1 "invlength" = INV := by rw [← hl1]; simp
  cases hq : BV.relation 32 .eq L (BV.binaryTotal 32 .and (BV.unary 32 .not INV) 65535)
  · refine WpD.ite_true_seq (by tev [l1d, l1L, l1I, hq]) ?_
    tsteps
    simp only [uncompressedM, hh0, if_neg g1, ← hL, ← hINV, hq, Bool.not_false, if_true]
    exact ⟨rfl, by rw [hM]⟩
  refine WpD.ite_false_seq (by tev [l1d, l1L, l1I, hq]) ?_
  refine WpD.skip_seq ?_
  have Lr : 0 ≤ L ∧ L < 65536 := by
    have e := hq
    have a1 := and_le_right 32 (BV.unary 32 .not INV) 65535
    have a2 := binaryTotal_nonneg 32 .and (BV.unary 32 .not INV) 65535
    have l1 : 0 ≤ L := by rw [hL]; exact binaryTotal_nonneg _ _ _ _
    have l2 : L < 2 ^ 32 := by rw [hL]; exact binaryTotal_lt _ _ _ _
    rw [bv_eq] at e
    simp only [decide_eq_true_eq] at e
    omega
  tstep [l1d]
  have post3 : ∀ (r : Int) (C : List Int), (r, C) = uncompressedM M d →
      r = (uncompressedM M d).1 ∧ withMemory γ C = withMemory γ (uncompressedM M d).2 := by
    intro r C h; rw [← h]; exact ⟨rfl, rfl⟩
  by_cases g2 : h0.sourceEnd - (h0.source + 4) < L
  · refine WpD.ite_true_seq (by tguard [l1d, l1L]) ?_
    tsteps
    refine post3 _ _ ?_
    simp only [uncompressedM, hh0, if_neg g1, ← hL, ← hINV, hq, Bool.not_true, Bool.false_eq_true,
      if_false, if_pos g2]
    rfl
  refine WpD.ite_false_seq (by tguard [l1d, l1L]) ?_
  refine WpD.skip_seq ?_
  by_cases g3 : h0.destEnd - h0.dest < L
  · refine WpD.ite_true_seq (by tguard [l1d, l1L]) ?_
    tsteps
    refine post3 _ _ ?_
    simp only [uncompressedM, hh0, if_neg g1, ← hL, ← hINV, hq, Bool.not_true, Bool.false_eq_true,
      if_false, if_neg g2, if_pos g3]
    rfl
  refine WpD.ite_false_seq (by tguard [l1d, l1L]) ?_
  refine WpD.skip_seq ?_
  generalize hS : h0.source + 4 = S at *
  generalize hT : h0.dest = T at *
  have T0 : StaticMemory.firstFree ≤ T := by omega
  refine WpD.while_seq (fun τ => ∃ k : Nat, k ≤ L.toNat ∧
      τ.glob = withMemory γ (putHdr (writeBlock M T ((slice M S k).map (BV.norm 8))) d
        { h0 with source := S + k, dest := T + k }) ∧
      τ.loc "d" = d ∧ τ.loc "length" = L - k) ⟨0, by omega, ?_, l1d, by simp [l1L]⟩ ?_ ?_ ?_
  · show withMemory γ _ = _
    rw [show slice M S ((0 : Nat) : Int) = [] by simp [slice], List.map_nil,
      writeBlock_nil' M T (by omega)]
    rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, Int.add_zero, ← hT]
  · rintro ⟨g, l⟩ ⟨k, hk, hg, hd, hl⟩
    simp only at hg hd hl
    subst hg
    refine ⟨!(BV.relation 32 .eq (L - (k : Int)) 0), ?_⟩
    tev [hd, hl, Bool.not_not]
  · rintro ⟨g, l⟩ ⟨k, hk, hg, hd, hl⟩ hb
    simp only at hg hd hl
    subst hg
    have hkn : k < L.toNat := by
      refine guard_true (p := k < L.toNat) ?_ hb
      tguard [hd, hl]
    generalize hcs : (slice M S k).map (BV.norm 8) = cs
    have hcsl : cs.length = k := by rw [← hcs]; simp [slice]; omega
    have hread : cell (writeBlock M T cs) (S + k) = cell M (S + k) :=
      Support.cell_writeBlock_outside (by omega) (by omega) (by omega) (by omega)
    apply lassign_seq'
    · tev [hd, hl]
    apply store_mem_seq
    · tev [hd]
    · tev [hd, hread]
    · omega
    · simp (disch := tdisch) only [putHdr_length]; tdisch
    rw [setCell_putHdr_out d0 (by omega) (by simp (disch := tdisch) only [writeBlock_length']; omega)
      (by simp (disch := tdisch) only [writeBlock_length']; omega) (by omega)]
    rw [writeBlock_snoc' (by omega) (by rw [hcsl]) (by omega)]
    tstep [hd]
    tstep [hd]
    refine ⟨k + 1, by omega, ?_, by simp [hd], by simp [hl]; bv_goal⟩
    show withMemory γ _ = _
    rw [← hcs, slice_snoc (by omega) (by omega), List.map_append, List.map_singleton]
    simp only [Int.natCast_add, Int.cast_ofNat_Int, Int.add_assoc]
  · rintro ⟨g, l⟩ ⟨k, hk, hg, hd, hl⟩ hb
    simp only at hg hd hl
    subst hg
    have hkn : ¬ k < L.toNat := by
      refine guard_false (p := k < L.toNat) ?_ hb
      tguard [hd, hl]
    have hkL : (k : Int) = L := by omega
    generalize hcs : (slice M S k).map (BV.norm 8) = cs
    have hcsl : cs.length = k := by rw [← hcs]; simp [slice]; omega
    tsteps [hd]
    refine post3 _ _ ?_
    simp only [uncompressedM, hh0, if_neg g1, ← hL, ← hINV, hq, Bool.not_true, Bool.false_eq_true,
      if_false, hS, hT, if_neg g2, if_neg g3]
    rw [← hkL, hcs]; rfl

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

end Meaning_GetbitsMReader_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_DecodeSymMReader_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

theorem norm_eq' (width : Nat) (value : Int) : BV.norm width value = value % 2 ^ width := by
  bv_omega

end Meaning_DecodeSymMReader_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_SymbolForCanonical_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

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

def C (L : List Nat) (k : Nat) : List Int :=
  (List.range 16).map (fun l => if l = 0 then 0 else (countOf (L.take k) l : Int))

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

end FillPhaseProof

end BuildTree_FillPure_
end TinfP.BuildTree
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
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
variable {C : List Int} {h0 h1 h2 h3 h4 : Hdr} {LT DT cl : Huff} {hlit hdist hclen res : Int}
  {Ls : List Int}

end DtModel

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section DtRef
variable {C : List Int} {d : Int} {h h' : Hdr} {LT DT LT' DT' : Huff}

end DtRef

section DtInv
variable {C X : List Int} {d H : Int} {h h' : Hdr} {LT LT' : Huff}
variable (d0 : 0 ≤ d) (dH : d + 618 ≤ H) (HC : H ≤ C.length)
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

theorem tinf_tinf_inflate_uncompressed_block_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.InflateUncompressedBlock.contract Tinf.Specs.library.table "tinf_inflate_uncompressed_block" := by
  exact TinfP.Code.inflateUncompressedBlock_wp
