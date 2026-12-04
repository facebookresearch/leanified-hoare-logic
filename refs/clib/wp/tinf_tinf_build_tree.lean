set_option linter.unusedVariables false

namespace TinfP

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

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

end Support_PutHdrHdrOf_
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

theorem treeOf_putTree {contents : List Int} {t : Int} {tree : Huff} (nonneg : 0 ≤ t)
    (fits : t + Tree.size ≤ contents.length) (sized : tree.WellSized) :
    treeOf (putTree contents t tree) t = tree := by
  obtain ⟨counts, symbols, maxSym⟩ := tree
  obtain ⟨hc, hs⟩ := sized
  simp only at hc hs
  have hlen : (Huff.cells ⟨counts, symbols, maxSym⟩).length = 305 := by
    simp [Huff.cells, hc, hs]
  have hsize : Tree.size.toNat = 305 := by simp [Tree.size]
  have hfits : t.toNat ≤ contents.length := by simp [Tree.size] at fits; omega
  have hslice : slice (putTree contents t ⟨counts, symbols, maxSym⟩) t Tree.size
      = Huff.cells ⟨counts, symbols, maxSym⟩ := by
    unfold slice putTree writeBlock
    rw [hsize, List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
      List.take_append_of_le_length (by omega), ← hlen, List.take_length]
  unfold treeOf
  rw [hslice]
  simp [Huff.ofCells, Huff.cells, hc, hs, List.getD_eq_getElem?_getD]

end Support_TreeOfPutTree_
export Support_TreeOfPutTree_ (treeOf_putTree)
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

theorem count_read {c : List Int} {t : Int} {k : Nat} (ht : 0 ≤ t)
    (fits : t + 305 ≤ c.length) (hk : k < 16) :
    (treeOf c t).counts.getD k 0 = cell c (t + k) := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), if_pos (by omega)]
  congr 2
  omega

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

/-- A cell of a block rewritten. -/
theorem writeBlock_setCell {M xs : List Int} {b v : Int} {k : Nat} (b0 : 0 ≤ b)
    (hk : k < xs.length) (h : b.toNat + xs.length ≤ M.length) :
    setCell (writeBlock M b xs) (b + k) v = writeBlock M b (xs.set k v) :=
  (Support.writeBlock_set b0 hk h).symm

/-- A block holding what memory already holds. -/
theorem writeBlock_self {M : List Int} {b : Int} {n : Nat} (b0 : 0 ≤ b) (h : b.toNat + n ≤ M.length) :
    writeBlock M b ((M.drop b.toNat).take n) = M := by
  unfold writeBlock
  simp only [List.length_take, List.length_drop]
  rw [show min n (M.length - b.toNat) = n by omega, ← List.drop_drop, List.append_assoc,
    List.take_append_drop, List.take_append_drop]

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

theorem firstFree_eq : StaticMemory.firstFree = 140 := by decide

theorem evalOr {σ : State} {b1 b2 : BExpr} {x y : Bool} (h1 : evalBExpr b1 σ = .ok x)
    (h2 : evalBExpr b2 σ = .ok y) : evalBExpr (.or b1 b2) σ = .ok (x || y) := by
  rw [Lib.evalBExpr_or, h1]; cases x <;> simp [h2, Lib.bind_ok]

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section Hdr2
variable {M : List Int} {d : Int} {h : Hdr}
end Hdr2

theorem setVar_setVar_self (γ : Globals) (x : GVar) (a : Int) :
    Globals.setVar (Globals.setVar γ x a) x (γ.vars x) = γ := by
  cases γ; simp only [Globals.setVar, GlobalState.mk.injEq, and_true]
  funext y; simp only [Lib.upd_apply]; split <;> simp_all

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

theorem tree_cell304'' {C : List Int} {t : Int} (t0 : 0 ≤ t) (fits : t + 305 ≤ C.length) :
    cell C (t + 304) = (treeOf C t).maxSym := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
  congr 2
  omega

theorem setCell_eq_writeBlock'' {M : List Int} {a v : Int} (a0 : 0 ≤ a) (h : a < M.length) :
    setCell M a v = writeBlock M a [v] := by
  have := writeBlock_snoc (M := M) (xs := []) (b := a) (v := v) a0 (by simpa using h)
  rw [writeBlock_nil' M a (by omega)] at this
  simpa using this

section TreeMem
variable {M : List Int} {t : Int} {T : Huff}

theorem huff_cells_length (sized : T.WellSized) : T.cells.length = 305 := by
  simp [Huff.cells, sized.1, sized.2]

theorem putTree_length' (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length) (sized : T.WellSized) :
    (putTree M t T).length = M.length :=
  Support.writeBlock_length t0 (by rw [huff_cells_length sized]; omega)

theorem cell_putTree_count {k : Nat} (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length)
    (sized : T.WellSized) (hk : k < 16) : cell (putTree M t T) (t + k) = T.counts.getD k 0 := by
  rw [← count_read t0 (by rw [putTree_length' t0 fits sized]; exact fits) hk,
    Support.treeOf_putTree t0 fits sized]

theorem cell_putTree_max (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length) (sized : T.WellSized) :
    cell (putTree M t T) (t + 304) = T.maxSym := by
  rw [tree_cell304'' t0 (by rw [putTree_length' t0 fits sized]; exact fits),
    Support.treeOf_putTree t0 fits sized]

theorem cell_putTree_out {a : Int} (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length) (sized : T.WellSized)
    (a0 : 0 ≤ a) (out : a < t ∨ t + 305 ≤ a) : cell (putTree M t T) a = cell M a :=
  Support.cell_writeBlock_outside t0 (by rw [huff_cells_length sized]; omega) a0
    (by rw [huff_cells_length sized]; omega)

theorem setCell_putTree_count {k : Nat} (v : Int) (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length)
    (sized : T.WellSized) (hk : k < 16) :
    setCell (putTree M t T) (t + k) v = putTree M t { T with counts := T.counts.set k v } := by
  unfold putTree
  rw [writeBlock_setCell t0 (by rw [huff_cells_length sized]; omega)
    (by rw [huff_cells_length sized]; omega)]
  congr 1
  simp only [Huff.cells]
  rw [List.append_assoc, List.set_append_left _ _ (by rw [sized.1]; omega), ← List.append_assoc]

theorem setCell_putTree_symbol {k : Nat} (v : Int) (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length)
    (sized : T.WellSized) (hk : k < 288) :
    setCell (putTree M t T) (t + 16 + k) v = putTree M t { T with symbols := T.symbols.set k v } := by
  unfold putTree
  rw [show t + 16 + (k : Int) = t + ((16 + k : Nat) : Int) by omega,
    writeBlock_setCell t0 (by rw [huff_cells_length sized]; omega)
    (by rw [huff_cells_length sized]; omega)]
  congr 1
  simp only [Huff.cells]
  rw [List.set_append_left _ _ (by simp [sized.1, sized.2]; omega),
    List.set_append_right _ _ (by rw [sized.1]; omega), sized.1]
  congr 3; omega

theorem setCell_putTree_max (v : Int) (t0 : 0 ≤ t) (fits : t + 305 ≤ M.length)
    (sized : T.WellSized) :
    setCell (putTree M t T) (t + 304) v = putTree M t { T with maxSym := v } := by
  unfold putTree
  rw [show t + (304 : Int) = t + ((304 : Nat) : Int) by omega,
    writeBlock_setCell t0 (by rw [huff_cells_length sized]; omega)
    (by rw [huff_cells_length sized]; omega)]
  congr 1
  simp only [Huff.cells]
  rw [List.set_append_right _ _ (by simp [sized.1, sized.2])]
  simp [sized.1, sized.2]

end TreeMem

theorem setCell_writeBlock_out {Y L : List Int} {H p v : Int} (H0 : 0 ≤ H)
    (fits : H.toNat + L.length ≤ Y.length) (p0 : 0 ≤ p) (hp : p < H) (hpl : p < Y.length) :
    setCell (writeBlock Y H L) p v = writeBlock (setCell Y p v) H L := by
  rw [setCell_eq_writeBlock'' p0 (by rw [Support.writeBlock_length H0 fits]; omega),
    setCell_eq_writeBlock'' p0 hpl]
  exact (Support.writeBlock_comm p0 H0 (by simp; omega) fits
    (by unfold Disjoint; simp; omega)).symm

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

theorem cnt_mono (L : List Int) (l : Nat) {k : Nat} : ∀ m, k ≤ m → cnt L k l ≤ cnt L m l
  | 0, h => by have : k = 0 := by omega
               subst this; exact Nat.le_refl _
  | m + 1, h => by
      rcases Nat.lt_or_eq_of_le h with h | h
      · have := cnt_mono L l (k := k) m (by omega)
        rw [cnt_succ]; omega
      · subst h; exact Nat.le_refl _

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

theorem offs_bound {L : List Int} {n : Nat} {counts offs : List Int}
    {maxSym available numCodes : Int} (hn : n ≤ 288) (small : ∀ i, i < n → lenAt L i ≤ 15)
    (hc : countsM L n = some (counts, maxSym))
    (ho : offsetsM counts = some (available, numCodes, offs)) :
    offs.length = 16 ∧ ∀ l, 1 ≤ l → l ≤ 15 →
      0 ≤ offs.getD l 0 ∧ offs.getD l 0 + cnt L n l ≤ 288 := by
  obtain ⟨-, -, hnn, hsum, hcnt⟩ := countsM_inv L n hn small n (Nat.le_refl _) counts maxSym hc
  rw [offsetsM_eq] at ho
  obtain ⟨-, hlen, hoffs⟩ := offsets_inv counts hnn (by omega) 16 (Nat.le_refl _) _ _ _ ho
  refine ⟨hlen, fun l h1 h2 => ?_⟩
  rw [hoffs l (by omega), ← hcnt l h1 h2]
  have s1 := sumTo_mono hnn (m := l + 1) 16 (by omega)
  have s0 := sumTo_mono hnn (m := 0) l (by omega)
  rw [sumTo_succ] at s1; rw [sumTo_zero] at s0
  omega

end FillPhaseProof

end BuildTree_FillPure_
end TinfP.BuildTree
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (cnt cnt_succ cnt_mono offs_bound offStep offsetsM_eq)
section Model
variable {T0 : Huff} {L : List Int} {num : Int} {cs : List Int} {ms : Int}

attribute [local irreducible] countsM offsetsM fillM in
theorem bt_err1 (hle : BV.relation 32 .ule num 288 = true)
    (hc : countsM L num.toNat = some (cs, ms)) (ho : offsetsM cs = none) :
    buildTreeM T0 L num = some (TINF_DATA_ERROR, { T0 with counts := cs, maxSym := ms }) := by
  unfold buildTreeM
  rw [if_pos hle]
  split
  · rename_i e; rw [hc] at e; try cases e
  rename_i cs' ms' e; rw [hc] at e; try cases e
  split
  · rfl
  · rename_i e; rw [ho] at e; try cases e

attribute [local irreducible] countsM offsetsM fillM in
theorem bt_err2 {a nc : Int} {o : List Int} (hle : BV.relation 32 .ule num 288 = true)
    (hc : countsM L num.toNat = some (cs, ms)) (ho : offsetsM cs = some (a, nc, o))
    (hf : buildCheckFails a nc cs = true) :
    buildTreeM T0 L num = some (TINF_DATA_ERROR, { T0 with counts := cs, maxSym := ms }) := by
  unfold buildTreeM
  rw [if_pos hle]
  split
  · rename_i e; rw [hc] at e; try cases e
  rename_i cs' ms' e; rw [hc] at e; try cases e
  split
  · rename_i e; rw [ho] at e; try cases e
  rename_i a' nc' o' e; rw [ho] at e; try cases e
  rw [if_pos hf]

attribute [local irreducible] countsM offsetsM fillM in
theorem bt_ok {a nc : Int} {o : List Int} (hle : BV.relation 32 .ule num 288 = true)
    (hc : countsM L num.toNat = some (cs, ms)) (ho : offsetsM cs = some (a, nc, o))
    (hf : buildCheckFails a nc cs = false) :
    buildTreeM T0 L num =
      if BV.relation 32 .eq nc 1 = true then
        some (TINF_OK, singleCodeM { counts := cs, symbols := (fillM L num.toNat o T0.symbols).2, maxSym := ms })
      else some (TINF_OK, { counts := cs, symbols := (fillM L num.toNat o T0.symbols).2, maxSym := ms }) := by
  unfold buildTreeM
  rw [if_pos hle]
  split
  · rename_i e; rw [hc] at e; try cases e
  rename_i cs' ms' e; rw [hc] at e; try cases e
  split
  · rename_i e; rw [ho] at e; try cases e
  rename_i a' nc' o' e; rw [ho] at e; try cases e
  rw [if_neg (by simp [hf])]
  try rfl

end Model

theorem foldl_range_succ {β : Type} (f : β → Nat → β) (b : β) (k : Nat) :
    (List.range (k + 1)).foldl f b = f ((List.range k).foldl f b) k := by
  rw [List.range_succ, List.foldl_append]; rfl

theorem offStep_none (c : List Int) : ∀ l : List Nat, l.foldl (offStep c) none = none
  | [] => rfl
  | _ :: t => offStep_none c t

theorem offsets_none {c : List Int} {k : Nat} (hk : k < 16)
    (h : (List.range (k + 1)).foldl (offStep c) (some (1, 0, List.replicate 16 0)) = none) :
    offsetsM c = none := by
  have e : List.range 16 = List.range ((k + 1) + (15 - k)) := by congr 1; omega
  rw [offsetsM_eq, e, List.range_add, List.foldl_append, h, offStep_none]

theorem zero_prefix {c : List Int} {k : Nat} (hk : k < c.length) :
    (List.replicate k 0 ++ c.drop k).set k 0 = List.replicate (k + 1) 0 ++ c.drop (k + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_append, List.length_replicate, List.getElem_replicate,
      List.getElem_drop]
    split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)

theorem take_prefix {o L0 : List Int} {k : Nat} {v : Int} (ho : o.length = 16) (hl : L0.length = 16)
    (hk : k < 16) :
    (o.take k ++ L0.drop k).set k v = (o.set k v).take (k + 1) ++ L0.drop (k + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_append, List.length_take, List.length_set,
      List.getElem_take, List.getElem_drop]
    split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega | (congr 1; omega)

/-- The distribution sort after `k` lengths: the offsets advanced by the lengths seen. -/
theorem fill_prefix (L o sy : List Int) (n : Nat) (small : ∀ i, i < n → lenAt L i ≤ 15)
    (ho : o.length = 16) (hbound : ∀ l, 1 ≤ l → l ≤ 15 → 0 ≤ o.getD l 0 ∧ o.getD l 0 + cnt L n l ≤ 288) :
    ∀ k, k ≤ n →
      ((List.range k).foldl (fillStepM L) (o, sy)).1.length = 16 ∧
      ∀ l, 1 ≤ l → l ≤ 15 →
        ((List.range k).foldl (fillStepM L) (o, sy)).1.getD l 0 = o.getD l 0 + cnt L k l := by
  intro k
  induction k with
  | zero => intro _; simp [ho, cnt]
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hval⟩ := ih (by omega)
    rw [foldl_range_succ]
    generalize hacc : (List.range k).foldl (fillStepM L) (o, sy) = acc at hlen hval
    obtain ⟨off, syms⟩ := acc
    simp only at hlen hval
    have lk := small k (by omega)
    have lr : 0 ≤ lenAt L k ∧ lenAt L k < 256 := by
      unfold lenAt; rw [bv_norm]; omega
    unfold fillStepM
    by_cases e0 : lenAt L k = 0
    · have : BV.relation 32 .eq (lenAt L k) 0 = true := by rw [e0]; rfl
      simp only [this, ite_true]
      refine ⟨hlen, fun l h1 h2 => ?_⟩
      rw [hval l h1 h2, cnt_succ, if_neg (by omega)]; rfl
    · have : BV.relation 32 .eq (lenAt L k) 0 = false := by bv_goal
      simp only [this, Bool.false_eq_true, ite_false]
      refine ⟨by simp [hlen], fun l h1 h2 => ?_⟩
      have lt1 : 1 ≤ (lenAt L k).toNat := by omega
      have v := hval _ lt1 (by omega)
      have hb := hbound (lenAt L k).toNat lt1 (by omega)
      have hm := cnt_mono L (lenAt L k).toNat (k := k + 1) n hk
      have hs := cnt_succ L k (lenAt L k).toNat
      rw [if_pos (by omega)] at hs
      by_cases el : l = (lenAt L k).toNat
      · subst el
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
          cnt_succ, if_pos (by omega), bv_add, bv_norm, v]
        have : 0 ≤ o.getD (lenAt L k).toNat 0 + ↑(cnt L k (lenAt L k).toNat) := by omega
        rw [Int.emod_eq_of_lt this (by omega)]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        push_cast; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
          hval l h1 h2, cnt_succ, if_neg (by omega)]
        rfl

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof (offsetsM_eq offs_bound cnt_mono cnt_succ)
theorem slice_read {M : List Int} {b n : Int} {i : Nat} (b0 : 0 ≤ b) (hi : (i : Int) < n) :
    (slice M b n).getD i 0 = cell M (b + i) := by
  unfold slice cell
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega),
    List.getElem?_drop]
  congr 2; omega

theorem evalAnd {σ : State} {b1 b2 : BExpr} {x y : Bool} (h1 : evalBExpr b1 σ = .ok x)
    (h2 : evalBExpr b2 σ = .ok y) : evalBExpr (.and b1 b2) σ = .ok (x && y) := by
  rw [Lib.evalBExpr_and, h1]; cases x <;> simp [h2, Lib.bind_ok]

theorem evalNot {σ : State} {b : BExpr} {x : Bool} (h : evalBExpr b σ = .ok x) :
    evalBExpr (.not b) σ = .ok (!x) := by
  rw [Lib.evalBExpr_not, h]; rfl

theorem agree_writeBlock {Y L : List Int} {H : Int} (H0 : 0 ≤ H) (fits : H.toNat + L.length ≤ Y.length) :
    AgreeBelow (writeBlock Y H L) Y H := by
  refine ⟨Support.writeBlock_length H0 fits, fun a ha => ?_⟩
  have := Support.cell_writeBlock_outside (contents := Y) (cells := L) (address := (a : Int)) H0 fits
    (by omega) (Or.inl ha)
  simpa [cell] using this

theorem evalCheck {σ : State} {b1 b2 b3 b4 : BExpr} {a nc : Int} {cs : List Int}
    (h1 : evalBExpr b1 σ = .ok (BV.relation 32 .ult 1 nc))
    (h2 : evalBExpr b2 σ = .ok (BV.relation 32 .ult 0 a))
    (h3 : evalBExpr b3 σ = .ok (BV.relation 32 .eq nc 1))
    (h4 : evalBExpr b4 σ = .ok (BV.relation 32 .eq (BV.norm 16 (cs.getD 1 0)) 1)) :
    evalBExpr (.or (.and b1 b2) (.and b3 (.not b4))) σ = .ok (buildCheckFails a nc cs) := by
  rw [evalOr (evalAnd h1 h2) (evalAnd h3 (evalNot h4))]; rfl

attribute [local irreducible] countsM offsetsM fillM in
theorem buildTree_wp : ProcWp Γ BuildTree.contract F "tinf_build_tree" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨t, _ | ⟨lengths, _ | ⟨num, _ | _⟩⟩⟩ <;> simp [tinf_build_tree] at hlen
  simp only [BuildTree.contract, ReturnSpec.toContract, Contract.returning, BuildTree.spec] at hpre ⊢
  obtain ⟨capEq, ⟨tff, -, tH, Hlen⟩, num0, num288, ⟨lff, -, lH, -⟩, apart, small, ⟨-, H0', room⟩⟩ := hpre
  have ffe := firstFree_eq
  have ts : Tree.size = 305 := rfl
  have oc : offsCells = 16 := rfl
  rw [ts] at tH apart
  rw [oc] at room
  unfold Disjoint at apart
  generalize hM : memory γ = M at *
  generalize hH : γ.vars "heap_top" = H at *
  have t0 : 0 ≤ t := by omega
  have tfit : t + 305 ≤ M.length := by omega
  obtain ⟨hM0, sized0⟩ := Support.putTree_treeOf (contents := M) (t := t) t0 (by rw [ts]; omega)
  generalize hT0 : treeOf M t = T0 at *
  generalize hLg : slice M lengths num = Lg at *
  have lread : ∀ (X : List Int) (T : Huff) (i : Nat), (i : Int) < num → T.WellSized →
      X = putTree M t T → cell X (lengths + i) = Lg.getD i 0 := by
    intro X T i hi sz hX
    rw [hX, cell_putTree_out t0 tfit sz (by omega) (by omega), ← hLg, slice_read (by omega) hi]
  show WpD F Γ tinf_build_treeBody _ ⟨γ, assignParams ["t", "lengths", "num"] [t, lengths, num]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (upd (fun _ => (0 : Int)) ("num" : Var) num) ("lengths" : Var) lengths)
    ("t" : Var) t = l0
  have l0t : l0 "t" = t := by rw [← hl0]; rfl
  have l0l : l0 "lengths" = lengths := by rw [← hl0]; rfl
  have l0n : l0 "num" = num := by rw [← hl0]; rfl
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ (putTree M t T0), l0⟩ by rw [hM0, ← hM, withMemory_self]]
  unfold tinf_build_treeBody
  tstep [withMemory_vars, hH]
  tcall
  · trivial
  intro ov g1 hg1
  simp only [ArenaAlloc.spec, withMemory_vars, hH, capEq] at hg1
  rw [if_neg (by omega)] at hg1
  obtain ⟨hov, rfl⟩ := hg1
  subst ov
  rw [withMemory_setVar]
  generalize hγ1 : Globals.setVar γ "heap_top" (H + 16) = γ1
  have back : ∀ X : List Int, Globals.setVar (withMemory γ1 X) "heap_top" H = withMemory γ X := by
    intro X; rw [withMemory_setVar, ← hγ1, ← hH, setVar_setVar_self]
  generalize hl1 : upd (upd l0 "mark" H) "offs" H = l1
  have l1t : l1 "t" = t := by rw [← hl1]; simp [l0t]
  have l1l : l1 "lengths" = lengths := by rw [← hl1]; simp [l0l]
  have l1n : l1 "num" = num := by rw [← hl1]; simp [l0n]
  have l1m : l1 "mark" = H := by rw [← hl1]; simp
  have l1o : l1 "offs" = H := by rw [← hl1]; simp
  clear l0t l0l l0n hl0 hl1
  refine WpD.ite_false_seq (by tguard [l1o]) ?_
  refine WpD.skip_seq ?_
  have hle : BV.relation 32 .ule num 288 = true := by bv_goal
  refine WpD.ite_false_seq (by tev [l1n, hle]) ?_
  refine WpD.skip_seq ?_
  tstep
  -- phase 1: counts cleared
  have c0 : T0.counts.length = 16 := sized0.1
  have s0 : T0.symbols.length = 288 := sized0.2
  refine WpD.while_seq (fun τ => ∃ (k : Nat) (l : Var → Int),
      τ = ⟨withMemory γ1 (putTree M t ⟨List.replicate k 0 ++ T0.counts.drop k, T0.symbols, T0.maxSym⟩), l⟩ ∧
      k ≤ 16 ∧ l "i" = k ∧ l "t" = t ∧ l "lengths" = lengths ∧ l "num" = num ∧ l "mark" = H ∧
      l "offs" = H)
    ⟨0, _, rfl, by omega, by simp, by simp [l1t], by simp [l1l], by simp [l1n], by simp [l1m],
      by simp [l1o]⟩ ?_ ?_ ?_
  · rintro τ ⟨k, l, rfl, hk, hi, -⟩
    exact ⟨BV.relation 32 .ult k 16, by tev [hi]⟩
  · rintro τ ⟨k, l, rfl, hk, hi, ht, hlg, hn, hm, ho⟩ hb
    have more : k < 16 := by
      refine guard_true (p := k < 16) ?_ hb
      tguard [hi]
    have sz : (⟨List.replicate k 0 ++ T0.counts.drop k, T0.symbols, T0.maxSym⟩ : Huff).WellSized :=
      ⟨by simp [c0]; omega, s0⟩
    have pl := putTree_length' (T := ⟨List.replicate k 0 ++ T0.counts.drop k, T0.symbols, T0.maxSym⟩)
      t0 tfit sz
    apply store_mem_seq
    · tev [ht, hi]
    · tev
    · omega
    · rw [pl]; omega
    rw [setCell_putTree_count _ t0 tfit sz more]
    apply lassign'
    · tev [hi]
    · simp only [zero_prefix (show k < T0.counts.length by omega)]
      refine ⟨k + 1, _, rfl, by omega, ?_, by simp [ht], by simp [hlg], by simp [hn], by simp [hm],
        by simp [ho]⟩
      simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
  · rintro τ ⟨k, l, rfl, hk, hi, ht, hlg, hn, hm, ho⟩ hb
    have fin : ¬ k < 16 := by
      refine guard_false (p := k < 16) ?_ hb
      tguard [hi]
    have k16 : k = 16 := by omega
    subst k16
    rw [show T0.counts.drop 16 = [] by simp [c0], List.append_nil]
    have sz : (⟨List.replicate 16 0, T0.symbols, T0.maxSym⟩ : Huff).WellSized := ⟨by simp, s0⟩
    have pl := putTree_length' (T := ⟨List.replicate 16 0, T0.symbols, T0.maxSym⟩) t0 tfit sz
    apply store_mem_seq
    · tev [ht]
    · tev
    · omega
    · rw [pl]; omega
    rw [setCell_putTree_max _ t0 tfit sz]
    have hn1 : (4294967295 : Int) = BV.norm 32 (-1) := by rw [bv_norm]; rfl
    tstep
    rw [hn1]
    clear pl sz
    -- phase 2: the lengths counted
    refine WpD.while_seq (fun τ => ∃ (k : Nat) (l : Var → Int) (cs : List Int) (ms : Int),
        τ = ⟨withMemory γ1 (putTree M t ⟨cs, T0.symbols, ms⟩), l⟩ ∧ (k : Int) ≤ num ∧
        (List.range k).foldl (countStepM Lg) (some (List.replicate 16 0, BV.norm 32 (-1))) =
          some (cs, ms) ∧ cs.length = 16 ∧
        l "i" = k ∧ l "t" = t ∧ l "lengths" = lengths ∧ l "num" = num ∧ l "mark" = H ∧ l "offs" = H)
      ⟨0, _, _, _, rfl, by omega, rfl, by simp, by simp, by simp [ht], by simp [hlg], by simp [hn],
        by simp [hm], by simp [ho]⟩ ?_ ?_ ?_
    · rintro τ ⟨k, l, cs, ms, rfl, hk, -, -, hi, -, -, hn', -⟩
      exact ⟨BV.relation 32 .ult k num, by tev [hi, hn']⟩
    · rintro τ ⟨k, l, cs, ms, rfl, hk, hfold, hcl, hi, ht', hlg', hn', hm', ho'⟩ hb
      have more : (k : Int) < num := by
        refine guard_true (p := (k : Int) < num) ?_ hb
        tguard [hi, hn']
      have sz : (⟨cs, T0.symbols, ms⟩ : Huff).WellSized := ⟨hcl, s0⟩
      have hrd : cell (putTree M t ⟨cs, T0.symbols, ms⟩) (lengths + k) = Lg.getD k 0 :=
        lread _ _ k more sz rfl
      have pl := putTree_length' (T := ⟨cs, T0.symbols, ms⟩) t0 tfit sz
      have lrng : 0 ≤ lenAt Lg k ∧ lenAt Lg k < 256 := by unfold lenAt; rw [bv_norm]; omega
      have l15 := small k (by omega)
      have hs15 : BV.relation 32 .sle (lenAt Lg k) 15 = true := by bv_goal
      have hlen8 : BV.norm 8 (Lg.getD k 0) = lenAt Lg k := rfl
      refine WpD.ite_false_seq (by tev [hi, hlg', hrd, hlen8, hs15]) ?_
      refine WpD.skip_seq ?_
      have stepf : (List.range (k + 1)).foldl (countStepM Lg) (some (List.replicate 16 0, BV.norm 32 (-1))) =
          countStepM Lg (some (cs, ms)) k := by rw [foldl_range_succ, hfold]
      cases hz : BV.relation 32 .eq (lenAt Lg k) 0
      · refine WpD.ite_true_seq (by tev [hi, hlg', hrd, hlen8, hz]) ?_
        have lpos : 1 ≤ lenAt Lg k := by
          refine Classical.byContradiction fun hh => ?_
          have : BV.relation 32 .eq (lenAt Lg k) 0 = true := by bv_goal
          rw [this] at hz; exact absurd hz (by decide)
        refine WpD.seq_assoc ?_
        apply store_mem_seq
        · tev [ht']
        · tev [hi]
        · omega
        · rw [pl]; omega
        rw [setCell_putTree_max _ t0 tfit sz]
        have sz' : (⟨cs, T0.symbols, BV.norm 32 k⟩ : Huff).WellSized := ⟨hcl, s0⟩
        have hidx : t + lenAt Lg k = t + ((lenAt Lg k).toNat : Int) := by omega
        have hc : cell (putTree M t ⟨cs, T0.symbols, BV.norm 32 k⟩) (t + ((lenAt Lg k).toNat : Int)) =
            cs.getD (lenAt Lg k).toNat 0 := cell_putTree_count t0 tfit sz' (by omega)
        have pl' := putTree_length' (T := ⟨cs, T0.symbols, BV.norm 32 k⟩) t0 tfit sz'
        have hrd' : cell (putTree M t ⟨cs, T0.symbols, BV.norm 32 k⟩) (lengths + k) = Lg.getD k 0 :=
          lread _ _ k more sz' rfl
        apply store_mem_seq
        · tev [ht', hi, hlg', hrd', hlen8, hidx]
        · tev [ht', hi, hlg', hrd', hlen8, hidx, hc]
        · omega
        · rw [pl']; omega
        rw [setCell_putTree_count _ t0 tfit sz' (by omega)]
        apply lassign'
        · tev [hi]
        · refine ⟨k + 1, _, _, _, rfl, by omega, ?_, by simp [hcl], ?_, by simp [ht'], by simp [hlg'],
            by simp [hn'], by simp [hm'], by simp [ho']⟩
          · rw [stepf]; unfold countStepM; simp only [hs15, hz, ite_true, Bool.false_eq_true, ite_false]
          · simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
      · refine WpD.ite_false_seq (by tev [hi, hlg', hrd, hlen8, hz]) ?_
        refine WpD.skip_seq ?_
        apply lassign'
        · tev [hi]
        · refine ⟨k + 1, _, _, _, rfl, by omega, ?_, hcl, ?_, by simp [ht'], by simp [hlg'],
            by simp [hn'], by simp [hm'], by simp [ho']⟩
          · rw [stepf]; unfold countStepM; simp only [hs15, hz, ite_true]
          · simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
    · rintro τ ⟨k, l, cs, ms, rfl, hk, hfold, hcl, hi, ht', hlg', hn', hm', ho'⟩ hb
      have fin : ¬ (k : Int) < num := by
        refine guard_false (p := (k : Int) < num) ?_ hb
        tguard [hi, hn']
      have hkn : k = num.toNat := by omega
      subst hkn
      have hcount : countsM Lg num.toNat = some (cs, ms) := by unfold countsM; exact hfold
      clear hfold
      have sz : (⟨cs, T0.symbols, ms⟩ : Huff).WellSized := ⟨hcl, s0⟩
      have pl := putTree_length' (T := ⟨cs, T0.symbols, ms⟩) t0 tfit sz
      generalize hY : putTree M t ⟨cs, T0.symbols, ms⟩ = Y at pl
      have hrdY : ∀ k : Nat, k < 16 → cell Y (t + k) = cs.getD k 0 := fun k hk => by
        rw [← hY]; exact cell_putTree_count t0 tfit sz hk
      have Hfit : H + 16 ≤ Y.length := by omega
      rw [← writeBlock_self (M := Y) (b := H) (n := 16) (by omega) (by omega)]
      generalize hL0 : (Y.drop H.toNat).take 16 = L0
      have L0l : L0.length = 16 := by rw [← hL0]; simp; omega
      tstep; tstep; tstep
      -- phase 3: the offsets
      refine WpD.while_seq (fun τ => ∃ (k : Nat) (l : Var → Int) (a nc : Int) (o : List Int),
          τ = ⟨withMemory γ1 (writeBlock Y H (o.take k ++ L0.drop k)), l⟩ ∧ k ≤ 16 ∧
          (List.range k).foldl (TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof.offStep cs)
            (some (1, 0, List.replicate 16 0)) = some (a, nc, o) ∧ o.length = 16 ∧
          l "i" = k ∧ l "available" = a ∧ l "num_codes" = nc ∧ l "t" = t ∧ l "lengths" = lengths ∧
          l "num" = num ∧ l "mark" = H ∧ l "offs" = H)
        ⟨0, upd (upd (upd l ⟨"available"⟩ 1) ⟨"num_codes"⟩ 0) ⟨"i"⟩ 0, 1, 0, List.replicate 16 0,
          by simp, by omega, rfl, by simp, by simp [Lib.upd_apply], by simp [Lib.upd_apply],
          by simp [Lib.upd_apply], by simp [Lib.upd_apply, ht'], by simp [Lib.upd_apply, hlg'],
          by simp [Lib.upd_apply, hn'], by simp [Lib.upd_apply, hm'], by simp [Lib.upd_apply, ho']⟩ ?_ ?_ ?_
      · rintro τ ⟨k, l, a, nc, o, rfl, hk, -, -, hi, -⟩
        exact ⟨BV.relation 32 .ult k 16, by tev [hi]⟩
      · rintro τ ⟨k, l, a, nc, o, rfl, hk, hfo, hol, hi, ha, hnc, ht3, hlg3, hn3, hm3, ho3⟩ hb
        have more : k < 16 := by
          refine guard_true (p := k < 16) ?_ hb
          tguard [hi]
        have wl : (o.take k ++ L0.drop k).length = 16 := by simp [hol, L0l]; omega
        have wfit : H.toNat + (o.take k ++ L0.drop k).length ≤ Y.length := by rw [wl]; omega
        have hc3 : cell (writeBlock Y H (o.take k ++ L0.drop k)) (t + k) = cs.getD k 0 := by
          rw [Support.cell_writeBlock_outside (by omega) wfit (by omega) (Or.inl (by omega)), hrdY k more]
        have pw := Support.writeBlock_length (contents := Y) (cells := o.take k ++ L0.drop k) (by omega) wfit
        have stepf : (List.range (k + 1)).foldl (TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof.offStep cs)
            (some (1, 0, List.replicate 16 0)) =
            TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof.offStep cs (some (a, nc, o)) k := by
          rw [foldl_range_succ, hfo]
        tstep [ht3, hi, hc3, pw]
        cases hu : BV.relation 32 .ult a (BV.norm 16 (cs.getD k 0))
        · refine WpD.ite_false_seq (by tev [ha, hu]) ?_
          refine WpD.skip_seq ?_
          tstep
          apply store_mem_seq
          · tev [ho3, hi]
          · tev [hnc]
          · omega
          · rw [pw]; omega
          rw [writeBlock_setCell (by omega) (by rw [wl]; exact more) wfit, take_prefix hol L0l more]
          tstep; apply lassign'
          · tev [hi]
          · refine ⟨k + 1, _, BV.binaryTotal 32 .mul 2 (BV.binaryTotal 32 .sub a (BV.norm 16 (cs.getD k 0))),
              BV.binaryTotal 32 .add nc (BV.norm 16 (cs.getD k 0)), o.set k (BV.norm 16 nc), rfl, by omega,
              ?_, by simp [hol], ?_, ?_, ?_,
              by simp [Lib.upd_apply, ht3], by simp [Lib.upd_apply, hlg3], by simp [Lib.upd_apply, hn3],
              by simp [Lib.upd_apply, hm3], by simp [Lib.upd_apply, ho3]⟩
            · rw [stepf]; simp only [TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof.offStep, hu,
                Bool.false_eq_true, ite_false]
            · simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
            · simp [Lib.upd_apply, ha, hnc]
            · simp [Lib.upd_apply, ha, hnc]
        · refine WpD.ite_true_seq (by tev [ha, hu]) ?_
          tsteps [hm3]
          refine ⟨⟨cs, T0.symbols, ms⟩, _, ?_, back _, ?_⟩
          · refine bt_err1 hle hcount (offsets_none more ?_)
            rw [stepf]; simp only [TinfP.BuildTree.BuildTree_FillPure_.FillPhaseProof.offStep, hu, ite_true]
          · rw [hY]; exact agree_writeBlock (by omega) wfit
      · rintro τ ⟨k, l, a, nc, o, rfl, hk, hfo, hol, hi, ha, hnc, ht3, hlg3, hn3, hm3, ho3⟩ hb
        have fin : ¬ k < 16 := by
          refine guard_false (p := k < 16) ?_ hb
          tguard [hi]
        have k16 : k = 16 := by omega
        subst k16
        rw [show o.take 16 ++ L0.drop 16 = o by rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]]
        have hoff : offsetsM cs = some (a, nc, o) := by rw [offsetsM_eq]; exact hfo
        clear hfo
        have ofit : H.toNat + o.length ≤ Y.length := by rw [hol]; omega
        have hc1 : cell (writeBlock Y H o) (t + 1) = cs.getD 1 0 := by
          rw [Support.cell_writeBlock_outside (by omega) ofit (by omega) (Or.inl (by omega))]
          exact hrdY 1 (by omega)
        have pw := Support.writeBlock_length (contents := Y) (cells := o) (by omega) ofit
        cases hf : buildCheckFails a nc cs
        · refine WpD.ite_false_seq ((evalCheck (a := a) (nc := nc) (cs := cs) ?_ ?_ ?_ ?_).trans
            (by rw [hf])) ?_
          · tev [hnc]
          · tev [ha]
          · tev [hnc]
          · tev [ht3, hc1]
          refine WpD.skip_seq ?_
          subst hY
          have obd := offs_bound (by omega) small hcount hoff
          clear hrdY hc1 pw ofit hL0 L0l
          tstep
          refine WpD.while_seq (fun τ => ∃ (k : Nat) (l : Var → Int) (off sy : List Int),
              τ = ⟨withMemory γ1 (writeBlock (putTree M t ⟨cs, sy, ms⟩) H off), l⟩ ∧ k ≤ num.toNat ∧
              (List.range k).foldl (fillStepM Lg) (o, T0.symbols) = (off, sy) ∧ off.length = 16 ∧
              sy.length = 288 ∧
              l "i" = k ∧ l "t" = t ∧ l "lengths" = lengths ∧ l "num" = num ∧ l "mark" = H ∧
              l "offs" = H ∧ l "num_codes" = nc)
            ⟨0, _, o, T0.symbols, rfl, by omega, rfl, hol, s0, by simp [Lib.upd_apply],
              by simp [Lib.upd_apply, ht3], by simp [Lib.upd_apply, hlg3], by simp [Lib.upd_apply, hn3],
              by simp [Lib.upd_apply, hm3], by simp [Lib.upd_apply, ho3], by simp [Lib.upd_apply, hnc]⟩
            ?_ ?_ ?_
          · rintro τ ⟨k, l, off, sy, rfl, hk, -, -, -, hi, -, -, hn4, -⟩
            exact ⟨BV.relation 32 .ult k num, by tev [hi, hn4]⟩
          · rintro τ ⟨k, l, off, sy, rfl, hk, hfo, hofl, hsyl, hi, ht4, hlg4, hn4, hm4, ho4, hnc4⟩ hb
            have more : (k : Int) < num := by
              refine guard_true (p := (k : Int) < num) ?_ hb
              tguard [hi, hn4]
            have sz : (⟨cs, sy, ms⟩ : Huff).WellSized := ⟨hcl, hsyl⟩
            have pl := putTree_length' (T := ⟨cs, sy, ms⟩) t0 tfit sz
            have owfit : H.toNat + off.length ≤ (putTree M t ⟨cs, sy, ms⟩).length := by
              rw [hofl, pl]; omega
            have hrd : cell (writeBlock (putTree M t ⟨cs, sy, ms⟩) H off) (lengths + k) = Lg.getD k 0 := by
              rw [Support.cell_writeBlock_outside (by omega) owfit (by omega) (Or.inl (by omega))]
              exact lread _ _ k more sz rfl
            have pw := Support.writeBlock_length (contents := putTree M t ⟨cs, sy, ms⟩) (cells := off)
              (by omega) owfit
            have lrng : 0 ≤ lenAt Lg k ∧ lenAt Lg k < 256 := by unfold lenAt; rw [bv_norm]; omega
            have l15 := small k (by omega)
            have hlen8 : BV.norm 8 (Lg.getD k 0) = lenAt Lg k := rfl
            have stepf : (List.range (k + 1)).foldl (fillStepM Lg) (o, T0.symbols) =
                fillStepM Lg (off, sy) k := by rw [foldl_range_succ, hfo]
            cases hz : BV.relation 32 .eq (lenAt Lg k) 0
            · refine WpD.ite_true_seq (by tev [hi, hlg4, hrd, hlen8, hz]) ?_
              have lpos : 1 ≤ lenAt Lg k := by
                refine Classical.byContradiction fun hh => ?_
                have : BV.relation 32 .eq (lenAt Lg k) 0 = true := by bv_goal
                rw [this] at hz; exact absurd hz (by decide)
              generalize hlv : (lenAt Lg k).toNat = lv
              have lvi : lenAt Lg k = (lv : Int) := by omega
              have fp := (fill_prefix Lg o T0.symbols num.toNat small hol obd.2 k (by omega)).2 lv
                (by omega) (by omega)
              rw [hfo] at fp
              have ob := obd.2 lv (by omega) (by omega)
              have hm := cnt_mono Lg lv (k := k + 1) num.toNat (by omega)
              have hs := cnt_succ Lg k lv
              rw [if_pos lvi] at hs
              simp only at fp
              generalize hsl : off.getD lv 0 = slot at fp
              have slot0 : 0 ≤ slot := by omega
              have slot288 : slot < 288 := by omega
              have hsl16 : BV.norm 16 slot = slot := by rw [bv_norm]; omega
              have hidx : H + lenAt Lg k = H + (lv : Int) := by rw [lvi]
              have hoffc : cell (writeBlock (putTree M t ⟨cs, sy, ms⟩) H off) (H + (lv : Int)) = slot := by
                rw [Support.cell_writeBlock_inside (by omega) owfit (by rw [hofl]; omega), hsl]
              clear hfo fp ob hm hs
              refine WpD.seq_assoc ?_
              tstep [ho4, hi, hlg4, hrd, hlen8, hidx, hoffc, hsl16]
              try refine WpD.seq_assoc ?_
              apply store_mem_seq
              · tev [ho4, hi, hlg4, hrd, hlen8, hidx]
              · tev []
              · omega
              · rw [pw]; omega
              rw [writeBlock_setCell (by omega) (by rw [hofl]; omega) owfit]
              have owfit' : H.toNat + (off.set lv (BV.binaryTotal 16 .add slot 1)).length ≤
                  (putTree M t ⟨cs, sy, ms⟩).length := by simp [hofl, pl]; omega
              have pw' := Support.writeBlock_length (contents := putTree M t ⟨cs, sy, ms⟩)
                (cells := off.set lv (BV.binaryTotal 16 .add slot 1)) (by omega) owfit'
              try refine WpD.seq_assoc ?_
              apply store_mem_seq
              · tev [ht4]
              · tev [hi]
              · omega
              · rw [pw']; omega
              rw [setCell_writeBlock_out (by omega) owfit' (by omega) (by omega) (by rw [pl]; omega),
                show t + 16 + slot = t + 16 + ((slot.toNat : Nat) : Int) by omega,
                setCell_putTree_symbol _ t0 tfit sz (by omega)]
              apply lassign'
              · tev [hi]
              · refine ⟨k + 1, _, off.set lv (BV.binaryTotal 16 .add slot 1),
                  sy.set slot.toNat (BV.norm 16 k), rfl, by omega, ?_, by simp [hofl], by simp [hsyl],
                  ?_, by simp [Lib.upd_apply, ht4], by simp [Lib.upd_apply, hlg4],
                  by simp [Lib.upd_apply, hn4], by simp [Lib.upd_apply, hm4], by simp [Lib.upd_apply, ho4],
                  by simp [Lib.upd_apply, hnc4]⟩
                · rw [stepf]; unfold fillStepM
                  simp only [hz, Bool.false_eq_true, ite_false, hlv, hsl, hsl16]
                · simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
            · refine WpD.ite_false_seq (by tev [hi, hlg4, hrd, hlen8, hz]) ?_
              refine WpD.skip_seq ?_
              apply lassign'
              · tev [hi]
              · refine ⟨k + 1, _, off, sy, rfl, by omega, ?_, hofl, hsyl, ?_,
                  by simp [Lib.upd_apply, ht4], by simp [Lib.upd_apply, hlg4],
                  by simp [Lib.upd_apply, hn4], by simp [Lib.upd_apply, hm4], by simp [Lib.upd_apply, ho4],
                  by simp [Lib.upd_apply, hnc4]⟩
                · rw [stepf]; unfold fillStepM; simp only [hz, ite_true]
                · simp only [Lib.upd_apply, ite_true]; rw [bv_add]; omega
          · rintro τ ⟨k, l, off, sy, rfl, hk, hfo, hofl, hsyl, hi, ht4, hlg4, hn4, hm4, ho4, hnc4⟩ hb
            have fin : ¬ (k : Int) < num := by
              refine guard_false (p := (k : Int) < num) ?_ hb
              tguard [hi, hn4]
            have hkn : k = num.toNat := by omega
            subst hkn
            have hfill : fillM Lg num.toNat o T0.symbols = (off, sy) := by unfold fillM; exact hfo
            clear hfo
            have sz : (⟨cs, sy, ms⟩ : Huff).WellSized := ⟨hcl, hsyl⟩
            have pl := putTree_length' (T := ⟨cs, sy, ms⟩) t0 tfit sz
            have owfit : H.toNat + off.length ≤ (putTree M t ⟨cs, sy, ms⟩).length := by
              rw [hofl, pl]; omega
            have hok := bt_ok (T0 := T0) hle hcount hoff hf
            rw [hfill] at hok
            clear hfill obd hcount hoff hf
            cases hn1 : BV.relation 32 .eq nc 1
            · refine WpD.ite_false_seq (by tev [hnc4, hn1]) ?_
              refine WpD.skip_seq ?_
              tsteps [hm4]
              refine ⟨⟨cs, sy, ms⟩, _, ?_, back _, agree_writeBlock (by omega) owfit⟩
              rw [hok, hn1]; rfl
            · refine WpD.ite_true_seq (by tev [hnc4, hn1]) ?_
              refine WpD.seq_assoc ?_
              have pw := Support.writeBlock_length (contents := putTree M t ⟨cs, sy, ms⟩) (cells := off)
                (by omega) owfit
              apply store_mem_seq
              · tev [ht4]
              · tev []
              · omega
              · rw [pw]; omega
              rw [setCell_writeBlock_out (by omega) owfit (by omega) (by omega) (by rw [pl]; omega),
                show t + 1 = t + ((1 : Nat) : Int) by omega,
                setCell_putTree_count _ t0 tfit sz (by omega)]
              have sz' : (⟨cs.set 1 2, sy, ms⟩ : Huff).WellSized := ⟨by simp [hcl], hsyl⟩
              have pl' := putTree_length' (T := ⟨cs.set 1 2, sy, ms⟩) t0 tfit sz'
              have owfit' : H.toNat + off.length ≤ (putTree M t ⟨cs.set 1 2, sy, ms⟩).length := by
                rw [hofl, pl']; omega
              have hmx : cell (writeBlock (putTree M t ⟨cs.set 1 2, sy, ms⟩) H off) (t + 304) = ms := by
                rw [Support.cell_writeBlock_outside (by omega) owfit' (by omega) (Or.inl (by omega))]
                exact cell_putTree_max t0 tfit sz'
              have pw' := Support.writeBlock_length (contents := putTree M t ⟨cs.set 1 2, sy, ms⟩)
                (cells := off) (by omega) owfit'
              apply store_mem_seq
              · tev [ht4]
              · tev [ht4, hmx]
              · omega
              · rw [pw']; omega
              rw [setCell_writeBlock_out (by omega) owfit' (by omega) (by omega) (by rw [pl']; omega),
                show t + 16 + 1 = t + 16 + ((1 : Nat) : Int) by omega,
                setCell_putTree_symbol _ t0 tfit sz' (by omega)]
              tsteps [hm4]
              have owfit'' : H.toNat + off.length ≤
                  (putTree M t (singleCodeM ⟨cs, sy, ms⟩)).length := by
                rw [hofl, putTree_length' t0 tfit (by exact ⟨by simp [singleCodeM, hcl], by simp [singleCodeM, hsyl]⟩)]
                omega
              refine ⟨singleCodeM ⟨cs, sy, ms⟩, _, ?_, back _, agree_writeBlock (by omega) owfit''⟩
              rw [hok, hn1]; rfl
        · refine WpD.ite_true_seq ((evalCheck (a := a) (nc := nc) (cs := cs) ?_ ?_ ?_ ?_).trans
            (by rw [hf])) ?_
          · tev [hnc]
          · tev [ha]
          · tev [hnc]
          · tev [ht3, hc1]
          tsteps [hm3]
          refine ⟨⟨cs, T0.symbols, ms⟩, _, bt_err2 hle hcount hoff hf, back _, ?_⟩
          rw [hY]; exact agree_writeBlock (by omega) ofit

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

theorem tinf_tinf_build_tree_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.BuildTree.contract Tinf.Specs.library.table "tinf_build_tree" := by
  exact TinfP.Code.buildTree_wp
