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

end Support_PutHdrHdrOf_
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
theorem withMemory_vars (γ : Globals) (M : List Int) : (withMemory γ M).vars = γ.vars := rfl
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

theorem slice_congr' {a b : List Int} {base len : Int} (hb : 0 ≤ base)
    (len_eq : a.length = b.length)
    (h : ∀ j : Nat, (j : Int) < len → cell a (base + j) = cell b (base + j)) :
    slice a base len = slice b base len := by
  unfold slice
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rw [List.getElem?_drop, List.getElem?_drop]
    have := h i (by omega)
    unfold cell at this
    rw [show (base + (i : Int)).toNat = base.toNat + i by omega] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    by_cases hk : base.toNat + i < a.length
    · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at this ⊢
      simpa using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- The numeric content of `DataOk`. -/
theorem ready_facts {γ : Globals} {C : List Int} {d : Int} (ready : DataOk (withMemory γ C) d) :
    0 ≤ d ∧ d + 618 ≤ γ.vars "heap_top" ∧ γ.vars "heap_top" ≤ C.length ∧ HdrSane (hdrOf C d) ∧
      StaticMemory.firstFree ≤ d ∧
      StaticMemory.firstFree ≤ (hdrOf C d).source ∧ (hdrOf C d).sourceEnd ≤ γ.vars "heap_top" ∧
      StaticMemory.firstFree ≤ (hdrOf C d).destStart ∧ (hdrOf C d).destEnd ≤ γ.vars "heap_top" ∧
      (d + 618 ≤ (hdrOf C d).source ∨ (hdrOf C d).sourceEnd ≤ d) ∧
      (d + 618 ≤ (hdrOf C d).destStart ∨ (hdrOf C d).destEnd ≤ d) ∧
      ((hdrOf C d).sourceEnd ≤ (hdrOf C d).destStart ∨ (hdrOf C d).destEnd ≤ (hdrOf C d).source) ∧
      StaticTables C := by
  obtain ⟨static, -, ⟨dLow, -, dHigh, heap⟩, sane, ⟨sLow, sLen, sHigh, -⟩,
    ⟨tLow, tLen, tHigh, -⟩, disj⟩ := ready
  simp only [memory_withMemory, withMemory_vars] at *
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have dsize : Data.size = 618 := rfl
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true] at disj
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := disj
  refine ⟨by omega, by omega, heap, sane, dLow, sLow, by omega, tLow, by omega, by omega, by omega,
    by omega, static⟩

theorem treeOf_putHdr {C : List Int} {d t : Int} {h : Hdr} (d0 : 0 ≤ d) (fits : d + 8 ≤ C.length)
    (ht : d + 8 ≤ t) : treeOf (putHdr C d h) t = treeOf C t := by
  unfold treeOf putHdr
  rw [Support.slice_writeBlock_apart d0 (by simp [Hdr.cells]; omega) (by omega)
    (by unfold Disjoint; simp [Hdr.cells]; omega)]

theorem tree_cell304 {C : List Int} {t : Int} (t0 : 0 ≤ t) (fits : t + 305 ≤ C.length) :
    cell C (t + 304) = (treeOf C t).maxSym := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
  congr 2
  omega

/-- Header writes do not change what the reader models see. -/
theorem reader_putHdr {C : List Int} {d : Int} {h h' : Hdr} (d0 : 0 ≤ d) (fits : d + 8 ≤ C.length)
    (ordered : h.source ≤ h.sourceEnd) (s0 : 0 ≤ h.source)
    (apart : d + 8 ≤ h.source ∨ h.sourceEnd ≤ d) :
    (∀ num base, getbitsBaseM (putHdr C d h') h num base = getbitsBaseM C h num base) ∧
      (∀ t, decodeSymM (putHdr C d h') h t = decodeSymM C h t) := by
  obtain ⟨-, -, gb, ds⟩ := Facts.reader_local (c := putHdr C d h') (c' := C) (h := h) ordered
    (fun a a1 a2 => cell_putHdr_out d0 fits (by omega) (by omega))
  exact ⟨gb, ds⟩

theorem static_cell {C : List Int} (tables : StaticTables C) {i : Nat}
    (inside : i < StaticMemory.image.length) : cell C i = StaticMemory.image.getD i 0 := by
  unfold StaticTables at tables
  have len : StaticMemory.image.length ≤ C.length := by
    have := congrArg List.length tables
    simp at this; omega
  unfold cell
  rw [← tables]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Int.toNat_natCast]
  simp [inside]

set_option maxRecDepth 10000 in
theorem static_tables :
    ∀ s : Nat, s < 30 →
      BV.norm 8 (StaticMemory.image.getD (20 + s) 0) = StaticMemory.lengthBits.getD s 0 ∧
        BV.norm 16 (StaticMemory.image.getD (50 + s) 0) = StaticMemory.lengthBase.getD s 0 ∧
        BV.norm 8 (StaticMemory.image.getD (80 + s) 0) = StaticMemory.distBits.getD s 0 ∧
        BV.norm 16 (StaticMemory.image.getD (110 + s) 0) = StaticMemory.distBase.getD s 0 ∧
        StaticMemory.lengthBits.getD s 0 ≤ (if s = 29 then 127 else 5) ∧
        0 ≤ StaticMemory.lengthBits.getD s 0 ∧
        0 ≤ StaticMemory.lengthBase.getD s 0 ∧ StaticMemory.lengthBase.getD s 0 ≤ 258 ∧
        0 ≤ StaticMemory.distBits.getD s 0 ∧ StaticMemory.distBits.getD s 0 ≤ 13 ∧
        1 ≤ StaticMemory.distBase.getD s 0 ∧ StaticMemory.distBase.getD s 0 ≤ 24577 := by
  decide

set_option maxRecDepth 10000 in
theorem image_len : StaticMemory.image.length = 140 := by decide
theorem firstFree_eq : StaticMemory.firstFree = 140 := by decide

theorem len_tables {C : List Int} (static : StaticTables C) {s : Int} (s0 : 0 ≤ s) (s1 : s ≤ 28) :
    BV.norm 8 (cell C (20 + s)) = StaticMemory.lengthBits.getD s.toNat 0 ∧
      BV.norm 16 (cell C (50 + s)) = StaticMemory.lengthBase.getD s.toNat 0 ∧
      0 ≤ StaticMemory.lengthBits.getD s.toNat 0 ∧ StaticMemory.lengthBits.getD s.toNat 0 ≤ 5 ∧
      0 ≤ StaticMemory.lengthBase.getD s.toNat 0 ∧ StaticMemory.lengthBase.getD s.toNat 0 ≤ 258 := by
  obtain ⟨tb1, tb2, -, -, tb5, tb6, tb7, tb8, -⟩ := static_tables s.toNat (by omega)
  have il := image_len
  refine ⟨?_, ?_, tb6, ?_, tb7, tb8⟩
  · rw [show (20 + s) = ((20 + s.toNat : Nat) : Int) by omega, static_cell static (by omega)]
    exact tb1
  · rw [show (50 + s) = ((50 + s.toNat : Nat) : Int) by omega, static_cell static (by omega)]
    exact tb2
  · rw [if_neg (by omega)] at tb5; exact tb5

theorem dist_tables {C : List Int} (static : StaticTables C) {s : Int} (s0 : 0 ≤ s) (s1 : s ≤ 29) :
    BV.norm 8 (cell C (80 + s)) = StaticMemory.distBits.getD s.toNat 0 ∧
      BV.norm 16 (cell C (110 + s)) = StaticMemory.distBase.getD s.toNat 0 ∧
      0 ≤ StaticMemory.distBits.getD s.toNat 0 ∧ StaticMemory.distBits.getD s.toNat 0 ≤ 13 ∧
      1 ≤ StaticMemory.distBase.getD s.toNat 0 ∧ StaticMemory.distBase.getD s.toNat 0 ≤ 24577 := by
  obtain ⟨-, -, tb3, tb4, -, -, -, -, tb9, tb10, tb11, tb12⟩ := static_tables s.toNat (by omega)
  have il := image_len
  refine ⟨?_, ?_, tb9, tb10, tb11, tb12⟩
  · rw [show (80 + s) = ((80 + s.toNat : Nat) : Int) by omega, static_cell static (by omega)]
    exact tb3
  · rw [show (110 + s) = ((110 + s.toNat : Nat) : Int) by omega, static_cell static (by omega)]
    exact tb4

/-- The first `k` passes of the copy of a match. -/
def copyPrefix (C : List Int) (dest offs : Int) (k : Nat) : List Int :=
  (List.range k).foldl
    (fun acc (i : Nat) =>
      setCell acc (dest + i) (BV.norm 8 (cell acc (dest + sint32 (BV.binaryTotal 32 .sub (i : Int) offs)))))
    C

theorem copyPrefix_length (C : List Int) (dest offs : Int) (k : Nat) :
    (copyPrefix C dest offs k).length = C.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold copyPrefix at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, setCell_length, ih]

theorem sint32_sub_small {k offs : Int} (k0 : 0 ≤ k) (k1 : k < 65536) (o0 : 0 ≤ offs)
    (o1 : offs < 65536) : sint32 (BV.binaryTotal 32 .sub k offs) = k - offs := by
  unfold sint32; rw [bv_norm, bv_sub]; omega

theorem copy_step {C : List Int} {d dest offs : Int} {h : Hdr} {k : Nat} (d0 : 0 ≤ d)
    (fits : d + 8 ≤ C.length) (k1 : (k : Int) < 65536) (o0 : 0 ≤ offs) (o1 : offs < 65536)
    (lo : 0 ≤ dest + k - offs) (hi : dest + k < C.length)
    (apart : dest + k - offs ≥ d + 8 ∨ dest + k < d) (apart' : dest + k ≥ d + 8 ∨ dest + k < d)
    (apart'' : dest - offs ≥ d + 8 ∨ dest + k < d) :
    setCell (putHdr (copyPrefix C dest offs k) d h) (dest + k)
        (BV.norm 8 (cell (copyPrefix C dest offs k) (dest + (k - offs)))) =
      putHdr (copyPrefix C dest offs (k + 1)) d h := by
  have hl := copyPrefix_length C dest offs k
  rw [setCell_putHdr_out d0 (by omega) (by rw [hl]; omega) (by rw [hl]; omega) (by omega)]
  congr 1
  unfold copyPrefix
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [sint32_sub_small (by omega) k1 o0 o1]

theorem evalOr {σ : State} {b1 b2 : BExpr} {x y : Bool} (h1 : evalBExpr b1 σ = .ok x)
    (h2 : evalBExpr b2 σ = .ok y) : evalBExpr (.or b1 b2) σ = .ok (x || y) := by
  rw [Lib.evalBExpr_or, h1]; cases x <;> simp [h2, Lib.bind_ok]

/-- A pass that ends the run. -/
theorem run_done {LT DT : Huff} {d : Int} {M C : List Int} {r : Int} {f : List Int}
    (k : ∀ r f, BlockRun LT DT d C r f → BlockRun LT DT d M r f)
    (step : blockStepM LT DT d C = some (.done r f)) : BlockRun LT DT d M r f :=
  k r f (BlockRun.done step)

/-- A pass that continues the run: the invariant again. -/
theorem run_next {γ : Globals} {LT DT : Huff} {d : Int} {M C C' : List Int}
    (ready : DataOk (withMemory γ C) d) (adv : Advance d M C)
    (tl : treeOf C (d + 8) = LT) (td : treeOf C (d + 313) = DT)
    (k : ∀ r f, BlockRun LT DT d C r f → BlockRun LT DT d M r f)
    (step : blockStepM LT DT d C = some (.next C')) :
    Advance d M C' ∧ treeOf C' (d + 8) = LT ∧ treeOf C' (d + 313) = DT ∧
      (∀ r f, BlockRun LT DT d C' r f → BlockRun LT DT d M r f) := by
  obtain ⟨d0, dtop, toplen, sane, dff, sff, se, tff, te, apS, apT, apST, -⟩ := ready_facts ready
  have dsize : Data.size = 618 := rfl
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have destIn : Valid C (hdrOf C d).destStart ((hdrOf C d).destEnd - (hdrOf C d).destStart) := by
    have := sane
    unfold IntermediateSpecs.Valid; obtain ⟨_, _, _, _, _⟩ := this; omega
  obtain ⟨adv1, frame, -⟩ := Facts.blockStepM_advance (d0) (by omega) sane destIn step
  simp only [BlockStep.contents] at adv1 frame
  obtain ⟨len1, ⟨se1, src1, ds1, de1, dst1, sane1⟩, -⟩ := adv1
  obtain ⟨s0, s1, s2, s3, s4⟩ := sane
  have ⟨t0, t1, t2, t3, t4⟩ := sane1
  have keep : ∀ t : Int, d + 8 ≤ t → t + 305 ≤ d + 618 → treeOf C' t = treeOf C t := by
    intro t ht1 ht2
    unfold treeOf
    congr 1
    refine slice_congr' (by omega) len1 (fun j hj => ?_)
    have hj' : (j : Int) < 305 := by simpa [Tree.size] using hj
    refine frame _ (by omega) (by unfold hdrCells; omega) ?_
    omega
  refine ⟨Support.advance_trans adv ⟨len1, ⟨se1, src1, ds1, de1, dst1, sane1⟩, ?_⟩,
    by rw [keep _ (by omega) (by omega), tl], by rw [keep _ (by omega) (by omega), td],
    fun r f run => k r f (BlockRun.next step run)⟩
  intro a a0 ad hout
  exact frame a a0 (by unfold hdrCells; omega) hout

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_ovf {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 : Hdr}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1)) (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = false) :
    blockStepM LT DT d C = some (.done TINF_DATA_ERROR (putHdr C d h1)) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_pos (by simp [hov])]

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_full {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 : Hdr}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1)) (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = true)
    (hrel : BV.relation 32 .slt sym 256 = true) (hfull : h1.dest = h1.destEnd) :
    blockStepM LT DT d C = some (.done TINF_BUF_ERROR (putHdr C d h1)) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_neg (by simp [hov]), if_pos hrel, if_pos hfull]

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_lit {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 : Hdr}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1)) (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = true)
    (hrel : BV.relation 32 .slt sym 256 = true) (hfull : ¬ h1.dest = h1.destEnd) :
    blockStepM LT DT d C = some (.next (putHdr (setCell C h1.dest (BV.norm 8 sym)) d { h1 with dest := h1.dest + 1 })) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_neg (by simp [hov]), if_pos hrel, if_neg hfull]

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_eob {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 : Hdr}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1)) (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = true)
    (hrel : BV.relation 32 .slt sym 256 = false) (heq : BV.relation 32 .eq sym 256 = true) :
    blockStepM LT DT d C = some (.done TINF_OK (putHdr C d h1)) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_neg (by simp [hov]), if_neg (by simp [hrel]), if_pos heq]

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_err {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 : Hdr}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1))
    (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = true)
    (hrel : BV.relation 32 .slt sym 256 = false) (heq : BV.relation 32 .eq sym 256 = false)
    (hc : (BV.relation 32 .slt (BV.norm 32 LT.maxSym) sym ||
      BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) ||
      BV.relation 32 .eq (BV.norm 32 DT.maxSym) (BV.norm 32 (-1))) = true) :
    blockStepM LT DT d C = some (.done TINF_DATA_ERROR (putHdr C d h1)) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_neg (by simp [hov]), if_neg (by simp [hrel]), if_neg (by simp [heq]), if_pos hc]

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem step_match {LT DT : Huff} {d : Int} {C : List Int} {sym : Int} {h1 h2 h3 h4 : Hdr}
    {len dist offs : Int}
    (hdec : decodeSymM C (hdrOf C d) LT = some (sym, h1))
    (hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0 = true)
    (hrel : BV.relation 32 .slt sym 256 = false) (heq : BV.relation 32 .eq sym 256 = false)
    (hc : (BV.relation 32 .slt (BV.norm 32 LT.maxSym) sym ||
      BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) ||
      BV.relation 32 .eq (BV.norm 32 DT.maxSym) (BV.norm 32 (-1))) = false)
    (hgb : getbitsBaseM C h1
      (StaticMemory.lengthBits.getD (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat 0)
      (StaticMemory.lengthBase.getD (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat 0) = (len, h2))
    (hdec2 : decodeSymM C h2 DT = some (dist, h3))
    (hgb2 : getbitsBaseM C h3 (StaticMemory.distBits.getD (sint32 dist).toNat 0)
      (StaticMemory.distBase.getD (sint32 dist).toNat 0) = (offs, h4)) :
    blockStepM LT DT d C =
      if (BV.relation 32 .slt (BV.norm 32 DT.maxSym) dist || BV.relation 32 .slt 29 dist) = true then
        some (.done TINF_DATA_ERROR (putHdr C d h3))
      else if h4.dest - h4.destStart < sint32 offs then
        some (.done TINF_DATA_ERROR (putHdr C d h4))
      else if h4.destEnd - h4.dest < sint32 len then
        some (.done TINF_BUF_ERROR (putHdr C d h4))
      else
        some (.next (putHdr (copyMatchM C h4.dest offs len) d
          { h4 with dest := h4.dest + sint32 len })) := by
  unfold blockStepM
  split
  · rename_i e; rw [hdec] at e; cases e
  rename_i sym' h1' e
  rw [hdec] at e; cases e
  rw [if_neg (by simp [hov]), if_neg (by simp [hrel]), if_neg (by simp [heq]), if_neg (by simp [hc])]
  dsimp (config := { zeta := true, iota := false, proj := false, beta := false, eta := false }) only
  rw [hgb]
  dsimp only
  rw [hdec2]
  dsimp only
  rw [hgb2]
end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

section Hdr2
variable {M : List Int} {d : Int} {h : Hdr}
end Hdr2

theorem advance_refl {d : Int} {c : List Int} (sane : HdrSane (hdrOf c d)) : Advance d c c :=
  ⟨rfl, hdrAdvance_refl sane, fun _ _ _ _ => rfl⟩

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

attribute [local irreducible] getbitsBaseM decodeSymM copyMatchM in
theorem inflateBlockData_wp : ProcWp Γ InflateBlockData.contract F "tinf_inflate_block_data" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨d, _ | ⟨lt, _ | ⟨dt, _ | _⟩⟩⟩ <;> simp [tinf_inflate_block_data] at hlen
  simp only [InflateBlockData.contract, ReturnSpec.toContract, Contract.returning,
    InflateBlockData.spec] at hpre ⊢
  obtain ⟨ready, rfl, rfl, decL, decD⟩ := hpre
  have sl : Data.ltree = 8 := rfl
  have sd : Data.dtree = 313 := rfl
  simp only [sl, sd] at decL decD ⊢
  have ready' : DataOk (withMemory γ (memory γ)) d := by rw [withMemory_self]; exact ready
  generalize hM : memory γ = M at *
  generalize hLT : treeOf M (d + 8) = LT at *
  generalize hDT : treeOf M (d + 313) = DT at *
  show WpD F Γ tinf_inflate_block_dataBody _ ⟨γ, assignParams ["d", "lt", "dt"] [d, d + 8, d + 313]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (upd (fun _ => (0 : Int)) ("dt" : Var) (d + 313)) ("lt" : Var) (d + 8))
    ("d" : Var) d = l0
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ M, l0⟩ by rw [← hM, withMemory_self]]
  unfold tinf_inflate_block_dataBody
  refine WpD.whileDo (fun τ => ∃ (C : List Int) (l : Var → Int),
      τ = ⟨withMemory γ C, l⟩ ∧ l "d" = d ∧ l "lt" = d + 8 ∧ l "dt" = d + 313 ∧
      Advance d M C ∧ treeOf C (d + 8) = LT ∧ treeOf C (d + 313) = DT ∧
      (∀ r f, BlockRun LT DT d C r f → BlockRun LT DT d M r f))
    ⟨M, l0, rfl, by rw [← hl0]; rfl, by rw [← hl0]; rfl, by rw [← hl0]; rfl,
      advance_refl (ready_facts ready').2.2.2.1, hLT, hDT, fun _ _ h => h⟩ ?_ ?_ ?_
  · rintro τ ⟨C, l, rfl, -⟩
    exact ⟨true, by tev⟩
  rotate_left
  · rintro τ ⟨C, l, rfl, -⟩ hg
    simp [Lib.evalBExpr_tt] at hg
  rintro τ ⟨C, l, rfl, hd, hlt, hdt, adv, tl, td, kC⟩ -
  have readyC : DataOk (withMemory γ C) d := by
    have := Support.dataOk_advance ready' (by rw [memory_withMemory]; exact adv)
    rwa [withMemory_withMemory] at this
  obtain ⟨d0, dtop, toplen, sane, dff, sff, se, tff, te, apS, apT, apST, static⟩ := ready_facts readyC
  have ffe := firstFree_eq
  have Clen : C.length = M.length := adv.1
  have dfit : d + 8 ≤ C.length := by omega
  tcall [hd, hlt]
  · exact ⟨readyC, Or.inl rfl, by show Decodable (treeOf C (d + 8)); rw [tl]; exact decL⟩
  intro sym g1 hg1
  simp only [DecodeSymbol.spec, memory_withMemory, tl] at hg1
  obtain ⟨h1, hdec, rfl⟩ := hg1
  rw [withMemory_withMemory]
  obtain ⟨adv1, same1, sym0, sym1⟩ := Facts.decodeSymM_advance sane hdec
  generalize hl1 : upd l "sym" sym = l1
  have l1d : l1 "d" = d := by rw [← hl1]; simp [hd]
  have l1lt : l1 "lt" = d + 8 := by rw [← hl1]; simp [hlt]
  have l1dt : l1 "dt" = d + 313 := by rw [← hl1]; simp [hdt]
  have l1s : l1 "sym" = sym := by rw [← hl1]; simp
  have done : ∀ r f, blockStepM LT DT d C = some (.done r f) →
      ∃ contents, BlockRun LT DT d M r contents ∧ withMemory γ f = withMemory γ contents :=
    fun r f step => ⟨f, run_done kC step, rfl⟩
  cases hov : BV.relation 32 .eq (BV.norm 32 h1.overflow) 0
  · refine WpD.ite_true_seq (by tev [l1d, hov]) ?_
    tsteps
    exact done _ _ (step_ovf hdec hov)
  refine WpD.ite_false_seq (by tev [l1d, hov]) ?_
  refine WpD.skip_seq ?_
  have dsane := sane
  obtain ⟨s0, s1, s2, s3, s4⟩ := dsane
  obtain ⟨ae, as, ads, ade, adst, sane1⟩ := adv1
  have h1sane := sane1
  obtain ⟨u0, u1, u2, u3, u4⟩ := h1sane
  by_cases hsl : sym < 256
  · have hrel : BV.relation 32 .slt sym 256 = true := by bv_goal
    refine WpD.ite_true (by tguard [l1s]) ?_
    by_cases hfull : h1.dest = h1.destEnd
    · refine WpD.ite_true_seq (by tguard [l1d]) ?_
      tsteps
      exact done _ _ (step_full hdec hov hrel hfull)
    refine WpD.ite_false_seq (by tguard [l1d]) ?_
    refine WpD.skip_seq ?_
    tstore [l1d, l1s]
    rw [setCell_putHdr_out d0 (by omega) dfit (by omega) (by omega)]
    tstep [l1d]
    have hstep : blockStepM LT DT d C = some (.next (putHdr (setCell C h1.dest (BV.norm 8 sym)) d
        { h1 with dest := h1.dest + 1 })) := by
      exact step_lit hdec hov hrel hfull
    obtain ⟨adv', tl', td', k'⟩ := run_next readyC adv tl td kC hstep
    exact ⟨_, l1, rfl, l1d, l1lt, l1dt, adv', tl', td', k'⟩
  have hrel : BV.relation 32 .slt sym 256 = false := by bv_goal
  refine WpD.ite_false (by tguard [l1s]) ?_
  by_cases h256 : sym = 256
  · have heq : BV.relation 32 .eq sym 256 = true := by bv_goal
    refine WpD.ite_true_seq (by tguard [l1s]) ?_
    tsteps
    exact done _ _ (step_eob hdec hov hrel heq)
  have heq : BV.relation 32 .eq sym 256 = false := by bv_goal
  refine WpD.ite_false_seq (by tguard [l1s]) ?_
  refine WpD.skip_seq ?_
  have hm1 : cell C (d + 8 + 304) = LT.maxSym := by
    rw [tree_cell304 (by omega) (by omega), tl]
  have hm2 : cell C (d + 313 + 304) = DT.maxSym := by
    rw [tree_cell304 (by omega) (by omega), td]
  have hn1 : BV.norm 32 (-1) = 4294967295 := by rw [bv_norm]; rfl
  cases hc : (BV.relation 32 .slt (BV.norm 32 LT.maxSym) sym ||
      BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) ||
      BV.relation 32 .eq (BV.norm 32 DT.maxSym) (BV.norm 32 (-1)))
  case true =>
    refine WpD.ite_true_seq ?_ ?_
    · tev [l1lt, l1s, l1dt, hm1, hm2]
      rw [hn1] at hc
      revert hc
      generalize BV.relation 32 .slt (BV.norm 32 LT.maxSym) sym = a
      generalize BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) = b
      generalize BV.relation 32 .eq (BV.norm 32 DT.maxSym) 4294967295 = c
      cases a <;> cases b <;> cases c <;> simp
    tsteps
    exact done _ _ (step_err hdec hov hrel heq hc)
  refine WpD.ite_false_seq ?_ ?_
  · tev [l1lt, l1s, l1dt, hm1, hm2]
    have hc' := hc
    rw [hn1] at hc'
    revert hc'
    generalize BV.relation 32 .slt (BV.norm 32 LT.maxSym) sym = a
    generalize BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) = b
    generalize BV.relation 32 .eq (BV.norm 32 DT.maxSym) 4294967295 = c
    cases a <;> cases b <;> cases c <;> simp
  refine WpD.skip_seq ?_
  have hc' := hc
  simp only [Bool.or_eq_false_iff] at hc'
  obtain ⟨⟨ca, cb⟩, cc⟩ := hc'
  have sv1 : BV.binaryTotal 32 .sub sym 257 = sym - 257 := by rw [bv_sub]; omega
  have sv28 : sym - 257 ≤ 28 := by
    refine Classical.byContradiction fun hh => ?_
    have : BV.relation 32 .slt 28 (BV.binaryTotal 32 .sub sym 257) = true := by rw [sv1]; bv_goal
    rw [this] at cb; exact absurd cb (by decide)
  tstep [l1s, sv1]
  generalize hl2 : upd l1 "sym" (sym - 257) = l2
  have l2d : l2 "d" = d := by rw [← hl2]; simp [l1d]
  have l2lt : l2 "lt" = d + 8 := by rw [← hl2]; simp [l1lt]
  have l2dt : l2 "dt" = d + 313 := by rw [← hl2]; simp [l1dt]
  have l2s : l2 "sym" = sym - 257 := by rw [← hl2]; simp
  have s0 : 0 ≤ sym - 257 := by omega
  obtain ⟨hrd1, hrd2, lb0, lb5, lbs0, lbs1⟩ := len_tables static s0 sv28
  have ready1 : DataOk (withMemory γ (putHdr C d h1)) d :=
    dataOk_putHdr' readyC rfl ⟨ae, as, ads, ade, adst, sane1⟩ same1
  have hdr1 : hdrOf (putHdr C d h1) d = h1 := Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)
  have src1 : 0 ≤ h1.source ∧ h1.source ≤ h1.sourceEnd ∧ (d + 8 ≤ h1.source ∨ h1.sourceEnd ≤ d) := by
    refine ⟨by omega, u2, by omega⟩
  tcall [l2d, l2s, hrd1, hrd2]
  · exact ⟨ready1, lb0, by omega⟩
  intro len g2 hg2
  simp only [GetbitsBase.spec, memory_withMemory, hdr1, (reader_putHdr (h' := h1) d0 dfit src1.2.1 src1.1 src1.2.2).1,
    putHdr_putHdr d0 dfit] at hg2
  obtain ⟨hlen2, rfl⟩ := hg2
  rw [withMemory_withMemory]
  obtain ⟨adv2, same2, rng2⟩ := Facts.getbitsBaseM_advance (contents := C)
    (base := StaticMemory.lengthBase.getD (sym - 257).toNat 0) sane1 lb0 (by omega)
  generalize hgb : getbitsBaseM C h1 (StaticMemory.lengthBits.getD (sym - 257).toNat 0)
    (StaticMemory.lengthBase.getD (sym - 257).toNat 0) = gb at hlen2 adv2 same2 rng2 ⊢
  obtain ⟨lv, h2⟩ := gb
  simp only at hlen2 adv2 same2 rng2 ⊢
  subst len
  have pw : (2 : Int) ^ (StaticMemory.lengthBits.getD (sym - 257).toNat 0).toNat ≤ 32 := by
    have : (StaticMemory.lengthBits.getD (sym - 257).toNat 0).toNat ≤ 5 := by omega
    generalize (StaticMemory.lengthBits.getD (sym - 257).toNat 0).toNat = n at this
    match n, this with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  obtain ⟨lvlo, lvhi⟩ := rng2 lbs0 (by omega)
  have lvB : 0 ≤ lv ∧ lv ≤ 290 := by omega
  clear lvlo lvhi pw rng2
  have hdr2 : hdrOf (putHdr C d h2) d = h2 := Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)
  have ready2 : DataOk (withMemory γ (putHdr C d h2)) d := by
    have := dataOk_putHdr' ready1 hdr1 adv2 same2
    rwa [putHdr_putHdr d0 dfit] at this
  have h2sane := adv2.2.2.2.2.2
  obtain ⟨v0, v1, v2, v3, v4⟩ := h2sane
  generalize hl3 : upd l2 "length" lv = l3
  have l3d : l3 "d" = d := by rw [← hl3]; simp [l2d]
  have l3dt : l3 "dt" = d + 313 := by rw [← hl3]; simp [l2dt]
  have l3lt : l3 "lt" = d + 8 := by rw [← hl3]; simp [l2lt]
  have l3n : l3 "length" = lv := by rw [← hl3]; simp
  have src2 : 0 ≤ h2.source ∧ h2.source ≤ h2.sourceEnd ∧ (d + 8 ≤ h2.source ∨ h2.sourceEnd ≤ d) := by
    obtain ⟨b1, b2, -⟩ := adv2
    refine ⟨by omega, v2, by omega⟩
  tcall [l3d, l3dt]
  · refine ⟨ready2, Or.inr rfl, ?_⟩
    show Decodable (treeOf (putHdr C d h2) (d + 313))
    rw [treeOf_putHdr d0 dfit (by omega), td]; exact decD cc
  intro dist g3 hg3
  simp only [DecodeSymbol.spec, memory_withMemory, hdr2, treeOf_putHdr d0 dfit (show d + 8 ≤ d + 313 by omega), td,
    (reader_putHdr (h' := h2) d0 dfit src2.2.1 src2.1 src2.2.2).2, putHdr_putHdr d0 dfit] at hg3
  obtain ⟨h3, hdec2, rfl⟩ := hg3
  clear src2 src1
  rw [withMemory_withMemory]
  obtain ⟨adv3, same3, dist0, dist1⟩ := Facts.decodeSymM_advance ⟨v0, v1, v2, v3, v4⟩ hdec2
  have hgbS : getbitsBaseM C h1
      (StaticMemory.lengthBits.getD (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat 0)
      (StaticMemory.lengthBase.getD (sint32 (BV.binaryTotal 32 .sub sym 257)).toNat 0) = (lv, h2) := by
    rw [sv1, sint32_small (by omega) (by omega)]; exact hgb
  rcases hq : getbitsBaseM C h3 (StaticMemory.distBits.getD (sint32 dist).toNat 0)
    (StaticMemory.distBase.getD (sint32 dist).toNat 0) with ⟨offs, h4⟩
  have model := step_match (DT := DT) hdec hov hrel heq hc hgbS hdec2 hq
  have hdr3 : hdrOf (putHdr C d h3) d = h3 := Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)
  have ready3 : DataOk (withMemory γ (putHdr C d h3)) d := by
    have := dataOk_putHdr' ready2 hdr2 adv3 same3
    rwa [putHdr_putHdr d0 dfit] at this
  generalize hl4 : upd l3 "dist" dist = l4
  have l4d : l4 "d" = d := by rw [← hl4]; simp [l3d]
  have l4dt : l4 "dt" = d + 313 := by rw [← hl4]; simp [l3dt]
  have l4lt : l4 "lt" = d + 8 := by rw [← hl4]; simp [l3lt]
  have l4n : l4 "length" = lv := by rw [← hl4]; simp [l3n]
  have l4s : l4 "dist" = dist := by rw [← hl4]; simp
  clear l3d l3dt l3lt l3n
  try clear hlen
  try clear ready
  try clear sl
  try clear sd
  try clear hLT
  try clear hDT
  try clear decL
  try clear decD
  try clear hl0
  try clear hd
  try clear hlt
  try clear hdt
  try clear sane
  try clear sff
  try clear se
  try clear tff
  try clear te
  try clear apS
  try clear apT
  try clear apST
  try clear ae
  try clear as
  try clear ads
  try clear ade
  try clear adst
  try clear sane1
  try clear u0
  try clear u1
  try clear u2
  try clear u3
  try clear u4
  try clear hl1
  try clear l1d
  try clear l1lt
  try clear l1dt
  try clear l1s
  try clear hsl
  try clear h256
  try clear hm1
  try clear hn1
  try clear ca
  try clear cb
  try clear cc
  try clear sv1
  try clear sv28
  try clear hl2
  try clear l2d
  try clear l2lt
  try clear l2dt
  try clear l2s
  try clear s0
  try clear hrd1
  try clear hrd2
  try clear lb0
  try clear lb5
  try clear lbs0
  try clear lbs1
  try clear ready1
  try clear hdr1
  try clear adv2
  try clear same2
  try clear hgb
  try clear hdr2
  try clear ready2
  try clear v0
  try clear v1
  try clear v2
  try clear v3
  try clear v4
  try clear hl3
  try clear adv3
  try clear same3
  try clear hgbS
  try clear hdec
  try clear hdec2
  try clear hov
  try clear hrel
  try clear heq
  try clear hc
  try clear sym0
  try clear sym1
  try clear ready'
  try clear hM
  have pl : ∀ h : Hdr, ((putHdr C d h).length : Int) = C.length := fun h => by
    rw [putHdr_length d0 dfit]
  have ffe' : StaticMemory.firstFree = 140 := ffe
  have e1 : evalBExpr (BV.slt 32 (BV.cast 32 (A "mem" (V "dt" + 304))) (V "dist"))
      ⟨withMemory γ (putHdr C d h3), l4⟩ = .ok (BV.relation 32 .slt (BV.norm 32 DT.maxSym) dist) := by
    tev [l4dt, l4s, hm2, pl]
  have e2 : evalBExpr (BV.slt 32 29 (V "dist")) ⟨withMemory γ (putHdr C d h3), l4⟩ =
      .ok (BV.relation 32 .slt 29 dist) := by tev [l4s]
  cases hc2 : (BV.relation 32 .slt (BV.norm 32 DT.maxSym) dist || BV.relation 32 .slt 29 dist)
  case true =>
    refine WpD.ite_true_seq (by rw [evalOr e1 e2, hc2]) ?_
    tsteps
    exact done _ _ (by rw [model, if_pos hc2]; rfl)
  refine WpD.ite_false_seq (by rw [evalOr e1 e2, hc2]) ?_
  refine WpD.skip_seq ?_
  clear e1 e2
  have hc2' := hc2
  simp only [Bool.or_eq_false_iff] at hc2'
  obtain ⟨ca2, cb2⟩ := hc2'
  have dist29 : dist ≤ 29 := by
    refine Classical.byContradiction fun hh => ?_
    have : BV.relation 32 .slt 29 dist = true := by bv_goal
    rw [this] at cb2; exact absurd cb2 (by decide)
  clear ca2 cb2
  obtain ⟨hrd3, hrd4, db0, db13, dbs1, dbs2⟩ := dist_tables static dist0 dist29
  obtain ⟨-, -, -, sane3, -, sff3, se3, tff3, te3, apS3, apT3, apST3, -⟩ := ready_facts ready3
  rw [hdr3] at sane3 sff3 se3 tff3 te3 apS3 apT3 apST3
  obtain ⟨w0, w1, w2, w3, w4⟩ := sane3
  tcall [l4d, l4s, hrd3, hrd4]
  · exact ⟨ready3, db0, by omega⟩
  intro offs' g4 hg4
  simp only [GetbitsBase.spec, memory_withMemory, hdr3,
    (reader_putHdr (h' := h3) d0 dfit w2 (by omega) (by omega)).1, putHdr_putHdr d0 dfit] at hg4
  obtain ⟨hoffs, rfl⟩ := hg4
  rw [withMemory_withMemory]
  obtain ⟨adv4, same4, rng4⟩ := Facts.getbitsBaseM_advance (contents := C)
    (base := StaticMemory.distBase.getD dist.toNat 0) ⟨w0, w1, w2, w3, w4⟩ db0 (by omega)
  have hqN : getbitsBaseM C h3 (StaticMemory.distBits.getD dist.toNat 0)
      (StaticMemory.distBase.getD dist.toNat 0) = (offs, h4) := by
    rw [← sint32_small dist0 (by omega)]; exact hq
  rw [hqN] at hoffs adv4 same4 rng4 ⊢
  simp only at hoffs adv4 same4 rng4 ⊢
  subst offs'
  have pw2 : (2 : Int) ^ (StaticMemory.distBits.getD dist.toNat 0).toNat ≤ 8192 := by
    have : (StaticMemory.distBits.getD dist.toNat 0).toNat ≤ 13 := by omega
    generalize (StaticMemory.distBits.getD dist.toNat 0).toNat = n at this
    match n, this with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => decide
  obtain ⟨oflo, ofhi⟩ := rng4 (by omega) (by omega)
  have ofB : 1 ≤ offs ∧ offs < 32769 := by omega
  clear oflo ofhi pw2 rng4 hrd3 hrd4 db0 db13 dbs1 dbs2 hqN w0 w1 w2 w3 w4 sff3 se3 tff3 te3 apS3 apT3
    apST3 hq
  have hdr4 : hdrOf (putHdr C d h4) d = h4 := Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)
  have ready4 : DataOk (withMemory γ (putHdr C d h4)) d := by
    have := dataOk_putHdr' ready3 hdr3 adv4 same4
    rwa [putHdr_putHdr d0 dfit] at this
  obtain ⟨-, -, -, sane4, -, sff4, se4, tff4, te4, -, apT4, -, -⟩ := ready_facts ready4
  rw [hdr4] at sane4 sff4 se4 tff4 te4 apT4
  obtain ⟨x0, x1, x2, x3, x4⟩ := sane4
  clear sff4 se4 adv4 same4 x0 x1 x2
  generalize hl5 : upd l4 "offs" offs = l5
  have l5d : l5 "d" = d := by rw [← hl5]; simp [l4d]
  have l5dt : l5 "dt" = d + 313 := by rw [← hl5]; simp [l4dt]
  have l5lt : l5 "lt" = d + 8 := by rw [← hl5]; simp [l4lt]
  have l5n : l5 "length" = lv := by rw [← hl5]; simp [l4n]
  have l5o : l5 "offs" = offs := by rw [← hl5]; simp
  clear l4d l4dt l4lt l4n l4s hl4 hl5
  have so : sint32 offs = offs := sint32_small (by omega) (by omega)
  have sl : sint32 lv = lv := sint32_small (by omega) (by omega)
  by_cases hcmp : h4.dest - h4.destStart < offs
  · refine WpD.ite_true_seq (by tguard [l5d, l5o, pl]) ?_
    tsteps
    exact done _ _ (by rw [model, if_neg (by simp [hc2]), if_pos (by rw [so]; exact hcmp)]; rfl)
  refine WpD.ite_false_seq (by tguard [l5d, l5o, pl]) ?_
  refine WpD.skip_seq ?_
  by_cases hcmp2 : h4.destEnd - h4.dest < lv
  · refine WpD.ite_true_seq (by tguard [l5d, l5n, pl]) ?_
    tsteps
    exact done _ _ (by
      rw [model, if_neg (by simp [hc2]), if_neg (by rw [so]; exact hcmp), if_pos (by rw [sl]; exact hcmp2)]; rfl)
  refine WpD.ite_false_seq (by tguard [l5d, l5n, pl]) ?_
  refine WpD.skip_seq ?_
  have hstep : blockStepM LT DT d C = some (.next (putHdr (copyMatchM C h4.dest offs lv) d
      { h4 with dest := h4.dest + lv })) := by
    rw [model, if_neg (by simp [hc2]), if_neg (by rw [so]; exact hcmp), if_neg (by rw [sl]; exact hcmp2), sl]
  clear model so
  tstep
  have hcm : copyMatchM C h4.dest offs lv = copyPrefix C h4.dest offs lv.toNat := by
    unfold copyMatchM copyPrefix; rw [sl]
  clear sl
  have cpl : ∀ k, ((putHdr (copyPrefix C h4.dest offs k) d h4).length : Int) = C.length := by
    intro k; rw [putHdr_length d0 (by rw [copyPrefix_length]; exact dfit), copyPrefix_length]
  have cpl' : ∀ k, ((copyPrefix C h4.dest offs k).length : Int) = C.length := by
    intro k; rw [copyPrefix_length]
  refine WpD.while_seq (fun τ => ∃ (k : Nat) (l' : Var → Int),
      τ = ⟨withMemory γ (putHdr (copyPrefix C h4.dest offs k) d h4), l'⟩ ∧ (k : Int) ≤ lv ∧
      l' "i" = k ∧ l' "d" = d ∧ l' "lt" = d + 8 ∧ l' "dt" = d + 313 ∧ l' "length" = lv ∧
      l' "offs" = offs)
    ⟨0, _, rfl, by omega, by simp, by simp [l5d], by simp [l5lt], by simp [l5dt], by simp [l5n],
      by simp [l5o]⟩ ?_ ?_ ?_
  · rintro τ ⟨k, l', rfl, hk, hi, hd, -, -, hn, -⟩
    exact ⟨BV.relation 32 .slt k lv, by tev [hi, hn]⟩
  · rintro τ ⟨k, l', rfl, hk, hi, hd, hlt', hdt', hn, ho⟩ hb
    have more : (k : Int) < lv := by
      refine guard_true (p := (k : Int) < lv) ?_ hb
      tguard [hi, hn]
    have p1 := cpl k
    have p2 := cpl' k
    apply store_mem_seq
    · tev [hd, hi, p2]
    · tev [hd, hi, ho, p1, p2, sint32_sub_small (k := k) (offs := offs) (by omega) (by omega) (by omega) (by omega)]
    · omega
    · omega
    rw [copy_step d0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    apply lassign'
    · tev [hi]
    · refine ⟨k + 1, _, rfl, by omega, ?_, by simp [hd], by simp [hlt'], by simp [hdt'], by simp [hn],
        by simp [ho]⟩
      simp only [Lib.upd_apply, if_pos, ite_true]
      rw [bv_add]; omega
  · rintro τ ⟨k, l', rfl, hk, hi, hd, hlt', hdt', hn, ho⟩ hb
    have fin : ¬ (k : Int) < lv := by
      refine guard_false (p := (k : Int) < lv) ?_ hb
      tguard [hi, hn]
    have hkl : k = lv.toNat := by omega
    subst hkl
    have q1 := cpl lv.toNat
    have q2 := cpl' lv.toNat
    tstep [hd, hn]
    rw [← hcm]
    obtain ⟨adv', tl', td', k'⟩ := run_next readyC adv tl td kC hstep
    exact ⟨_, l', rfl, hd, hlt', hdt', adv', tl', td', k'⟩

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

theorem tinf_tinf_inflate_block_data_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.InflateBlockData.contract Tinf.Specs.library.table "tinf_inflate_block_data" := by
  exact TinfP.Code.inflateBlockData_wp
