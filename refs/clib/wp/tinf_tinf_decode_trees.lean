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

theorem dataOk_d {γ : Globals} {d : Int} (ready : DataOk γ d) :
    0 ≤ d ∧ d + 8 ≤ (memory γ).length ∧ d + Data.size ≤ γ.vars "heap_top" ∧
      γ.vars "heap_top" ≤ (memory γ).length := by
  obtain ⟨-, -, ⟨dLow, -, dHigh, heap⟩, -⟩ := ready
  have free : (0 : Int) ≤ StaticMemory.firstFree := by decide
  have dsize : Data.size = 618 := rfl
  refine ⟨by omega, by omega, dHigh, heap⟩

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

theorem setVar_vars (γ : Globals) (x : GVar) (v : Int) : (γ.setVar x v).vars = upd γ.vars x v := rfl
theorem cell_setCell_same {l : List Int} {p v : Int} (hp : 0 ≤ p) (hl : p < l.length) :
    cell (setCell l p v) p = v := by
  unfold cell setCell
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show p.toNat < l.length by omega]

theorem cell_setCell_other {l : List Int} {p v a : Int} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (ne : a ≠ p) : cell (setCell l p v) a = cell l a := by
  unfold cell setCell
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    if_neg (by omega)]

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

theorem tree_cell304 {C : List Int} {t : Int} (t0 : 0 ≤ t) (fits : t + 305 ≤ C.length) :
    cell C (t + 304) = (treeOf C t).maxSym := by
  simp only [treeOf, Huff.ofCells, slice, Tree.size, cell, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
  congr 2
  omega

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

theorem foldl_range_succ {β : Type} (f : β → Nat → β) (b : β) (k : Nat) :
    (List.range (k + 1)).foldl f b = f ((List.range k).foldl f b) k := by
  rw [List.range_succ, List.foldl_append]; rfl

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

theorem dth_err (e1 : getbitsBaseM C h0 5 257 = (hlit, h1)) (e2 : getbitsBaseM C h1 5 1 = (hdist, h2))
    (e3 : getbitsBaseM C h2 4 4 = (hclen, h3))
    (hc : (BV.relation 32 .ult 286 hlit || BV.relation 32 .ult 30 hdist) = true) :
    decodeTreesHeadM C h0 LT = some (.inl (TINF_DATA_ERROR, h3, LT)) := by
  unfold decodeTreesHeadM
  rw [e1]; dsimp only; rw [e2]; dsimp only; rw [e3]; dsimp only
  rw [if_pos hc]

theorem dth_mid (e1 : getbitsBaseM C h0 5 257 = (hlit, h1)) (e2 : getbitsBaseM C h1 5 1 = (hdist, h2))
    (e3 : getbitsBaseM C h2 4 4 = (hclen, h3))
    (hc : (BV.relation 32 .ult 286 hlit || BV.relation 32 .ult 30 hdist) = false)
    (e4 : (List.range hclen.toNat).foldl (codeLengthStepM C) (h3, List.replicate 320 0) = (h4, Ls))
    (e5 : buildTreeM LT (Ls.take 19) 19 = some (res, cl)) :
    decodeTreesHeadM C h0 LT =
      if res ≠ TINF_OK then some (.inl (res, h4, cl))
      else if BV.relation 32 .eq (BV.norm 32 cl.maxSym) (BV.norm 32 (-1)) then
        some (.inl (TINF_DATA_ERROR, h4, cl))
      else some (.inr (h4, hlit, hdist, Ls, cl)) := by
  unfold decodeTreesHeadM
  rw [e1]; dsimp only; rw [e2]; dsimp only; rw [e3]; dsimp only
  rw [if_neg (by simp [hc])]
  rw [e4]; try dsimp only
  rw [e5]

theorem dt_inl {r : Int} {h : Hdr} (hh : decodeTreesHeadM C h0 LT = some (.inl (r, h, cl))) :
    decodeTreesM C h0 LT DT = some (r, h, cl, DT) := by
  unfold decodeTreesM; rw [hh]

theorem dt_err {r : Int} {h h' : Hdr} {L : List Int}
    (hh : decodeTreesHeadM C h0 LT = some (.inr (h, hlit, hdist, L, cl)))
    (hl : lengthsLoopM C cl (BV.binaryTotal 32 .add hlit hdist) 320 0 h L = some (.error r h')) :
    decodeTreesM C h0 LT DT = some (r, h', cl, DT) := by
  unfold decodeTreesM; rw [hh]; dsimp only; rw [hl]

theorem dt_done {h h' : Hdr} {L L' : List Int}
    (hh : decodeTreesHeadM C h0 LT = some (.inr (h, hlit, hdist, L, cl)))
    (hl : lengthsLoopM C cl (BV.binaryTotal 32 .add hlit hdist) 320 0 h L = some (.done h' L')) :
    decodeTreesM C h0 LT DT = decodeTreesTailM h' hlit hdist L' cl DT := by
  unfold decodeTreesM; rw [hh]; dsimp only; rw [hl]

/-- The branch of a pass of the code length loop. -/
def lbranch (contents : List Int) (num sym : Int) (h1 : Hdr) (lengths : List Int) :
    Sum (Int × Hdr) (Int × Int × Hdr) :=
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

theorem ll_done {total num : Int} {f : Nat} {h : Hdr} {L : List Int}
    (hu : BV.relation 32 .ult num total = false) :
    lengthsLoopM C cl total (f + 1) num h L = some (.done h L) := by
  rw [lengthsLoopM, if_neg (by simp [hu])]

theorem ll_maxsym {total num sym : Int} {f : Nat} {h h1 : Hdr} {L : List Int}
    (hu : BV.relation 32 .ult num total = true) (hd : decodeSymM C h cl = some (sym, h1))
    (hm : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym = true) :
    lengthsLoopM C cl total (f + 1) num h L = some (.error TINF_DATA_ERROR h1) := by
  rw [lengthsLoopM, if_pos hu]; dsimp only; rw [hd]; dsimp only; rw [if_pos hm]

theorem ll_inl {total num sym r : Int} {f : Nat} {h h1 h2 : Hdr} {L : List Int}
    (hu : BV.relation 32 .ult num total = true) (hd : decodeSymM C h cl = some (sym, h1))
    (hm : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym = false)
    (hb : lbranch C num sym h1 L = .inl (r, h2)) :
    lengthsLoopM C cl total (f + 1) num h L = some (.error r h2) := by
  rw [lengthsLoopM, if_pos hu]; dsimp only; rw [hd]; dsimp only; rw [if_neg (by simp [hm])]
  show (match lbranch C num sym h1 L with
    | .inl (res, h2) => some (LengthsEnd.error res h2)
    | .inr (value, length, h2) =>
        if BV.relation 32 .ult (BV.binaryTotal 32 .sub total num) length then
          some (.error TINF_DATA_ERROR h2)
        else
          lengthsLoopM C cl total f (BV.binaryTotal 32 .add num length) h2
            (repeatLengthsM L num length value)) = _
  rw [hb]

theorem ll_inr {total num sym value length : Int} {f : Nat} {h h1 h2 : Hdr} {L : List Int}
    (hu : BV.relation 32 .ult num total = true) (hd : decodeSymM C h cl = some (sym, h1))
    (hm : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym = false)
    (hb : lbranch C num sym h1 L = .inr (value, length, h2)) :
    lengthsLoopM C cl total (f + 1) num h L =
      if BV.relation 32 .ult (BV.binaryTotal 32 .sub total num) length then
        some (.error TINF_DATA_ERROR h2)
      else
        lengthsLoopM C cl total f (BV.binaryTotal 32 .add num length) h2
          (repeatLengthsM L num length value) := by
  rw [lengthsLoopM, if_pos hu]; dsimp only; rw [hd]; dsimp only; rw [if_neg (by simp [hm])]
  show (match lbranch C num sym h1 L with
    | .inl (res, h2) => some (LengthsEnd.error res h2)
    | .inr (value, length, h2) =>
        if BV.relation 32 .ult (BV.binaryTotal 32 .sub total num) length then
          some (.error TINF_DATA_ERROR h2)
        else
          lengthsLoopM C cl total f (BV.binaryTotal 32 .add num length) h2
            (repeatLengthsM L num length value)) = _
  rw [hb]

end DtModel

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

theorem agree_writeBlock_both {X Y L : List Int} {b B : Int} (ag : AgreeBelow X Y B) (b0 : 0 ≤ b)
    (fx : b.toNat + L.length ≤ X.length) : AgreeBelow (writeBlock X b L) (writeBlock Y b L) B := by
  have fy : b.toNat + L.length ≤ Y.length := ag.1 ▸ fx
  refine ⟨by rw [Support.writeBlock_length b0 fx, Support.writeBlock_length b0 fy, ag.1], fun a ha => ?_⟩
  by_cases hin : b ≤ (a : Int) ∧ (a : Int) < b + L.length
  · have k : (a : Int) = b + ((a - b.toNat : Nat) : Int) := by omega
    have e1 := Support.cell_writeBlock_inside (contents := X) (cells := L) (index := a - b.toNat) b0 fx
      (by omega)
    have e2 := Support.cell_writeBlock_inside (contents := Y) (cells := L) (index := a - b.toNat) b0 fy
      (by omega)
    rw [← k] at e1 e2
    have := e1.trans e2.symm
    simpa [cell] using this
  · have e1 := Support.cell_writeBlock_outside (contents := X) (cells := L) (address := a) b0 fx
      (by omega) (by omega)
    have e2 := Support.cell_writeBlock_outside (contents := Y) (cells := L) (address := a) b0 fy
      (by omega) (by omega)
    have e3 := ag.2 a ha
    simp only [cell, Int.toNat_natCast] at e1 e2
    rw [e1, e2, e3]

theorem agree_trans {X Y Z : List Int} {B : Int} (a : AgreeBelow X Y B) (b : AgreeBelow Y Z B) :
    AgreeBelow X Z B :=
  ⟨a.1.trans b.1, fun i hi => (a.2 i hi).trans (b.2 i hi)⟩

theorem agree_mono {X Y : List Int} {B B' : Int} (a : AgreeBelow X Y B) (le : B' ≤ B) :
    AgreeBelow X Y B' :=
  ⟨a.1, fun i hi => a.2 i (by omega)⟩

theorem agree_setCell {X Y : List Int} {B p v : Int} (a : AgreeBelow X Y B) (hp : B ≤ p) (B0 : 0 ≤ B) :
    AgreeBelow (setCell X p v) Y B := by
  refine ⟨by rw [setCell_length, a.1], fun i hi => ?_⟩
  have := cell_setCell_other (l := X) (p := p) (v := v) (a := (i : Int)) (by omega) (by omega) (by omega)
  simp only [cell, Int.toNat_natCast] at this
  rw [this]; exact a.2 i hi

theorem agree_cell {X Y : List Int} {B a : Int} (ag : AgreeBelow X Y B) (a0 : 0 ≤ a) (ha : a < B) :
    cell X a = cell Y a := by
  have := ag.2 a.toNat (by omega)
  simpa [cell] using this

/-- The memory `tinf_decode_trees`' model describes below the arena. -/
def dtRef (C : List Int) (d : Int) (h : Hdr) (LT DT : Huff) : List Int :=
  putTree (putTree (putHdr C d h) (d + 8) LT) (d + 313) DT

section DtRef
variable {C : List Int} {d : Int} {h h' : Hdr} {LT DT LT' DT' : Huff}

theorem huff_len {T : Huff} (s : T.WellSized) : T.cells.length = 305 := by
  simp [Huff.cells, s.1, s.2]

theorem hdr_len (h : Hdr) : h.cells.length = 8 := rfl

theorem putHdr_len (d0 : 0 ≤ d) (fit : d + 8 ≤ C.length) : (putHdr C d h).length = C.length :=
  Support.writeBlock_length d0 (by rw [hdr_len]; omega)

theorem putTree_len {M : List Int} {t : Int} {T : Huff} (t0 : 0 ≤ t) (fit : t + 305 ≤ M.length)
    (s : T.WellSized) : (putTree M t T).length = M.length :=
  Support.writeBlock_length t0 (by rw [huff_len s]; omega)

variable (d0 : 0 ≤ d) (fit : d + 618 ≤ C.length) (sL : LT.WellSized) (sD : DT.WellSized)
include d0 fit sL sD

theorem dtRef_length : (dtRef C d h LT DT).length = C.length := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  rw [L0] at L1
  have L2 := putTree_len (M := putTree (putHdr C d h) (d + 8) LT) (t := d + 313) (by omega)
    (by omega) sD
  unfold dtRef; rw [L2, L1]

theorem dtRef_hdr : hdrOf (dtRef C d h LT DT) d = h := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  unfold dtRef hdrOf putTree
  rw [Support.slice_writeBlock_apart (by omega) (by rw [huff_len sD]; unfold putTree at L1; omega) d0
      (by unfold Disjoint; rw [huff_len sD]; unfold hdrCells; omega),
    Support.slice_writeBlock_apart (by omega) (by rw [huff_len sL, L0]; omega) d0
      (by unfold Disjoint; rw [huff_len sL]; unfold hdrCells; omega)]
  exact Support.hdrOf_putHdr d0 (by unfold hdrCells; omega)

theorem dtRef_lt : treeOf (dtRef C d h LT DT) (d + 8) = LT := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  have st : Tree.size = 305 := rfl
  unfold dtRef treeOf
  conv => lhs; arg 1; unfold putTree
  unfold putTree at L1
  rw [Support.slice_writeBlock_apart (by omega) (by rw [huff_len sD, L1]; omega) (by omega)
      (by unfold Disjoint; rw [huff_len sD, st]; omega)]
  exact Support.treeOf_putTree (by omega) (by rw [L0, st]; omega) sL

theorem dtRef_dt : treeOf (dtRef C d h LT DT) (d + 313) = DT := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  have st : Tree.size = 305 := rfl
  exact Support.treeOf_putTree (by omega) (by rw [L1, L0, st]; omega) sD

theorem dtRef_out {a : Int} (a0 : 0 ≤ a) (out : a < d ∨ d + 618 ≤ a) :
    cell (dtRef C d h LT DT) a = cell C a := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  unfold dtRef putTree
  unfold putTree at L1
  rw [Support.cell_writeBlock_outside (by omega) (by rw [huff_len sD, L1]; omega) a0
      (by rw [huff_len sD]; omega),
    Support.cell_writeBlock_outside (by omega) (by rw [huff_len sL, L0]; omega) a0
      (by rw [huff_len sL]; omega),
    putHdr, Support.cell_writeBlock_outside d0 (by rw [hdr_len]; omega) a0 (by rw [hdr_len]; omega)]

theorem dtRef_putHdr : putHdr (dtRef C d h LT DT) d h' = dtRef C d h' LT DT := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  unfold dtRef putHdr putTree
  unfold putTree putHdr at L1
  unfold putHdr at L0
  rw [Support.writeBlock_comm (by omega) d0 (by rw [huff_len sD, L1]; omega)
      (by rw [hdr_len, L1]; omega) (by unfold Disjoint; rw [huff_len sD, hdr_len]; omega)]
  rw [Support.writeBlock_comm (by omega) d0 (by rw [huff_len sL, L0]; omega)
      (by rw [hdr_len, L0]; omega) (by unfold Disjoint; rw [huff_len sL, hdr_len]; omega)]
  rw [Support.writeBlock_writeBlock d0 (by rw [hdr_len, hdr_len]) (by rw [hdr_len]; omega)]

theorem dtRef_putTree_lt (sL' : LT'.WellSized) :
    putTree (dtRef C d h LT DT) (d + 8) LT' = dtRef C d h LT' DT := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  unfold dtRef putTree
  unfold putTree at L1
  rw [Support.writeBlock_comm (by omega) (by omega) (by rw [huff_len sD, L1]; omega)
      (by rw [huff_len sL', L1]; omega) (by unfold Disjoint; rw [huff_len sD, huff_len sL']; omega)]
  rw [Support.writeBlock_writeBlock (by omega) (by rw [huff_len sL, huff_len sL'])
    (by rw [huff_len sL, L0]; omega)]

theorem dtRef_putTree_dt (sD' : DT'.WellSized) :
    putTree (dtRef C d h LT DT) (d + 313) DT' = dtRef C d h LT DT' := by
  have L0 := putHdr_len (h := h) d0 (by omega : d + 8 ≤ C.length)
  have L1 := putTree_len (M := putHdr C d h) (t := d + 8) (by omega) (by omega) sL
  unfold dtRef putTree
  unfold putTree at L1
  rw [Support.writeBlock_writeBlock (by omega) (by rw [huff_len sD, huff_len sD'])
    (by rw [huff_len sD, L1]; omega)]

end DtRef

theorem dtRef_self {C : List Int} {d : Int} (d0 : 0 ≤ d) (fit : d + 618 ≤ C.length) :
    dtRef C d (hdrOf C d) (treeOf C (d + 8)) (treeOf C (d + 313)) = C := by
  have st : Tree.size = 305 := rfl
  unfold dtRef
  rw [Support.putHdr_hdrOf d0 (by unfold hdrCells; omega),
    (Support.putTree_treeOf (by omega) (by rw [st]; omega)).1,
    (Support.putTree_treeOf (by omega) (by rw [st]; omega)).1]

/-- The invariant of the memory in `tinf_decode_trees`: below the arena (`H`), the
model's memory with the header `h` and the literal tree `LT`. -/
def DtInv (C : List Int) (d H : Int) (X : List Int) (h : Hdr) (LT : Huff) : Prop :=
  AgreeBelow X (dtRef C d h LT (treeOf C (d + 313))) H ∧ HdrAdvance (hdrOf C d) h ∧
    h.dest = (hdrOf C d).dest ∧ LT.WellSized

section DtInv
variable {C X : List Int} {d H : Int} {h h' : Hdr} {LT LT' : Huff}
variable (d0 : 0 ≤ d) (dH : d + 618 ≤ H) (HC : H ≤ C.length)
include d0 dH HC

theorem dsized : (treeOf C (d + 313)).WellSized :=
  (Support.putTree_treeOf (by omega) (by show d + 313 + 305 ≤ _; omega)).2

theorem inv_len (inv : DtInv C d H X h LT) : X.length = C.length := by
  rw [inv.1.1, dtRef_length d0 (by omega) inv.2.2.2 (dsized d0 dH HC)]

theorem inv_hdr (inv : DtInv C d H X h LT) : hdrOf X d = h := by
  rw [← dtRef_hdr (C := C) (h := h) (LT := LT) (DT := treeOf C (d + 313)) d0 (by omega) inv.2.2.2
    (dsized d0 dH HC)]
  unfold hdrOf
  rw [(Support.agreeBelow_slice inv.1 d0 (by unfold hdrCells; omega)).1]

theorem inv_lt (inv : DtInv C d H X h LT) : treeOf X (d + 8) = LT :=
  (congrArg Huff.ofCells (Support.agreeBelow_slice (base := d + 8) (length := Tree.size) inv.1 (by omega)
    (by show d + 8 + 305 ≤ H; omega)).1).trans
    (dtRef_lt (C := C) (h := h) (LT := LT) (DT := treeOf C (d + 313)) d0 (by omega) inv.2.2.2
      (dsized d0 dH HC))

theorem inv_dt (inv : DtInv C d H X h LT) : treeOf X (d + 313) = treeOf C (d + 313) :=
  (congrArg Huff.ofCells (Support.agreeBelow_slice (base := d + 313) (length := Tree.size) inv.1
    (by omega) (by show d + 313 + 305 ≤ H; omega)).1).trans
    (dtRef_dt (C := C) (h := h) (LT := LT) (DT := treeOf C (d + 313)) d0 (by omega) inv.2.2.2
      (dsized d0 dH HC))

theorem inv_out (inv : DtInv C d H X h LT) {a : Int} (a0 : 0 ≤ a) (out : a < d ∨ d + 618 ≤ a)
    (aH : a < H) : cell X a = cell C a := by
  rw [agree_cell inv.1 a0 aH, dtRef_out d0 (by omega) inv.2.2.2 (dsized d0 dH HC) a0 out]

theorem inv_putHdr (inv : DtInv C d H X h LT) (adv : HdrAdvance h h') (same : h'.dest = h.dest) :
    DtInv C d H (putHdr X d h') h' LT := by
  refine ⟨?_, hdrAdvance_trans inv.2.1 adv, same.trans inv.2.2.1, inv.2.2.2⟩
  rw [← dtRef_putHdr (h := h) d0 (by omega) inv.2.2.2 (dsized d0 dH HC)]
  exact agree_writeBlock_both inv.1 d0 (by rw [hdr_len, inv_len d0 dH HC inv]; omega)

theorem inv_setCell (inv : DtInv C d H X h LT) {p v : Int} (hp : H ≤ p) :
    DtInv C d H (setCell X p v) h LT :=
  ⟨agree_setCell inv.1 hp (by omega), inv.2⟩

theorem inv_bt {X' : List Int} {B : Int} (inv : DtInv C d H X h LT) (sT : LT'.WellSized)
    (ag : AgreeBelow X' (putTree X (d + 8) LT') B) (HB : H ≤ B) : DtInv C d H X' h LT' := by
  refine ⟨?_, inv.2.1, inv.2.2.1, sT⟩
  rw [← dtRef_putTree_lt (h := h) d0 (by omega) inv.2.2.2 (dsized d0 dH HC) sT]
  exact agree_trans (agree_mono ag HB)
    (agree_writeBlock_both inv.1 (by omega) (by rw [huff_len sT, inv_len d0 dH HC inv]; omega))

theorem inv_final {X' : List Int} {B : Int} {DT' : Huff} (inv : DtInv C d H X h LT) (sT : DT'.WellSized)
    (ag : AgreeBelow X' (putTree X (d + 313) DT') B) (HB : H ≤ B) :
    AgreeBelow X' (dtRef C d h LT DT') H := by
  rw [← dtRef_putTree_dt (h := h) d0 (by omega) inv.2.2.2 (dsized d0 dH HC) sT]
  exact agree_trans (agree_mono ag HB)
    (agree_writeBlock_both inv.1 (by omega) (by rw [huff_len sT, inv_len d0 dH HC inv]; omega))

theorem inv_arena_putHdr {a : Int} (inv : DtInv C d H X h LT) (ha : H ≤ a) :
    cell (putHdr X d h') a = cell X a :=
  cell_putHdr_out d0 (by rw [inv_len d0 dH HC inv]; omega) (by omega) (Or.inr (by omega))

theorem inv_arena_bt {X' : List Int} {B a : Int} (inv : DtInv C d H X h LT) (sT : LT'.WellSized)
    (ag : AgreeBelow X' (putTree X (d + 8) LT') B) (ha : H ≤ a) (aB : a < B) :
    cell X' a = cell X a := by
  rw [agree_cell ag (by omega) aB]
  exact Support.cell_writeBlock_outside (by omega) (by rw [huff_len sT, inv_len d0 dH HC inv]; omega)
    (by omega) (by rw [huff_len sT]; omega)

end DtInv

theorem dataOk_raise {γ : Globals} {d H' : Int} (ready : DataOk γ d) (le : γ.vars "heap_top" ≤ H')
    (le2 : H' ≤ (memory γ).length) : DataOk (γ.setVar "heap_top" H') d := by
  obtain ⟨static, cap, ⟨o1, o2, o3, o4⟩, sane, ⟨s1, s2, s3, s4⟩, ⟨t1, t2, t3, t4⟩, disj⟩ := ready
  have mv : memory (γ.setVar "heap_top" H') = memory γ := rfl
  have hv : (γ.setVar "heap_top" H').vars "heap_top" = H' := by simp [setVar_vars, Lib.upd_apply]
  have cv : (γ.setVar "heap_top" H').vars "mem_cap" = γ.vars "mem_cap" := by
    simp [setVar_vars, Lib.upd_apply]
  refine ⟨static, ?_, ⟨o1, o2, ?_, ?_⟩, sane, ⟨s1, s2, ?_, ?_⟩, ⟨t1, t2, ?_, ?_⟩, disj⟩ <;>
    simp only [mv, hv, cv] at * <;> omega

theorem inv_dataOk {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} (ready : DataOk γ d)
    (room : γ.vars "heap_top" + 320 ≤ (memory γ).length)
    (inv : DtInv (memory γ) d (γ.vars "heap_top") X h LT) :
    DataOk (withMemory (γ.setVar "heap_top" (γ.vars "heap_top" + 320)) X) d := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  apply Support.dataOk_advance (dataOk_raise ready (by omega) room)
  refine ⟨inv_len d0 dH HC inv, ?_, fun a a0 ad _ => inv_out d0 dH HC inv a0 (Or.inl ad) (by omega)⟩
  show HdrAdvance (hdrOf (memory γ) d) (hdrOf X d)
  rw [inv_hdr d0 dH HC inv]; exact inv.2.1

theorem inv_reader {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} (ready : DataOk γ d)
    (inv : DtInv (memory γ) d (γ.vars "heap_top") X h LT) :
    (∀ num base, getbitsBaseM X h num base = getbitsBaseM (memory γ) h num base) ∧
      (∀ num, getbitsM X h num = getbitsM (memory γ) h num) ∧
      (∀ t, decodeSymM X h t = decodeSymM (memory γ) h t) := by
  obtain ⟨d0, dH, HC, -, -, sff, sH, -, -, sapart, -⟩ :=
    ready_facts (γ := γ) (C := memory γ) (by rw [withMemory_self]; exact ready)
  have ffe := firstFree_eq
  obtain ⟨e1, e2, -, -, -, ⟨-, -, so, -⟩⟩ := inv.2.1
  obtain ⟨-, gb, gbb, ds⟩ := Facts.reader_local (c := X) (c' := memory γ) (h := h) so
    (fun a a1 a2 => inv_out d0 dH HC inv (by omega) (by omega) (by omega))
  exact ⟨gbb, gb, ds⟩

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- The globals of `tinf_decode_trees` once `lengths` is allocated. -/
abbrev g1 (γ : Globals) : Globals := γ.setVar "heap_top" (γ.vars "heap_top" + 320)

theorem g1_vars_cap (γ : Globals) : (g1 γ).vars "mem_cap" = γ.vars "mem_cap" := by
  simp [setVar_vars, Lib.upd_apply]

theorem g1_back (γ : Globals) (X : List Int) :
    Globals.setVar (withMemory (g1 γ) X) "heap_top" (γ.vars "heap_top") = withMemory γ X := by
  rw [withMemory_setVar, setVar_setVar_self]

section DtCalls
variable {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} {l : Var → Int} {x : Var}
  {args : List Expr} {c : Cmd} {Q : Exit → Prop}
variable (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
  (inv : DtInv (memory γ) d (γ.vars "heap_top") X h LT)
include ready room inv

theorem dt_gbb {num base : Int}
    (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d, num, base]) (n0 : 0 ≤ num) (n25 : num ≤ 25)
    (k : DtInv (memory γ) d (γ.vars "heap_top") (putHdr X d (getbitsBaseM (memory γ) h num base).2)
        (getbitsBaseM (memory γ) h num base).2 LT →
      WpD F Γ c Q ⟨withMemory (g1 γ) (putHdr X d (getbitsBaseM (memory γ) h num base).2),
        upd l x (getbitsBaseM (memory γ) h num base).1⟩) :
    WpD F Γ (.seq (.lcall x "tinf_getbits_base" args) c) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  apply lcall_seq' rfl ha rfl rfl ⟨inv_dataOk ready (by omega) inv, n0, n25⟩
  intro v g' hg'
  simp only [GetbitsBase.spec, memory_withMemory, inv_hdr d0 dH HC inv, (inv_reader ready inv).1] at hg'
  obtain ⟨rfl, rfl⟩ := hg'
  rw [withMemory_withMemory]
  obtain ⟨a1, a2, -⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (base := base) inv.2.1.2.2.2.2.2
    n0 n25
  exact k (inv_putHdr d0 dH HC inv a1 a2)

theorem dt_gb {num : Int}
    (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d, num]) (n0 : 0 ≤ num) (n25 : num ≤ 25)
    (k : DtInv (memory γ) d (γ.vars "heap_top") (putHdr X d (getbitsM (memory γ) h num).2)
        (getbitsM (memory γ) h num).2 LT →
      WpD F Γ c Q ⟨withMemory (g1 γ) (putHdr X d (getbitsM (memory γ) h num).2),
        upd l x (getbitsM (memory γ) h num).1⟩) :
    WpD F Γ (.seq (.lcall x "tinf_getbits" args) c) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  apply lcall_seq' rfl ha rfl rfl ⟨inv_dataOk ready (by omega) inv, n0, n25⟩
  intro v g' hg'
  simp only [Getbits.spec, memory_withMemory, inv_hdr d0 dH HC inv, (inv_reader ready inv).2.1] at hg'
  obtain ⟨rfl, rfl⟩ := hg'
  rw [withMemory_withMemory]
  obtain ⟨a1, a2, -⟩ := Facts.getbitsM_advance (contents := memory γ) inv.2.1.2.2.2.2.2 n0 n25
  exact k (inv_putHdr d0 dH HC inv a1 a2)

theorem dt_ds (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d, d + 8]) (dec : Decodable LT)
    (k : ∀ sym h', decodeSymM (memory γ) h LT = some (sym, h') →
      DtInv (memory γ) d (γ.vars "heap_top") (putHdr X d h') h' LT →
      WpD F Γ c Q ⟨withMemory (g1 γ) (putHdr X d h'), upd l x sym⟩) :
    WpD F Γ (.seq (.lcall x "tinf_decode_symbol" args) c) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  apply lcall_seq' rfl ha rfl rfl
  · refine ⟨inv_dataOk ready (by omega) inv, Or.inl rfl, ?_⟩
    show Decodable (treeOf X (d + 8)); rw [inv_lt d0 dH HC inv]; exact dec
  intro v g' hg'
  simp only [DecodeSymbol.spec, memory_withMemory, inv_hdr d0 dH HC inv, inv_lt d0 dH HC inv,
    (inv_reader ready inv).2.2] at hg'
  obtain ⟨h', hd, rfl⟩ := hg'
  rw [withMemory_withMemory]
  obtain ⟨a1, a2, -⟩ := Facts.decodeSymM_advance inv.2.1.2.2.2.2.2 hd
  exact k v h' hd (inv_putHdr d0 dH HC inv a1 a2)

theorem dt_bt {ln num : Int}
    (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d + 8, ln, num])
    (l0 : γ.vars "heap_top" ≤ ln) (l1 : ln + num ≤ γ.vars "heap_top" + 320) (n0 : 0 ≤ num)
    (n288 : num ≤ 288) (small : ∀ i, i < num.toNat → lenAt (slice X ln num) i ≤ 15)
    (k : ∀ r T X', buildTreeM LT (slice X ln num) num = some (r, T) →
      DtInv (memory γ) d (γ.vars "heap_top") X' h T →
      (∀ a, γ.vars "heap_top" ≤ a → a < γ.vars "heap_top" + 320 → cell X' a = cell X a) →
      WpD F Γ c Q ⟨withMemory (g1 γ) X', upd l x r⟩) :
    WpD F Γ (.seq (.lcall x "tinf_build_tree" args) c) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  obtain ⟨-, -, -, -, ff, -⟩ := ready_facts (γ := γ) (C := memory γ) (by rw [withMemory_self]; exact ready)
  have ffe := firstFree_eq
  have cap : γ.vars "mem_cap" = (memory γ).length := ready.2.1
  have ss : Data.size = 618 := rfl
  have st : Tree.size = 305 := rfl
  rw [ss] at dH
  have XL := inv_len d0 dH HC inv
  apply lcall_seq' rfl ha rfl rfl
  · simp only [BuildTree.spec, memory_withMemory, withMemory_vars, g1_vars_cap, setVar_vars,
      Lib.upd_apply, Owned, ArenaRoom, Disjoint, st, offsCells, XL, cap]
    simp only [ite_true]
    exact ⟨trivial, ⟨by omega, by omega, by omega, by omega⟩, n0, n288,
      ⟨by omega, n0, by omega, by omega⟩, Or.inl (by omega), small, rfl, by omega, by omega⟩
  intro v g' hg'
  simp only [BuildTree.spec, memory_withMemory, inv_lt d0 dH HC inv, withMemory_vars, setVar_vars,
    Lib.upd_apply] at hg'
  obtain ⟨T, X', hb, rfl, ag⟩ := hg'
  simp only [ite_true] at ag
  rw [withMemory_withMemory]
  obtain ⟨-, sT, -⟩ := Facts.buildTreeM_facts inv.2.2.2 n0 n288 small hb
  exact k v T X' hb (inv_bt d0 dH HC inv sT ag (by omega))
    (fun a a1 a2 => inv_arena_bt d0 dH HC inv sT ag a1 a2)

theorem dt_bt_dt {ln num : Int}
    (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d + 313, ln, num])
    (l0 : γ.vars "heap_top" ≤ ln) (l1 : ln + num ≤ γ.vars "heap_top" + 320) (n0 : 0 ≤ num)
    (n288 : num ≤ 288) (small : ∀ i, i < num.toNat → lenAt (slice X ln num) i ≤ 15)
    (k : ∀ r T X', buildTreeM (treeOf (memory γ) (d + 313)) (slice X ln num) num = some (r, T) →
      AgreeBelow X' (dtRef (memory γ) d h LT T) (γ.vars "heap_top") → T.WellSized →
      WpD F Γ c Q ⟨withMemory (g1 γ) X', upd l x r⟩) :
    WpD F Γ (.seq (.lcall x "tinf_build_tree" args) c) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  obtain ⟨-, -, -, -, ff, -⟩ := ready_facts (γ := γ) (C := memory γ) (by rw [withMemory_self]; exact ready)
  have ffe := firstFree_eq
  have cap : γ.vars "mem_cap" = (memory γ).length := ready.2.1
  have ss : Data.size = 618 := rfl
  have st : Tree.size = 305 := rfl
  rw [ss] at dH
  have XL := inv_len d0 dH HC inv
  apply lcall_seq' rfl ha rfl rfl
  · simp only [BuildTree.spec, memory_withMemory, withMemory_vars, g1_vars_cap, setVar_vars,
      Lib.upd_apply, Owned, ArenaRoom, Disjoint, st, offsCells, XL, cap]
    simp only [ite_true]
    exact ⟨trivial, ⟨by omega, by omega, by omega, by omega⟩, n0, n288,
      ⟨by omega, n0, by omega, by omega⟩, Or.inl (by omega), small, rfl, by omega, by omega⟩
  intro v g' hg'
  simp only [BuildTree.spec, memory_withMemory, inv_dt d0 dH HC inv, withMemory_vars, setVar_vars,
    Lib.upd_apply] at hg'
  obtain ⟨T, X', hb, rfl, ag⟩ := hg'
  simp only [ite_true] at ag
  rw [withMemory_withMemory]
  obtain ⟨-, sT, -⟩ := Facts.buildTreeM_facts (dsized d0 dH HC) n0 n288 small hb
  exact k v T X' hb (inv_final d0 dH HC inv sT ag (by omega)) sT

end DtCalls

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- The repeat codes of a pass of the code length loop. -/
def dtBranch : Cmd :=
    IF (BV.eq 32 (V "sym") 16) (
      WHEN (BV.eq 32 (V "num") 0) (
        G "heap_top" ::= V "mark" ;;
        RETURN (Expr.lit (-3))) ;;
      "sym" ::= BV.cast 8 (A "mem" (V "lengths" + BV.sub 32 (V "num") 1)) ;;
      "length" ::= CALL "tinf_getbits_base" [V "d", 2, 3]) (
      IF (BV.eq 32 (V "sym") 17) (
        "sym" ::= BV.lit 32 0 ;;
        "length" ::= CALL "tinf_getbits_base" [V "d", 3, 3]) (
        IF (BV.eq 32 (V "sym") 18) (
          "sym" ::= BV.lit 32 0 ;;
          "length" ::= CALL "tinf_getbits_base" [V "d", 7, 11]) (
          "length" ::= BV.lit 32 1)))

/-- The end of a pass: the bound and the repeat loop. -/
def dtRest : Cmd :=
    WHEN (BV.ult 32 (BV.sub 32 (BV.add 32 (V "hlit") (V "hdist")) (V "num")) (V "length")) (
      G "heap_top" ::= V "mark" ;;
      RETURN (Expr.lit (-3))) ;;
    WHILE (!? (BV.eq 32 (V "length") 0)) (
      "length" ::= BV.sub 32 (V "length") 1 ;;
      "mem"⟦V "lengths" + V "num"⟧ ::= BV.cast 8 (V "sym") ;;
      "num" ::= BV.add 32 (V "num") 1) ;;
    "length" ::= BV.sub 32 (V "length") 1

/-- The locals of `tinf_decode_trees` fixed once the header fields are read. -/
def DtLocals (l : Var → Int) (d H hlit hdist : Int) : Prop :=
  l "d" = d ∧ l "lt" = d + 8 ∧ l "dt" = d + 313 ∧ l "lengths" = H ∧ l "mark" = H ∧ l "hlit" = hlit ∧
    l "hdist" = hdist

theorem dtl_upd {l : Var → Int} {d H hlit hdist v : Int} {x : Var} (hl : DtLocals l d H hlit hdist)
    (hx : x ≠ "d" ∧ x ≠ "lt" ∧ x ≠ "dt" ∧ x ≠ "lengths" ∧ x ≠ "mark" ∧ x ≠ "hlit" ∧ x ≠ "hdist" := by
      decide) :
    DtLocals (upd l x v) d H hlit hdist := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Lib.upd_other (Ne.symm ‹_›)] <;> assumption

/-- After the branch of a pass: the value and the count of the lengths to write. -/
def DtMid (γ : Globals) (d hlit hdist : Int) (cl : Huff) (num : Nat) (sym : Int) (h1 : Hdr)
    (L : List Int) (σ : State) : Prop :=
  ∃ (v len : Int) (h2 : Hdr) (X : List Int) (l : Var → Int),
    σ = ⟨withMemory (g1 γ) X, l⟩ ∧ DtLocals l d (γ.vars "heap_top") hlit hdist ∧ l "num" = num ∧
    l "sym" = v ∧ l "length" = len ∧ lbranch (memory γ) num sym h1 L = .inr (v, len, h2) ∧
    DtInv (memory γ) d (γ.vars "heap_top") X h2 cl ∧
    (∀ j : Nat, j < num → cell X (γ.vars "heap_top" + j) = L.getD j 0) ∧
    0 ≤ v ∧ v ≤ 15 ∧ 1 ≤ len ∧ len ≤ 138

/-- The invariant of the code length loop. -/
def PassInv (γ : Globals) (d hlit hdist : Int) (cl : Huff) (h4 : Hdr) (Ls : List Int) (τ : State) :
    Prop :=
  ∃ (num : Nat) (h : Hdr) (L : List Int) (fuel : Nat) (X : List Int) (l : Var → Int),
    τ = ⟨withMemory (g1 γ) X, l⟩ ∧ DtLocals l d (γ.vars "heap_top") hlit hdist ∧ l "num" = num ∧
    lengthsLoopM (memory γ) cl (BV.binaryTotal 32 .add hlit hdist) fuel num h L =
      lengthsLoopM (memory γ) cl (BV.binaryTotal 32 .add hlit hdist) 320 0 h4 Ls ∧
    320 ≤ fuel + num ∧ (num : Int) ≤ hlit + hdist ∧ L.length = 320 ∧
    TinfP.Facts.Facts_DecodeTreesM_.Small L ∧
    DtInv (memory γ) d (γ.vars "heap_top") X h cl ∧
    ∀ j : Nat, j < num → cell X (γ.vars "heap_top" + j) = L.getD j 0

/-- What a return of `tinf_decode_trees` must establish. -/
def DtRet (γ : Globals) (d : Int) (Q : Exit → Prop) : Prop :=
  ∀ (r : Int) (h' : Hdr) (lt' dt' : Huff) (X : List Int) (l' : Var → Int),
    decodeTreesM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8)) (treeOf (memory γ) (d + 313)) =
      some (r, h', lt', dt') →
    AgreeBelow X (dtRef (memory γ) d h' lt' dt') (γ.vars "heap_top") →
    Q (.ret (some r) ⟨withMemory γ X, l'⟩)

theorem dt_leave {γ : Globals} {X : List Int} {l : Var → Int} {c : Cmd} {Q : Exit → Prop} {r : Int}
    (hm : l "mark" = γ.vars "heap_top") (hq : Q (.ret (some r) ⟨withMemory γ X, l⟩)) :
    WpD F Γ (.seq (.seq (.gassign "heap_top" (V "mark")) (.retv (Expr.lit r))) c) Q
      ⟨withMemory (g1 γ) X, l⟩ := by
  refine WpD.seq_assoc ?_
  apply gassign_seq' (v := γ.vars "heap_top") (by tev [hm])
  apply retv_seq' (v := r) (by tev [])
  rw [g1_back]; exact hq

theorem dt_gbb' {γ : Globals} {d : Int} {X : List Int} {h : Hdr} {LT : Huff} {l : Var → Int} {x : Var}
    {args : List Expr} {Q : Exit → Prop} {num base : Int}
    (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
    (inv : DtInv (memory γ) d (γ.vars "heap_top") X h LT)
    (ha : evalArgs args ⟨withMemory (g1 γ) X, l⟩ = .ok [d, num, base]) (n0 : 0 ≤ num) (n25 : num ≤ 25)
    (k : DtInv (memory γ) d (γ.vars "heap_top") (putHdr X d (getbitsBaseM (memory γ) h num base).2)
        (getbitsBaseM (memory γ) h num base).2 LT →
      Q (.ok ⟨withMemory (g1 γ) (putHdr X d (getbitsBaseM (memory γ) h num base).2),
        upd l x (getbitsBaseM (memory γ) h num base).1⟩)) :
    WpD F Γ (.lcall x "tinf_getbits_base" args) Q ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  apply lcall' rfl ha rfl rfl ⟨inv_dataOk ready (by omega) inv, n0, n25⟩
  intro v g' hg'
  simp only [GetbitsBase.spec, memory_withMemory, inv_hdr d0 dH HC inv, (inv_reader ready inv).1] at hg'
  obtain ⟨rfl, rfl⟩ := hg'
  rw [withMemory_withMemory]
  obtain ⟨a1, a2, -⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (base := base) inv.2.1.2.2.2.2.2
    n0 n25
  exact k (inv_putHdr d0 dH HC inv a1 a2)

theorem dt_branch {γ : Globals} {d hlit hdist sym : Int} {cl : Huff} {X L : List Int} {h1 : Hdr}
    {num : Nat} {l : Var → Int} {Q : Exit → Prop}
    (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
    (inv : DtInv (memory γ) d (γ.vars "heap_top") X h1 cl) (hl : DtLocals l d (γ.vars "heap_top") hlit hdist)
    (hn : l "num" = num) (hs : l "sym" = sym) (sym0 : 0 ≤ sym) (sym1 : sym < 65536)
    (m0 : 0 ≤ BV.norm 32 cl.maxSym) (m1 : BV.norm 32 cl.maxSym ≤ 18)
    (hms : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym = false) (n320 : num < 320)
    (harena : ∀ j : Nat, j < num → cell X (γ.vars "heap_top" + j) = L.getD j 0)
    (hsmall : TinfP.Facts.Facts_DecodeTreesM_.Small L)
    (hret : ∀ (X' : List Int) (l' : Var → Int), lbranch (memory γ) num sym h1 L = .inl (TINF_DATA_ERROR, h1) →
      DtInv (memory γ) d (γ.vars "heap_top") X' h1 cl → Q (.ret (some (-3)) ⟨withMemory γ X', l'⟩)) :
    WpD F Γ dtBranch (onOk (DtMid γ d hlit hdist cl num sym h1 L) Q) ⟨withMemory (g1 γ) X, l⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  obtain ⟨ld, llt, ldt, lln, lm, lhl, lhd⟩ := id hl
  have s18 : sym ≤ 18 := by
    generalize BV.norm 32 cl.maxSym = ms at hms m0 m1
    refine Classical.byContradiction fun hc => ?_
    have : BV.relation 32 .slt ms sym = true := by bv_goal
    rw [this] at hms; exact absurd hms (by decide)
  have sane := inv.2.1.2.2.2.2.2
  unfold dtBranch
  cases e16 : BV.relation 32 .eq sym 16
  · have n16 : sym ≠ 16 := fun e => by subst e; exact absurd e16 (by decide)
    refine WpD.ite_false (by tev [hs, e16]) ?_
    cases e17 : BV.relation 32 .eq sym 17
    · have n17 : sym ≠ 17 := fun e => by subst e; exact absurd e17 (by decide)
      refine WpD.ite_false (by tev [hs, e17]) ?_
      cases e18 : BV.relation 32 .eq sym 18
      · have n18 : sym ≠ 18 := fun e => by subst e; exact absurd e18 (by decide)
        refine WpD.ite_false (by tev [hs, e18]) ?_
        apply lassign' (v := 1) (by tev [])
        refine ⟨sym, 1, h1, X, _, rfl, dtl_upd hl, by simp [Lib.upd_apply, hn],
          by simp [Lib.upd_apply, hs], by simp [Lib.upd_apply], ?_, inv, harena, sym0, by omega,
          by omega, by omega⟩
        unfold lbranch; simp only [e16, e17, e18, Bool.false_eq_true, ite_false]
      · refine WpD.ite_true (by tev [hs, e18]) ?_
        apply lassign_seq' (v := 0) (by tev [])
        apply dt_gbb' ready room inv (by tev [ld]) (by decide) (by decide)
        intro inv2
        obtain ⟨-, -, rng⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (base := 11) (num := 7)
          sane (by decide) (by decide)
        have rng' := rng (by decide) (by decide)
        simp only [show (7 : Int).toNat = 7 from rfl] at rng'
        refine ⟨0, (getbitsBaseM (memory γ) h1 7 11).1, (getbitsBaseM (memory γ) h1 7 11).2, _, _, rfl, dtl_upd (dtl_upd hl), by simp [Lib.upd_apply, hn],
          by simp [Lib.upd_apply], by simp [Lib.upd_apply], ?_, inv2,
          fun j hj => by rw [inv_arena_putHdr d0 dH HC inv (by omega)]; exact harena j hj,
          Int.le_refl _, by omega, by omega, by omega⟩
        unfold lbranch; simp only [e16, e17, e18, Bool.false_eq_true, ite_false, ite_true]
    · refine WpD.ite_true (by tev [hs, e17]) ?_
      apply lassign_seq' (v := 0) (by tev [])
      apply dt_gbb' ready room inv (by tev [ld]) (by decide) (by decide)
      intro inv2
      obtain ⟨-, -, rng⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (base := 3) (num := 3)
        sane (by decide) (by decide)
      have rng' := rng (by decide) (by decide)
      simp only [show (3 : Int).toNat = 3 from rfl] at rng'
      refine ⟨0, (getbitsBaseM (memory γ) h1 3 3).1, (getbitsBaseM (memory γ) h1 3 3).2, _, _, rfl, dtl_upd (dtl_upd hl), by simp [Lib.upd_apply, hn],
        by simp [Lib.upd_apply], by simp [Lib.upd_apply], ?_, inv2,
        fun j hj => by rw [inv_arena_putHdr d0 dH HC inv (by omega)]; exact harena j hj,
        Int.le_refl _, by omega, by omega, by omega⟩
      unfold lbranch; simp only [e16, e17, Bool.false_eq_true, ite_false, ite_true]
  · have y16 : sym = 16 := by
      refine Classical.byContradiction fun hc => ?_
      have : BV.relation 32 .eq sym 16 = false := by bv_goal
      rw [this] at e16; exact absurd e16 (by decide)
    refine WpD.ite_true (by tev [hs, e16]) ?_
    cases hz : BV.relation 32 .eq (num : Int) 0
    · have n1 : 1 ≤ num := by
        refine Classical.byContradiction fun hc => ?_
        have : BV.relation 32 .eq (num : Int) 0 = true := by bv_goal
        rw [this] at hz; exact absurd hz (by decide)
      refine WpD.ite_false_seq (by tev [hn, hz]) ?_
      refine WpD.skip_seq ?_
      have hsub : BV.binaryTotal 32 .sub (num : Int) 1 = ((num - 1 : Nat) : Int) := by
        rw [bv_sub]; omega
      have hrd : cell X (γ.vars "heap_top" + ((num - 1 : Nat) : Int)) = L.getD (num - 1) 0 :=
        harena _ (by omega)
      have hlen8 : BV.norm 8 (L.getD (num - 1) 0) = lenAt L (num - 1) := rfl
      have XL := inv_len d0 dH HC inv
      apply lassign_seq' (by tev [lln, hn, hsub, hrd, hlen8])
      apply dt_gbb' ready room inv (by tev [ld]) (by decide) (by decide)
      intro inv2
      obtain ⟨-, -, rng⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (base := 3) (num := 2)
        sane (by decide) (by decide)
      have rng' := rng (by decide) (by decide)
      simp only [show (2 : Int).toNat = 2 from rfl] at rng'
      have lsm := TinfP.Facts.Facts_DecodeTreesM_.lenAt_small hsmall (num - 1)
      refine ⟨lenAt L (num - 1), (getbitsBaseM (memory γ) h1 2 3).1, (getbitsBaseM (memory γ) h1 2 3).2,
        _, _, rfl, dtl_upd (dtl_upd hl), by simp [Lib.upd_apply, hn],
        by simp [Lib.upd_apply], by simp [Lib.upd_apply], ?_, inv2,
        fun j hj => by rw [inv_arena_putHdr d0 dH HC inv (by omega)]; exact harena j hj,
        lsm.1, lsm.2, by omega, by omega⟩
      unfold lbranch; simp only [e16, hz, Bool.false_eq_true, ite_false, ite_true, hsub,
        Int.toNat_natCast]
    · refine WpD.ite_true_seq (by tev [hn, hz]) ?_
      apply dt_leave lm
      exact hret _ _ (by unfold lbranch; simp only [e16, hz, ite_true]) inv

theorem set_getD' (A : List Int) (p : Nat) (w : Int) (i : Nat) (hp : p < A.length) :
    (A.set p w).getD i 0 = if p = i then w else A.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : p = i
  · subst e; simp [hp]
  · rw [if_neg e, if_neg e, List.getD_eq_getElem?_getD]

theorem rep_fold (L : List Int) (b : Nat) (w : Int) : ∀ n : Nat, b + n ≤ L.length →
    ((List.range n).foldl (fun acc j => acc.set (b + j) w) L).length = L.length ∧
    ∀ i : Nat, ((List.range n).foldl (fun acc j => acc.set (b + j) w) L).getD i 0 =
      if b ≤ i ∧ i < b + n then w else L.getD i 0 := by
  intro n
  induction n with
  | zero => intro _; refine ⟨rfl, fun i => ?_⟩; simp; intro h1 h2; omega
  | succ n ih =>
    intro hf
    obtain ⟨hl, hv⟩ := ih (by omega)
    rw [foldl_range_succ]
    refine ⟨by rw [List.length_set, hl], fun i => ?_⟩
    rw [set_getD' _ _ _ _ (by rw [hl]; omega), hv i]
    by_cases e : b + n = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e]
      by_cases c : b ≤ i ∧ i < b + n
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]

theorem rep_getD (L : List Int) (num : Nat) (len v : Int) (fit : num + len.toNat ≤ L.length) :
    (repeatLengthsM L num len v).length = L.length ∧
    ∀ i : Nat, (repeatLengthsM L num len v).getD i 0 =
      if num ≤ i ∧ i < num + len.toNat then BV.norm 8 v else L.getD i 0 := by
  unfold repeatLengthsM; simp only [Int.toNat_natCast]; exact rep_fold L num _ _ fit

theorem dt_rest {γ : Globals} {d hlit hdist sym : Int} {cl : Huff} {L Ls : List Int} {h h1 h4 : Hdr}
    {num f : Nat} {Q : Exit → Prop} {σ : State}
    (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
    (hhead : decodeTreesHeadM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8)) =
      some (.inr (h4, hlit, hdist, Ls, cl)))
    (hQ : DtRet γ d Q) (b1 : 257 ≤ hlit) (b2 : hlit ≤ 286) (b3 : 1 ≤ hdist) (b4 : hdist ≤ 30)
    (hmid : DtMid γ d hlit hdist cl num sym h1 L σ)
    (heq : lengthsLoopM (memory γ) cl (BV.binaryTotal 32 .add hlit hdist) (f + 1) num h L =
      lengthsLoopM (memory γ) cl (BV.binaryTotal 32 .add hlit hdist) 320 0 h4 Ls)
    (hu : BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist) = true)
    (hds : decodeSymM (memory γ) h cl = some (sym, h1))
    (hms : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym = false)
    (hfuel : 320 ≤ f + 1 + num) (hnt : (num : Int) < hlit + hdist) (hLl : L.length = 320)
    (hsmall : TinfP.Facts.Facts_DecodeTreesM_.Small L) :
    WpD F Γ dtRest (onOk (PassInv γ d hlit hdist cl h4 Ls) Q) σ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  obtain ⟨v, len, h2, X2, l, rfl, hl, hn, hs, hlen, hbr, inv2, harena, v0, v15, len1, len138⟩ := hmid
  obtain ⟨ld, llt, ldt, lln, lm, lhl, lhd⟩ := id hl
  have hstep := ll_inr (f := f) (total := BV.binaryTotal 32 .add hlit hdist) hu hds hms hbr
  have hsubv : BV.binaryTotal 32 .sub (BV.binaryTotal 32 .add hlit hdist) (num : Int) =
      hlit + hdist - num := by rw [bv_sub, bv_add]; omega
  rw [hsubv] at hstep
  unfold dtRest
  cases hbd : BV.relation 32 .ult (hlit + hdist - num) len
  · refine WpD.ite_false_seq (by tev [lhl, lhd, hn, hlen, hsubv, hbd]) ?_
    refine WpD.skip_seq ?_
    have lenle : len ≤ hlit + hdist - num := by
      refine Classical.byContradiction fun hc => ?_
      have : BV.relation 32 .ult (hlit + hdist - num) len = true := by bv_goal
      rw [this] at hbd; exact absurd hbd (by decide)
    rw [if_neg (by simp [hbd])] at hstep
    obtain ⟨rl, rv⟩ := rep_getD L num len v (by omega)
    refine WpD.while_seq (fun τ => ∃ (j : Nat) (l' : Var → Int) (Xj : List Int),
        τ = ⟨withMemory (g1 γ) Xj, l'⟩ ∧ DtLocals l' d (γ.vars "heap_top") hlit hdist ∧
        l' "sym" = v ∧ l' "length" = len - j ∧ l' "num" = num + j ∧ (j : Int) ≤ len ∧
        DtInv (memory γ) d (γ.vars "heap_top") Xj h2 cl ∧
        ∀ i : Nat, i < num + j → cell Xj (γ.vars "heap_top" + i) = (repeatLengthsM L num len v).getD i 0)
      ⟨0, l, X2, rfl, hl, hs, by simp [hlen], by simp [hn], by omega, inv2, fun i hi => by
        rw [rv, if_neg (by omega)]; exact harena i (by omega)⟩ ?_ ?_ ?_
    · rintro τ ⟨j, l', Xj, rfl, -, -, hlen', -⟩
      exact ⟨!BV.relation 32 .eq (len - j) 0, by tev [hlen']; simp⟩
    · rintro τ ⟨j, l', Xj, rfl, hl', hs', hlen', hn', hj, invj, cj⟩ hb
      have more : (j : Int) < len := by
        refine Classical.byContradiction fun hc => ?_
        have e : BV.relation 32 .eq (len - j) 0 = true := by bv_goal
        have : evalBExpr (!? (BV.eq 32 (V "length") 0)) ⟨withMemory (g1 γ) Xj, l'⟩ = .ok false := by
          tev [hlen', e]
        rw [this] at hb; simp at hb
      obtain ⟨-, -, -, lln', -⟩ := id hl'
      have XL := inv_len d0 dH HC invj
      apply lassign_seq' (by tev [hlen'])
      apply store_mem_seq (i := γ.vars "heap_top" + ((num + j : Nat) : Int)) (v := BV.norm 8 v)
      · tev [lln', hn']
      · tev [hs']
      · omega
      · omega
      apply lassign' (by tev [hn'])
      refine ⟨j + 1, _, _, rfl, dtl_upd (dtl_upd hl'), by simp [Lib.upd_apply, hs'], ?_, ?_, by omega,
        inv_setCell d0 dH HC invj (by omega), fun i hi => ?_⟩
      · simp only [Lib.upd_apply]; simp; rw [bv_sub]; omega
      · simp only [Lib.upd_apply]; simp; rw [bv_add]; omega
      · by_cases e : i = num + j
        · subst e
          rw [cell_setCell_same (by omega) (by omega), rv, if_pos (by omega)]
        · rw [cell_setCell_other (by omega) (by omega) (by omega)]; exact cj i (by omega)
    · rintro τ ⟨j, l', Xj, rfl, hl', hs', hlen', hn', hj, invj, cj⟩ hb
      have fin : (j : Int) = len := by
        refine Classical.byContradiction fun hc => ?_
        have e : BV.relation 32 .eq (len - j) 0 = false := by bv_goal
        have : evalBExpr (!? (BV.eq 32 (V "length") 0)) ⟨withMemory (g1 γ) Xj, l'⟩ = .ok true := by
          tev [hlen', e]
        rw [this] at hb; simp at hb
      apply lassign' (by tev [hlen'])
      have hadd : BV.binaryTotal 32 .add (num : Int) len = ((num + j : Nat) : Int) := by
        rw [bv_add]; omega
      rw [hadd] at hstep
      refine ⟨num + j, h2, repeatLengthsM L num len v, f, Xj, _, rfl, dtl_upd hl',
        by simp [Lib.upd_apply, hn'], heq ▸ hstep.symm ▸ rfl, by omega, by omega, by rw [rl, hLl],
        TinfP.Facts.Facts_DecodeTreesM_.repeatLengthsM_small hsmall _ _ _ v0 v15, invj, cj⟩
  · refine WpD.ite_true_seq (by tev [lhl, lhd, hn, hlen, hsubv, hbd]) ?_
    rw [if_pos hbd] at hstep
    apply dt_leave lm
    exact hQ _ _ _ _ _ _ (dt_err hhead (heq ▸ hstep)) inv2.1

/-- A pass of the code length loop. -/
def dtPass : Cmd :=
    "sym" ::= CALL "tinf_decode_symbol" [V "d", V "lt"] ;;
    WHEN (BV.slt 32 (BV.cast 32 (A "mem" (V "lt" + 304))) (V "sym")) (
      G "heap_top" ::= V "mark" ;;
      RETURN (Expr.lit (-3))) ;;
    dtBranch ;;
    dtRest

theorem dt_pass {γ : Globals} {d hlit hdist : Int} {cl : Huff} {Ls : List Int} {h4 : Hdr}
    {Q : Exit → Prop} {τ : State}
    (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
    (hhead : decodeTreesHeadM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8)) =
      some (.inr (h4, hlit, hdist, Ls, cl)))
    (hQ : DtRet γ d Q) (b1 : 257 ≤ hlit) (b2 : hlit ≤ 286) (b3 : 1 ≤ hdist) (b4 : hdist ≤ 30)
    (dec : Decodable cl) (m0 : 0 ≤ BV.norm 32 cl.maxSym) (m1 : BV.norm 32 cl.maxSym ≤ 18)
    (hI : PassInv γ d hlit hdist cl h4 Ls τ)
    (hb : evalBExpr (BV.ult 32 (V "num") (BV.add 32 (V "hlit") (V "hdist"))) τ = .ok true) :
    WpD F Γ dtPass (onOk (PassInv γ d hlit hdist cl h4 Ls) Q) τ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  obtain ⟨num, h, L, fuel, X, l, rfl, hl, hn, heq, hfuel, hnt, hLl, hsmall, inv, harena⟩ := hI
  obtain ⟨ld, llt, ldt, lln, lm, lhl, lhd⟩ := id hl
  have hu : BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist) = true := by
    have e : evalBExpr (BV.ult 32 (V "num") (BV.add 32 (V "hlit") (V "hdist")))
        ⟨withMemory (g1 γ) X, l⟩ = .ok (BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist)) := by
      tev [hn, lhl, lhd]
    rw [e] at hb; simpa using hb
  have hnt' : (num : Int) < hlit + hdist := by
    refine Classical.byContradiction fun hc => ?_
    have : BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist) = false := by bv_goal
    rw [this] at hu; exact absurd hu (by decide)
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have sane := inv.2.1.2.2.2.2.2
  unfold dtPass
  apply dt_ds ready room inv (by tev [ld, llt]) dec
  intro sym h1 hds inv1
  obtain ⟨-, -, sym0, sym1⟩ := Facts.decodeSymM_advance sane hds
  have hmax : cell (putHdr X d h1) (d + 8 + 304) = cl.maxSym := by
    rw [tree_cell304 (by omega) (by rw [inv_len d0 dH HC inv1]; omega), inv_lt d0 dH HC inv1]
  have XL1 := inv_len d0 dH HC inv1
  cases hms : BV.relation 32 .slt (BV.norm 32 cl.maxSym) sym
  · refine WpD.ite_false_seq (by tev [llt, hmax, hms, XL1]) ?_
    refine WpD.skip_seq ?_
    refine WpD.seq_wp (WpD.conseq (dt_branch ready room inv1 (dtl_upd hl) (by simp [Lib.upd_apply, hn])
      (by simp [Lib.upd_apply]) sym0 sym1 m0 m1 hms (by omega)
      (fun j hj => by rw [inv_arena_putHdr d0 dH HC inv (by omega)]; exact harena j hj) hsmall
      (fun X' l' hb' inv' => hQ _ _ _ _ _ _ (dt_err hhead (heq ▸ ll_inl hu hds hms hb')) inv'.1)) ?_)
    intro e he
    cases e with
    | ok σ => exact dt_rest ready room hhead hQ b1 b2 b3 b4 he heq hu hds hms (by omega) hnt' hLl hsmall
    | ret mv σ => exact he
  · refine WpD.ite_true_seq (by tev [llt, hmax, hms, XL1]) ?_
    apply dt_leave (by simp [Lib.upd_apply, lm])
    exact hQ _ _ _ _ _ _ (dt_err hhead (heq ▸ ll_maxsym hu hds hms)) inv1.1

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

/-- What follows the code length loop. -/
def dtTail : Cmd :=
  WHEN (BV.eq 32 (BV.cast 8 (A "mem" (V "lengths" + 256))) 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (Expr.lit (-3))) ;;
  "res" ::= CALL "tinf_build_tree" [V "lt", V "lengths", V "hlit"] ;;
  WHEN (V "res" !=? 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (V "res")) ;;
  "res" ::= CALL "tinf_build_tree" [V "dt", V "lengths" + V "hlit", V "hdist"] ;;
  WHEN (V "res" !=? 0) (
    G "heap_top" ::= V "mark" ;;
    RETURN (V "res")) ;;
  G "heap_top" ::= V "mark" ;;
  RETURN 0

theorem slice_cells {X L : List Int} {b : Int} {n : Nat}
    (hc : ∀ j : Nat, j < n → cell X (b + j) = L.getD j 0) (b0 : 0 ≤ b) (fit : b + n ≤ X.length)
    (hn : n ≤ L.length) : slice X b n = L.take n := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro i h1 h2
    have hi : i < n := by simp [slice] at h1; omega
    have := hc i hi
    unfold cell at this
    simp only [slice, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [← this]; congr 1; omega

theorem dt_leave_v {γ : Globals} {X : List Int} {l : Var → Int} {c : Cmd} {Q : Exit → Prop} {r : Int}
    (hm : l "mark" = γ.vars "heap_top") (hr : l "res" = r) (hq : Q (.ret (some r) ⟨withMemory γ X, l⟩)) :
    WpD F Γ (.seq (.seq (.gassign "heap_top" (V "mark")) (.retv (V "res"))) c) Q
      ⟨withMemory (g1 γ) X, l⟩ := by
  refine WpD.seq_assoc ?_
  apply gassign_seq' (v := γ.vars "heap_top") (by tev [hm])
  apply retv_seq' (v := r) (by tev [hr])
  rw [g1_back]; exact hq

theorem dt_tail {γ : Globals} {d hlit hdist : Int} {cl : Huff} {Ls : List Int} {h4 : Hdr}
    {Q : Exit → Prop} {τ : State}
    (ready : DataOk γ d) (room : γ.vars "heap_top" + 336 ≤ (memory γ).length)
    (hhead : decodeTreesHeadM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8)) =
      some (.inr (h4, hlit, hdist, Ls, cl)))
    (hQ : DtRet γ d Q) (b1 : 257 ≤ hlit) (b2 : hlit ≤ 286) (b3 : 1 ≤ hdist) (b4 : hdist ≤ 30)
    (hI : PassInv γ d hlit hdist cl h4 Ls τ)
    (hb : evalBExpr (BV.ult 32 (V "num") (BV.add 32 (V "hlit") (V "hdist"))) τ = .ok false) :
    WpD F Γ dtTail Q τ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  obtain ⟨num, h, L, fuel, X, l, rfl, hl, hn, heq, hfuel, hnt, hLl, hsmall, inv, harena⟩ := hI
  obtain ⟨ld, llt, ldt, lln, lm, lhl, lhd⟩ := id hl
  have hu : BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist) = false := by
    have e : evalBExpr (BV.ult 32 (V "num") (BV.add 32 (V "hlit") (V "hdist")))
        ⟨withMemory (g1 γ) X, l⟩ = .ok (BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist)) := by
      tev [hn, lhl, lhd]
    rw [e] at hb; simpa using hb
  have hnum : (num : Int) = hlit + hdist := by
    refine Classical.byContradiction fun hc => ?_
    have : BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist) = true := by bv_goal
    rw [this] at hu; exact absurd hu (by decide)
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hmain : decodeTreesM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8))
      (treeOf (memory γ) (d + 313)) = decodeTreesTailM h hlit hdist L cl (treeOf (memory γ) (d + 313)) :=
    dt_done hhead (heq ▸ ll_done hu)
  have XL := inv_len d0 dH HC inv
  have h256 : cell X (γ.vars "heap_top" + 256) = L.getD 256 0 := harena 256 (by omega)
  have hlen8 : BV.norm 8 (L.getD 256 0) = lenAt L 256 := rfl
  unfold dtTail
  cases hz : BV.relation 32 .eq (lenAt L 256) 0
  · refine WpD.ite_false_seq (by tev [lln, h256, hlen8, hz, XL]) ?_
    refine WpD.skip_seq ?_
    have hlitN : hlit = ((hlit.toNat : Nat) : Int) := by omega
    have sl1 : slice X (γ.vars "heap_top") hlit = L.take hlit.toNat := by
      rw [hlitN]; exact slice_cells (fun j hj => harena j (by omega)) (by omega) (by omega) (by omega)
    have small1 : ∀ i, i < hlit.toNat → lenAt (slice X (γ.vars "heap_top") hlit) i ≤ 15 := by
      intro i hi; rw [sl1]
      exact (TinfP.Facts.Facts_DecodeTreesM_.lenAt_small
        (TinfP.Facts.Facts_DecodeTreesM_.small_take hsmall _) i).2
    apply dt_bt ready room inv (by tev [llt, lln, lhl]) (Int.le_refl _) (by omega) (by omega) (by omega)
      small1
    intro r T X' hbt inv' har'
    rw [sl1] at hbt
    obtain ⟨hr01, -⟩ := Facts.buildTreeM_facts inv.2.2.2 (by omega) (by omega)
      (fun i hi => by rw [← sl1]; exact small1 i hi) hbt
    by_cases hr : r = 0
    · subst hr
      refine WpD.ite_false_seq (by tev [Lib.upd_apply]) ?_
      refine WpD.skip_seq ?_
      have hdistN : hdist = ((hdist.toNat : Nat) : Int) := by omega
      have sl2 : slice X' (γ.vars "heap_top" + hlit) hdist = (L.drop hlit.toNat).take hdist.toNat := by
        rw [hdistN]
        refine slice_cells (fun j hj => ?_) (by omega)
          (by rw [inv_len d0 dH HC inv']; omega) (by simp; omega)
        rw [show γ.vars "heap_top" + hlit + ((j : Nat) : Int) = γ.vars "heap_top" + ((hlit.toNat + j : Nat) : Int)
          by omega, har' _ (by omega) (by omega), harena _ (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have small2 : ∀ i, i < hdist.toNat → lenAt (slice X' (γ.vars "heap_top" + hlit) hdist) i ≤ 15 := by
        intro i hi; rw [sl2]
        exact (TinfP.Facts.Facts_DecodeTreesM_.lenAt_small
          (TinfP.Facts.Facts_DecodeTreesM_.small_take (TinfP.Facts.Facts_DecodeTreesM_.small_drop hsmall _) _)
          i).2
      apply dt_bt_dt ready room inv' (by tev [ldt, lln, lhl, lhd, Lib.upd_apply]) (by omega) (by omega)
        (by omega) (by omega) small2
      intro r2 T2 X'' hbt2 ag2 sT2
      rw [sl2] at hbt2
      have hfin : decodeTreesM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8))
          (treeOf (memory γ) (d + 313)) = some (r2, h, T, T2) := by
        rw [hmain]; unfold decodeTreesTailM
        rw [if_neg (by simp [hz]), hbt]; dsimp only
        rw [if_neg (by decide)]; try dsimp only
        rw [hbt2]
      by_cases hr2 : r2 = 0
      · subst hr2
        refine WpD.ite_false_seq (by tev [Lib.upd_apply]) ?_
        refine WpD.skip_seq ?_
        apply gassign_seq' (v := γ.vars "heap_top") (by tev [lm, Lib.upd_apply])
        apply retv' (v := 0) (by tev [])
        rw [g1_back]; exact hQ _ _ _ _ _ _ hfin ag2
      · refine WpD.ite_true_seq (by tev []; simp [hr2]) ?_
        apply dt_leave_v (r := r2) (by simp [Lib.upd_apply, lm]) (by simp [Lib.upd_apply])
        exact hQ _ _ _ _ _ _ hfin ag2
    · refine WpD.ite_true_seq (by tev []; simp [hr]) ?_
      apply dt_leave_v (r := r) (by simp [Lib.upd_apply, lm]) (by simp [Lib.upd_apply])
      refine hQ _ _ _ _ _ _ ?_ inv'.1
      rw [hmain]; unfold decodeTreesTailM
      rw [if_neg (by simp [hz]), hbt]; dsimp only
      rw [if_pos (by simpa [TINF_OK] using hr)]
  · refine WpD.ite_true_seq (by tev [lln, h256, hlen8, hz, XL]) ?_
    apply dt_leave lm
    refine hQ _ _ _ _ _ _ ?_ inv.1
    rw [hmain]; unfold decodeTreesTailM; rw [if_pos hz]; rfl

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

set_option maxRecDepth 100000 in
theorem clc_facts : ∀ k : Fin 19, StaticMemory.image.getD (1 + k.val) 0 = StaticMemory.clcidx.getD k.val 0 ∧
    0 ≤ StaticMemory.clcidx.getD k.val 0 ∧ StaticMemory.clcidx.getD k.val 0 < 19 ∧
    1 + k.val < StaticMemory.image.length := by
  decide

theorem dt_main {γ : Globals} {d : Int} {Q : Exit → Prop} (ready : DataOk γ d)
    (room : γ.vars "heap_top" + 336 ≤ (memory γ).length) (hQ : DtRet γ d Q) :
    WpD F Γ tinf_decode_treesBody Q ⟨γ, assignParams ["d", "lt", "dt"] [d, d + 8, d + 313]⟩ := by
  obtain ⟨d0, -, dH, HC⟩ := dataOk_d ready
  have ss : Data.size = 618 := rfl
  rw [ss] at dH
  obtain ⟨-, -, -, sane0, ff, -, -, -, -, -, -, -, static⟩ :=
    ready_facts (γ := γ) (C := memory γ) (by rw [withMemory_self]; exact ready)
  have ffe := firstFree_eq
  have cap : γ.vars "mem_cap" = (memory γ).length := ready.2.1
  have st : Tree.size = 305 := rfl
  have sized0 : (treeOf (memory γ) (d + 8)).WellSized :=
    (Support.putTree_treeOf (by omega) (by rw [st]; omega)).2
  have inv0 : DtInv (memory γ) d (γ.vars "heap_top") (memory γ) (hdrOf (memory γ) d)
      (treeOf (memory γ) (d + 8)) :=
    ⟨by rw [dtRef_self d0 (by omega)]; exact ⟨rfl, fun _ _ => rfl⟩,
      ⟨rfl, Int.le_refl _, rfl, rfl, Int.le_refl _, sane0⟩, rfl, sized0⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (upd (fun _ => (0 : Int)) ("dt" : Var) (d + 313)) ("lt" : Var) (d + 8))
    ("d" : Var) d = l0
  have l0d : l0 "d" = d := by rw [← hl0]; rfl
  have l0lt : l0 "lt" = d + 8 := by rw [← hl0]; rfl
  have l0dt : l0 "dt" = d + 313 := by rw [← hl0]; rfl
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ (memory γ), l0⟩ by rw [withMemory_self]]
  unfold tinf_decode_treesBody
  tstep [withMemory_vars]
  tcall
  · trivial
  intro ov g1' hg1
  simp only [ArenaAlloc.spec, withMemory_vars, cap] at hg1
  rw [if_neg (by omega)] at hg1
  obtain ⟨hov, rfl⟩ := hg1
  subst ov
  rw [withMemory_setVar]
  generalize hl1 : upd (upd l0 "mark" (γ.vars "heap_top")) "lengths" (γ.vars "heap_top") = l1
  have l1m : l1 "mark" = γ.vars "heap_top" := by rw [← hl1]; simp [Lib.upd_apply]
  have l1l : l1 "lengths" = γ.vars "heap_top" := by rw [← hl1]; simp [Lib.upd_apply]
  have l1d : l1 "d" = d := by rw [← hl1]; simp [Lib.upd_apply, l0d]
  have l1lt : l1 "lt" = d + 8 := by rw [← hl1]; simp [Lib.upd_apply, l0lt]
  have l1dt : l1 "dt" = d + 313 := by rw [← hl1]; simp [Lib.upd_apply, l0dt]
  clear hl1 hl0 l0d l0lt l0dt
  refine WpD.ite_false_seq (by tguard [l1l]) ?_
  refine WpD.skip_seq ?_
  -- the three header fields
  obtain ⟨a1, -, r1⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (h := hdrOf (memory γ) d) (num := 5)
    (base := 257) sane0 (by decide) (by decide)
  have r1' := r1 (by decide) (by decide)
  apply dt_gbb ready room inv0 (by tev [l1d]) (by decide) (by decide)
  intro inv1
  generalize e1 : getbitsBaseM (memory γ) (hdrOf (memory γ) d) 5 257 = g1 at inv1 r1' a1 ⊢
  obtain ⟨hlit, h1⟩ := g1
  simp only at inv1 r1' a1 ⊢
  obtain ⟨a2, -, r2⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (h := h1) (num := 5)
    (base := 1) a1.2.2.2.2.2 (by decide) (by decide)
  have r2' := r2 (by decide) (by decide)
  apply dt_gbb ready room inv1 (by tev [l1d, Lib.upd_apply]) (by decide) (by decide)
  intro inv2
  generalize e2 : getbitsBaseM (memory γ) h1 5 1 = g2 at inv2 r2' a2 ⊢
  obtain ⟨hdist, h2⟩ := g2
  simp only at inv2 r2' a2 ⊢
  obtain ⟨a3, -, r3⟩ := Facts.getbitsBaseM_advance (contents := memory γ) (h := h2) (num := 4)
    (base := 4) a2.2.2.2.2.2 (by decide) (by decide)
  have r3' := r3 (by decide) (by decide)
  apply dt_gbb ready room inv2 (by tev [l1d, Lib.upd_apply]) (by decide) (by decide)
  intro inv3
  generalize e3 : getbitsBaseM (memory γ) h2 4 4 = g3 at inv3 r3' a3 ⊢
  obtain ⟨hclen, h3⟩ := g3
  simp only at inv3 r3' a3 ⊢
  simp only [show (5 : Int).toNat = 5 from rfl, show (4 : Int).toNat = 4 from rfl] at r1' r2' r3'
  generalize hl3 : upd (upd (upd l1 "hlit" hlit) "hdist" hdist) "hclen" hclen = l3
  have hl3d : DtLocals l3 d (γ.vars "heap_top") hlit hdist := by
    rw [← hl3]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Lib.upd_apply, l1d, l1lt, l1dt, l1l, l1m]
  have l3c : l3 "hclen" = hclen := by rw [← hl3]; simp [Lib.upd_apply]
  clear hl3
  obtain ⟨ld, llt, ldt, lln, lm, lhl, lhd⟩ := id hl3d
  cases hc : (BV.relation 32 .ult 286 hlit || BV.relation 32 .ult 30 hdist)
  · refine WpD.ite_false_seq (by rw [evalOr (by tev [lhl]) (by tev [lhd]), hc]) ?_
    refine WpD.skip_seq ?_
    have hlit286 : hlit ≤ 286 := by
      refine Classical.byContradiction fun hh => ?_
      have : BV.relation 32 .ult 286 hlit = true := by bv_goal
      rw [this] at hc; simp at hc
    have hdist30 : hdist ≤ 30 := by
      refine Classical.byContradiction fun hh => ?_
      have : BV.relation 32 .ult 30 hdist = true := by bv_goal
      rw [this, Bool.or_true] at hc; simp at hc
    -- lengths[0..19) zeroed
    tstep
    refine WpD.while_seq (fun τ => ∃ (k : Nat) (l : Var → Int) (X : List Int),
        τ = ⟨withMemory (g1 γ) X, l⟩ ∧ DtLocals l d (γ.vars "heap_top") hlit hdist ∧ l "hclen" = hclen ∧
        l "i" = k ∧ k ≤ 19 ∧ DtInv (memory γ) d (γ.vars "heap_top") X h3 (treeOf (memory γ) (d + 8)) ∧
        ∀ j : Nat, j < k → cell X (γ.vars "heap_top" + j) = 0)
      ⟨0, _, _, rfl, dtl_upd hl3d, by simp [Lib.upd_apply, l3c], by simp [Lib.upd_apply], by omega, inv3,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_ ?_
    · rintro τ ⟨k, l, X, rfl, -, -, hi, -⟩
      exact ⟨BV.relation 32 .ult k 19, by tev [hi]⟩
    · rintro τ ⟨k, l, X, rfl, hl, hc', hi, hk, inv, cz⟩ hb
      have more : k < 19 := by
        refine guard_true (p := k < 19) ?_ hb
        tguard [hi]
      have XL := inv_len d0 dH HC inv
      obtain ⟨-, -, -, lln', -⟩ := id hl
      apply store_mem_seq (i := γ.vars "heap_top" + (k : Int)) (v := 0)
      · tev [lln', hi]
      · tev []
      · omega
      · omega
      apply lassign' (by tev [hi])
      refine ⟨k + 1, _, _, rfl, dtl_upd hl, by simp [Lib.upd_apply, hc'], ?_, by omega,
        inv_setCell d0 dH HC inv (by omega), fun j hj => ?_⟩
      · simp only [Lib.upd_apply]; simp; rw [bv_add]; omega
      · by_cases e : j = k
        · subst e; rw [cell_setCell_same (by omega) (by omega)]
        · rw [cell_setCell_other (by omega) (by omega) (by omega)]; exact cz j (by omega)
    · rintro τ ⟨k, l, X, rfl, hl, hc', hi, hk, inv, cz⟩ hb
      have fin : ¬ k < 19 := by
        refine guard_false (p := k < 19) ?_ hb
        tguard [hi]
      have k19 : k = 19 := by omega
      subst k19
      tstep
      refine WpD.while_seq (fun τ => ∃ (k : Nat) (l' : Var → Int) (Y : List Int) (hk : Hdr) (Lk : List Int),
          τ = ⟨withMemory (g1 γ) Y, l'⟩ ∧ DtLocals l' d (γ.vars "heap_top") hlit hdist ∧
          l' "hclen" = hclen ∧ l' "i" = k ∧ (k : Int) ≤ hclen ∧
          (List.range k).foldl (codeLengthStepM (memory γ)) (h3, List.replicate 320 0) = (hk, Lk) ∧
          Lk.length = 320 ∧ DtInv (memory γ) d (γ.vars "heap_top") Y hk (treeOf (memory γ) (d + 8)) ∧
          ∀ j : Nat, j < 19 → cell Y (γ.vars "heap_top" + j) = Lk.getD j 0)
        ⟨0, _, _, h3, List.replicate 320 0, rfl, dtl_upd hl, by simp [Lib.upd_apply, hc'],
          by simp [Lib.upd_apply], by omega, rfl, List.length_replicate, inv, fun j hj => by
            rw [cz j hj, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl⟩
          ?_ ?_ ?_
      · rintro τ ⟨k, l', Y, hk, Lk, rfl, -, hc'', hi, -⟩
        exact ⟨BV.relation 32 .ult k hclen, by tev [hi, hc'']⟩
      · rintro τ ⟨k, l', Y, hk, Lk, rfl, hl', hc'', hi, hkle, hfold, hLk, invk, ck⟩ hb
        have more : (k : Int) < hclen := by
          refine guard_true (p := (k : Int) < hclen) ?_ hb
          tguard [hi, hc'']
        obtain ⟨ld', -, -, lln', -⟩ := id hl'
        obtain ⟨cimg, ci0, ci19, cilen⟩ := clc_facts ⟨k, by omega⟩
        simp only at cimg ci0 ci19 cilen
        apply dt_gb ready room invk (by tev [ld']) (by decide) (by decide)
        intro invk'
        have XL := inv_len d0 dH HC invk'
        have hci : cell (putHdr Y d (getbitsM (memory γ) hk 3).2) (1 + (k : Int)) =
            StaticMemory.clcidx.getD k 0 := by
          rw [inv_out d0 dH HC invk' (by omega) (Or.inl (by omega)) (by omega)]
          have := static_cell static cilen
          rw [show ((1 + k : Nat) : Int) = 1 + (k : Int) by omega] at this
          rw [this, cimg]
        have hci8 : BV.norm 8 (StaticMemory.clcidx.getD k 0) = StaticMemory.clcidx.getD k 0 := by
          rw [bv_norm]; omega
        generalize hcv : StaticMemory.clcidx.getD k 0 = ci at hci hci8 ci0 ci19
        apply store_mem_seq (i := γ.vars "heap_top" + ci) (v := BV.norm 8 (getbitsM (memory γ) hk 3).1)
        · tev [lln', hi, hci, hci8, XL]
        · tev []
        · omega
        · omega
        apply lassign' (by tev [hi])
        refine ⟨k + 1, _, _, (getbitsM (memory γ) hk 3).2,
          Lk.set ci.toNat (BV.norm 8 (getbitsM (memory γ) hk 3).1), rfl, dtl_upd (dtl_upd hl'),
          by simp [Lib.upd_apply, hc''], ?_, by omega, ?_, by simp [hLk],
          inv_setCell d0 dH HC invk' (by omega), fun j hj => ?_⟩
        · simp only [Lib.upd_apply]; simp; rw [bv_add]; omega
        · rw [foldl_range_succ, hfold]; unfold codeLengthStepM; rw [hcv]
        · rw [set_getD' _ _ _ _ (by omega)]
          by_cases e : ci.toNat = j
          · rw [if_pos e, show γ.vars "heap_top" + (j : Int) = γ.vars "heap_top" + ci by omega,
              cell_setCell_same (by omega) (by omega)]
          · rw [if_neg e, cell_setCell_other (by omega) (by omega) (by omega),
              inv_arena_putHdr d0 dH HC invk (by omega)]
            exact ck j hj
      · rintro τ ⟨k, l', Y, hk, Lk, rfl, hl', hc'', hi, hkle, hfold, hLk, invk, ck⟩ hb
        have fin : ¬ (k : Int) < hclen := by
          refine guard_false (p := (k : Int) < hclen) ?_ hb
          tguard [hi, hc'']
        have hk' : k = hclen.toNat := by omega
        subst hk'
        obtain ⟨-, llt', -, lln', lm', -⟩ := id hl'
        have smallLs := (TinfP.Facts.Facts_DecodeTreesM_.codeLengths_facts (memory γ)
          (List.range hclen.toNat) h3 (List.replicate 320 0) a3.2.2.2.2.2
          (TinfP.Facts.Facts_DecodeTreesM_.small_replicate 320)).2.2
        rw [hfold] at smallLs
        simp only at smallLs
        have XLk := inv_len d0 dH HC invk
        have sl19 : slice Y (γ.vars "heap_top") 19 = Lk.take 19 :=
          slice_cells (n := 19) ck (by omega) (by omega) (by omega)
        have small19 : ∀ i, i < (19 : Int).toNat → lenAt (slice Y (γ.vars "heap_top") 19) i ≤ 15 := by
          intro i hi; rw [sl19]
          exact (TinfP.Facts.Facts_DecodeTreesM_.lenAt_small
            (TinfP.Facts.Facts_DecodeTreesM_.small_take smallLs 19) i).2
        apply dt_bt (ln := γ.vars "heap_top") (num := 19) ready room invk (by tev [llt', lln'])
          (Int.le_refl _) (by omega) (by decide) (by decide) small19
        intro r cl X' hbt inv' har'
        rw [sl19] at hbt
        have hmid := dth_mid e1 e2 e3 hc hfold hbt
        obtain ⟨hr01, sT, hok⟩ := Facts.buildTreeM_facts sized0 (by decide) (by decide)
          (fun i hi => by rw [← sl19]; exact small19 i hi) hbt
        have XL' := inv_len d0 dH HC inv'
        by_cases hr : r = 0
        · subst hr
          refine WpD.ite_false_seq (by tev []) ?_
          refine WpD.skip_seq ?_
          have hmx : cell X' (d + 8 + 304) = cl.maxSym := by
            rw [tree_cell304 (by omega) (by omega), inv_lt d0 dH HC inv']
          have e32 : BV.norm 32 (-1) = 4294967295 := by rw [bv_norm]; decide
          cases hm1 : BV.relation 32 .eq (BV.norm 32 cl.maxSym) (BV.norm 32 (-1)) <;>
            have hm1' := hm1 <;> rw [e32] at hm1'
          · refine WpD.ite_false_seq (by tev [llt', hmx, hm1', XL']) ?_
            refine WpD.skip_seq ?_
            have hhead : decodeTreesHeadM (memory γ) (hdrOf (memory γ) d) (treeOf (memory γ) (d + 8)) =
                some (.inr (hk, hlit, hdist, Lk, cl)) := by
              rw [hmid, if_neg (by decide), if_neg (by simp [hm1])]
            obtain ⟨-, -, b1, -, b3, -, hsm, -, m0, m1⟩ :=
              TinfP.Facts.Facts_DecodeTreesM_.head_facts sane0 sized0 hhead
            have dec := (hok rfl).2.2 hm1
            tstep
            refine WpD.while_seq (PassInv γ d hlit hdist cl hk Lk)
              ⟨0, hk, Lk, 320, X', _, rfl, dtl_upd (dtl_upd hl'), by simp [Lib.upd_apply], rfl, by omega,
                by omega, hLk, hsm, inv', fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_ ?_
            · rintro τ ⟨num, h, L, fuel, X, l, rfl, hl, hn, -⟩
              obtain ⟨-, -, -, -, -, lhl', lhd'⟩ := hl
              exact ⟨BV.relation 32 .ult (num : Int) (BV.binaryTotal 32 .add hlit hdist),
                by tev [hn, lhl', lhd']⟩
            · intro τ hI hb
              exact dt_pass ready room hhead hQ b1 hlit286 b3 hdist30 dec m0 m1 hI hb
            · intro τ hI hb
              exact dt_tail ready room hhead hQ b1 hlit286 b3 hdist30 hI hb
          · refine WpD.ite_true_seq (by tev [llt', hmx, hm1', XL']) ?_
            apply dt_leave (by simp [Lib.upd_apply, lm'])
            exact hQ _ _ _ _ _ _ (dt_inl (by rw [hmid, if_neg (by decide), if_pos hm1]; rfl)) inv'.1
        · refine WpD.ite_true_seq (by tev []; simp [hr]) ?_
          apply dt_leave_v (r := r) (by simp [Lib.upd_apply, lm']) (by simp [Lib.upd_apply])
          exact hQ _ _ _ _ _ _ (dt_inl (by rw [hmid, if_pos (by simpa [TINF_OK] using hr)])) inv'.1
  · refine WpD.ite_true_seq (by rw [evalOr (by tev [lhl]) (by tev [lhd]), hc]) ?_
    apply dt_leave lm
    exact hQ _ _ _ _ _ _ (dt_inl (dth_err e1 e2 e3 hc)) inv3.1

theorem decodeTrees_wp : ProcWp Γ DecodeTrees.contract F "tinf_decode_trees" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨d, _ | ⟨lt, _ | ⟨dt, _ | _⟩⟩⟩ <;> simp [tinf_decode_trees] at hlen
  simp only [DecodeTrees.contract, ReturnSpec.toContract, Contract.returning, DecodeTrees.spec] at hpre ⊢
  obtain ⟨ready, rfl, rfl, ⟨cap, -, room⟩⟩ := hpre
  have sl : Data.ltree = 8 := rfl
  have sd : Data.dtree = 313 := rfl
  have lc : lengthsCells + offsCells = 336 := rfl
  rw [lc, cap] at room
  rw [sl, sd]
  show WpD F Γ tinf_decode_treesBody _ ⟨γ, assignParams ["d", "lt", "dt"] [d, d + 8, d + 313]⟩
  exact dt_main ready (by simpa using room)
    (fun r h' lt' dt' X l' hdec ag => ⟨h', lt', dt', X, hdec, rfl, ag⟩)

end TinfP.Code
namespace TinfP.Code
end TinfP.Code

theorem tinf_tinf_decode_trees_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.DecodeTrees.contract Tinf.Specs.library.table "tinf_decode_trees" := by
  exact TinfP.Code.decodeTrees_wp
