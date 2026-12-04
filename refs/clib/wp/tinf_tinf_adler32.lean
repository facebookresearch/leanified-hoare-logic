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

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

theorem slice_snoc {M : List Int} {S : Int} {k : Nat} (S0 : 0 ≤ S) (h : S + k < M.length) :
    slice M S ((k + 1 : Nat) : Int) = slice M S (k : Int) ++ [cell M (S + k)] := by
  unfold slice cell
  rw [show ((k + 1 : Nat) : Int).toNat = k + 1 by omega, show ((k : Nat) : Int).toNat = k by omega,
    show (S + (k : Int)).toNat = S.toNat + k by omega, List.take_add_one]
  rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show S.toNat + k < M.length by omega)]

end TinfP.Code
namespace TinfP.Code

open LHL LHL.WP LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs

theorem adler_pair {γ : Globals} {M : List Int} {l : Var → Int} {idx : Expr} {c : Cmd}
    {Q : Exit → Prop} {i : Int}
    (hi : evalExpr idx ⟨withMemory γ M, l⟩ = .ok i) (h0 : 0 ≤ i) (hlt : i < M.length)
    (k : ∀ l' : Var → Int, (l' "s1", l' "s2") = adlerByteM (l "s1", l "s2") (cell M i) →
      (∀ x : Var, x ≠ "s1" → x ≠ "s2" → l' x = l x) → WpD F Γ c Q ⟨withMemory γ M, l'⟩) :
    WpD F Γ (.seq (.seq (.lassign "s1" (.bvBinop 32 .add (.lvar "s1") (.bvCast 8 (.aread "mem" idx))))
      (.lassign "s2" (.bvBinop 32 .add (.lvar "s2") (.lvar "s1")))) c) Q ⟨withMemory γ M, l⟩ := by
  refine WpD.seq_assoc ?_
  refine lassign_seq' (by tev [hi]) (lassign_seq' (by tev) (k _ ?_ ?_))
  · simp [adlerByteM, Lib.upd_apply]
  · intro x h1 h2; simp [Lib.upd_apply, h1, h2]

theorem foldl_slice_step {M : List Int} {B : Int} {n : Nat} {i : Int} {P : Int × Int}
    {a b : Int} (B0 : 0 ≤ B) (hlt : B + n < M.length) (hi : i = B + n)
    (hs : (a, b) = (slice M B (n : Int)).foldl adlerByteM P) :
    adlerByteM (a, b) (cell M i) = (slice M B ((n + 1 : Nat) : Int)).foldl adlerByteM P := by
  rw [slice_snoc B0 hlt, List.foldl_append, ← hs, hi]; rfl

theorem adler_slice_take (contents : List Int) (base length : Int) :
    (slice contents base length).take 5552 = slice contents base (min length 5552) := by
  simp only [slice, List.take_take]
  congr 1
  omega

theorem adler_slice_drop (contents : List Int) (base length : Int) (low : 0 ≤ base)
    (nonneg : 0 ≤ length) :
    (slice contents base length).drop 5552 =
      slice contents (base + min length 5552) (length - min length 5552) := by
  simp only [slice, List.drop_take, List.drop_drop]
  by_cases small : length < 5552
  · have e1 : min length 5552 = length := by omega
    have z1 : length.toNat - 5552 = 0 := by omega
    have z2 : (length - length).toNat = 0 := by omega
    simp only [e1, z1, z2, List.take_zero]
  · have e1 : min length 5552 = 5552 := by omega
    have a1 : base.toNat + 5552 = (base + 5552).toNat := by omega
    have a2 : length.toNat - 5552 = (length - 5552).toNat := by omega
    simp only [e1, a1, a2]

theorem adler32_wp : ProcWp Γ TinfAdler32.contract F "tinf_adler32" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  rcases vs with _ | ⟨data, _ | ⟨length, _ | _⟩⟩ <;> simp [tinf_adler32] at hlen
  simp only [TinfAdler32.contract, ReturnSpec.toContract, Contract.returning,
    TinfAdler32.spec] at hpre ⊢
  obtain ⟨⟨len0, len1⟩, ⟨d0, -, dfit⟩⟩ := hpre
  show WpD F Γ tinf_adler32Body _ ⟨γ, assignParams ["data", "length"] [data, length]⟩
  simp only [Lib.assignParams_cons', List.headD_cons, List.tail_cons, Lib.assignParams_nil]
  generalize hl0 : upd (upd (fun _ => (0 : Int)) ("length" : Var) length) ("data" : Var) data = l0
  have l0d : l0 "data" = data := by rw [← hl0]; rfl
  have l0l : l0 "length" = length := by rw [← hl0]; rfl
  rw [show (⟨γ, l0⟩ : State) = ⟨withMemory γ (memory γ), l0⟩ by rw [withMemory_self]]
  generalize hM : memory γ = M at *
  have dfit' : data + length ≤ M.length := by omega
  unfold tinf_adler32Body
  tstep [l0d]; tstep; tstep
  refine WpD.while_seq (fun τ => τ.glob = withMemory γ M ∧ ∃ len buf s1 s2 : Int,
      τ.loc "length" = len ∧ τ.loc "buf" = buf ∧ τ.loc "s1" = s1 ∧ τ.loc "s2" = s2 ∧
      0 ≤ len ∧ len < 4294967296 ∧ 0 ≤ buf ∧ buf + len ≤ M.length ∧
      adlerLoopM (s1, s2) (slice M buf len) = adlerLoopM (1, 0) (slice M data length))
    ⟨rfl, length, data, 1, 0, by simp [l0l], by simp [l0d], by simp, by simp, len0, len1, d0,
      dfit', rfl⟩ ?_ ?_ ?_
  · rintro ⟨g, l⟩ ⟨hg, len, buf, s1, s2, hl, hb, h1, h2, l0', l1', b0, bfit, inv⟩
    simp only at hg hl hb h1 h2
    subst hg
    exact ⟨BV.relation 32 .ult 0 len, by tev [hl]⟩
  · rintro ⟨g, l⟩ ⟨hg, len, buf, s1, s2, hl, hb, h1, h2, l0', l1', b0, bfit, inv⟩ hgd
    simp only at hg hl hb h1 h2
    subst hg
    have pos : 0 < len := by
      refine guard_true (p := 0 < len) ?_ hgd
      tguard [hl]
    generalize hK : min len 5552 = K
    have K1 : 1 ≤ K := by omega
    have K2 : K ≤ 5552 := by omega
    have Kl : K ≤ len := by omega
    refine WpD.seq_ok (P := fun τ => τ = ⟨withMemory γ M, upd l "k" K⟩) ?_ ?_
    · by_cases hlt : len < 5552
      · refine WpD.ite_true (by tguard [hl]) ?_
        apply lassign'
        · tev [hl]
        · show (⟨withMemory γ M, upd l "k" _⟩ : State) = ⟨withMemory γ M, upd l "k" K⟩
          rw [norm_of_range (by omega) (by omega)]; congr 2; omega
      · refine WpD.ite_false (by tguard [hl]) ?_
        apply lassign'
        · tev
        · show (⟨withMemory γ M, upd l "k" _⟩ : State) = ⟨withMemory γ M, upd l "k" K⟩
          congr 2; omega
    rintro τ rfl
    tstep [hl]
    have hdiv : BV.binaryTotal 32 .udiv K 16 = K / 16 := by bv_omega
    rw [hdiv]
    -- the unrolled loop
    refine WpD.while_seq (fun τ => τ.glob = withMemory γ M ∧ ∃ (n : Nat) (l' : Var → Int),
        τ.loc = l' ∧ 16 * n ≤ K ∧ l' "k" = K ∧ l' "i" = K / 16 - n ∧
        l' "buf" = buf + 16 * (n : Int) ∧ l' "length" = len ∧
        (l' "s1", l' "s2") = (slice M buf ((16 * n : Nat) : Int)).foldl adlerByteM (s1, s2))
      ⟨rfl, 0, _, rfl, by omega, by simp, by simp, by simp [hb], by simp [hl],
        by simp [h1, h2, slice]⟩ ?_ ?_ ?_
    · rintro ⟨g, l'⟩ ⟨hg, n, l'', hl', hn, hk, hi, hb', hl'', hs⟩
      simp only at hg hl'
      subst hg hl'
      exact ⟨!BV.relation 32 .eq (K / 16 - n) 0, by tev [hi, Bool.not_not]⟩
    · rintro ⟨g, l1⟩ ⟨hg, n, l0, hl', hn, hk0, hi0, hb0, hl0, hs0⟩ hgd
      simp only at hg hl'
      subst hg hl'
      have more : (n : Int) < K / 16 := by
        refine guard_true (p := (n : Int) < K / 16) ?_ hgd
        tguard [hi0]
      rw [show 16 * n = 16 * n + 0 from rfl] at hs0
      refine adler_pair (i := buf + 16 * (n : Int) + 0) (by tev [hb0, hk0]) (by omega) (by omega) ?_
      intro l1 e1 o1
      have hs1 := foldl_slice_step (n := 16 * n + 0) (i := buf + 16 * (n : Int) + 0) b0 (by omega) (by omega) hs0
      rw [← e1, show 16 * n + 0 + 1 = 16 * n + 1 by omega] at hs1
      have hb1 : l1 "buf" = buf + 16 * (n : Int) := by rw [o1 _ (by decide) (by decide)]; exact hb0
      have hi1 : l1 "i" = K / 16 - n := by rw [o1 _ (by decide) (by decide)]; exact hi0
      have hk1 : l1 "k" = K := by rw [o1 _ (by decide) (by decide)]; exact hk0
      have hl1 : l1 "length" = len := by rw [o1 _ (by decide) (by decide)]; exact hl0
      clear o1 e1 hs0 hb0 hi0 hk0 hl0
      refine adler_pair (i := buf + 16 * (n : Int) + 1) (by tev [hb1, hk1]) (by omega) (by omega) ?_
      intro l2 e2 o2
      have hs2 := foldl_slice_step (n := 16 * n + 1) (i := buf + 16 * (n : Int) + 1) b0 (by omega) (by omega) hs1
      rw [← e2, show 16 * n + 1 + 1 = 16 * n + 2 by omega] at hs2
      have hb2 : l2 "buf" = buf + 16 * (n : Int) := by rw [o2 _ (by decide) (by decide)]; exact hb1
      have hi2 : l2 "i" = K / 16 - n := by rw [o2 _ (by decide) (by decide)]; exact hi1
      have hk2 : l2 "k" = K := by rw [o2 _ (by decide) (by decide)]; exact hk1
      have hl2 : l2 "length" = len := by rw [o2 _ (by decide) (by decide)]; exact hl1
      clear o2 e2 hs1 hb1 hi1 hk1 hl1
      refine adler_pair (i := buf + 16 * (n : Int) + 2) (by tev [hb2, hk2]) (by omega) (by omega) ?_
      intro l3 e3 o3
      have hs3 := foldl_slice_step (n := 16 * n + 2) (i := buf + 16 * (n : Int) + 2) b0 (by omega) (by omega) hs2
      rw [← e3, show 16 * n + 2 + 1 = 16 * n + 3 by omega] at hs3
      have hb3 : l3 "buf" = buf + 16 * (n : Int) := by rw [o3 _ (by decide) (by decide)]; exact hb2
      have hi3 : l3 "i" = K / 16 - n := by rw [o3 _ (by decide) (by decide)]; exact hi2
      have hk3 : l3 "k" = K := by rw [o3 _ (by decide) (by decide)]; exact hk2
      have hl3 : l3 "length" = len := by rw [o3 _ (by decide) (by decide)]; exact hl2
      clear o3 e3 hs2 hb2 hi2 hk2 hl2
      refine adler_pair (i := buf + 16 * (n : Int) + 3) (by tev [hb3, hk3]) (by omega) (by omega) ?_
      intro l4 e4 o4
      have hs4 := foldl_slice_step (n := 16 * n + 3) (i := buf + 16 * (n : Int) + 3) b0 (by omega) (by omega) hs3
      rw [← e4, show 16 * n + 3 + 1 = 16 * n + 4 by omega] at hs4
      have hb4 : l4 "buf" = buf + 16 * (n : Int) := by rw [o4 _ (by decide) (by decide)]; exact hb3
      have hi4 : l4 "i" = K / 16 - n := by rw [o4 _ (by decide) (by decide)]; exact hi3
      have hk4 : l4 "k" = K := by rw [o4 _ (by decide) (by decide)]; exact hk3
      have hl4 : l4 "length" = len := by rw [o4 _ (by decide) (by decide)]; exact hl3
      clear o4 e4 hs3 hb3 hi3 hk3 hl3
      refine adler_pair (i := buf + 16 * (n : Int) + 4) (by tev [hb4, hk4]) (by omega) (by omega) ?_
      intro l5 e5 o5
      have hs5 := foldl_slice_step (n := 16 * n + 4) (i := buf + 16 * (n : Int) + 4) b0 (by omega) (by omega) hs4
      rw [← e5, show 16 * n + 4 + 1 = 16 * n + 5 by omega] at hs5
      have hb5 : l5 "buf" = buf + 16 * (n : Int) := by rw [o5 _ (by decide) (by decide)]; exact hb4
      have hi5 : l5 "i" = K / 16 - n := by rw [o5 _ (by decide) (by decide)]; exact hi4
      have hk5 : l5 "k" = K := by rw [o5 _ (by decide) (by decide)]; exact hk4
      have hl5 : l5 "length" = len := by rw [o5 _ (by decide) (by decide)]; exact hl4
      clear o5 e5 hs4 hb4 hi4 hk4 hl4
      refine adler_pair (i := buf + 16 * (n : Int) + 5) (by tev [hb5, hk5]) (by omega) (by omega) ?_
      intro l6 e6 o6
      have hs6 := foldl_slice_step (n := 16 * n + 5) (i := buf + 16 * (n : Int) + 5) b0 (by omega) (by omega) hs5
      rw [← e6, show 16 * n + 5 + 1 = 16 * n + 6 by omega] at hs6
      have hb6 : l6 "buf" = buf + 16 * (n : Int) := by rw [o6 _ (by decide) (by decide)]; exact hb5
      have hi6 : l6 "i" = K / 16 - n := by rw [o6 _ (by decide) (by decide)]; exact hi5
      have hk6 : l6 "k" = K := by rw [o6 _ (by decide) (by decide)]; exact hk5
      have hl6 : l6 "length" = len := by rw [o6 _ (by decide) (by decide)]; exact hl5
      clear o6 e6 hs5 hb5 hi5 hk5 hl5
      refine adler_pair (i := buf + 16 * (n : Int) + 6) (by tev [hb6, hk6]) (by omega) (by omega) ?_
      intro l7 e7 o7
      have hs7 := foldl_slice_step (n := 16 * n + 6) (i := buf + 16 * (n : Int) + 6) b0 (by omega) (by omega) hs6
      rw [← e7, show 16 * n + 6 + 1 = 16 * n + 7 by omega] at hs7
      have hb7 : l7 "buf" = buf + 16 * (n : Int) := by rw [o7 _ (by decide) (by decide)]; exact hb6
      have hi7 : l7 "i" = K / 16 - n := by rw [o7 _ (by decide) (by decide)]; exact hi6
      have hk7 : l7 "k" = K := by rw [o7 _ (by decide) (by decide)]; exact hk6
      have hl7 : l7 "length" = len := by rw [o7 _ (by decide) (by decide)]; exact hl6
      clear o7 e7 hs6 hb6 hi6 hk6 hl6
      refine adler_pair (i := buf + 16 * (n : Int) + 7) (by tev [hb7, hk7]) (by omega) (by omega) ?_
      intro l8 e8 o8
      have hs8 := foldl_slice_step (n := 16 * n + 7) (i := buf + 16 * (n : Int) + 7) b0 (by omega) (by omega) hs7
      rw [← e8, show 16 * n + 7 + 1 = 16 * n + 8 by omega] at hs8
      have hb8 : l8 "buf" = buf + 16 * (n : Int) := by rw [o8 _ (by decide) (by decide)]; exact hb7
      have hi8 : l8 "i" = K / 16 - n := by rw [o8 _ (by decide) (by decide)]; exact hi7
      have hk8 : l8 "k" = K := by rw [o8 _ (by decide) (by decide)]; exact hk7
      have hl8 : l8 "length" = len := by rw [o8 _ (by decide) (by decide)]; exact hl7
      clear o8 e8 hs7 hb7 hi7 hk7 hl7
      refine adler_pair (i := buf + 16 * (n : Int) + 8) (by tev [hb8, hk8]) (by omega) (by omega) ?_
      intro l9 e9 o9
      have hs9 := foldl_slice_step (n := 16 * n + 8) (i := buf + 16 * (n : Int) + 8) b0 (by omega) (by omega) hs8
      rw [← e9, show 16 * n + 8 + 1 = 16 * n + 9 by omega] at hs9
      have hb9 : l9 "buf" = buf + 16 * (n : Int) := by rw [o9 _ (by decide) (by decide)]; exact hb8
      have hi9 : l9 "i" = K / 16 - n := by rw [o9 _ (by decide) (by decide)]; exact hi8
      have hk9 : l9 "k" = K := by rw [o9 _ (by decide) (by decide)]; exact hk8
      have hl9 : l9 "length" = len := by rw [o9 _ (by decide) (by decide)]; exact hl8
      clear o9 e9 hs8 hb8 hi8 hk8 hl8
      refine adler_pair (i := buf + 16 * (n : Int) + 9) (by tev [hb9, hk9]) (by omega) (by omega) ?_
      intro l10 e10 o10
      have hs10 := foldl_slice_step (n := 16 * n + 9) (i := buf + 16 * (n : Int) + 9) b0 (by omega) (by omega) hs9
      rw [← e10, show 16 * n + 9 + 1 = 16 * n + 10 by omega] at hs10
      have hb10 : l10 "buf" = buf + 16 * (n : Int) := by rw [o10 _ (by decide) (by decide)]; exact hb9
      have hi10 : l10 "i" = K / 16 - n := by rw [o10 _ (by decide) (by decide)]; exact hi9
      have hk10 : l10 "k" = K := by rw [o10 _ (by decide) (by decide)]; exact hk9
      have hl10 : l10 "length" = len := by rw [o10 _ (by decide) (by decide)]; exact hl9
      clear o10 e10 hs9 hb9 hi9 hk9 hl9
      refine adler_pair (i := buf + 16 * (n : Int) + 10) (by tev [hb10, hk10]) (by omega) (by omega) ?_
      intro l11 e11 o11
      have hs11 := foldl_slice_step (n := 16 * n + 10) (i := buf + 16 * (n : Int) + 10) b0 (by omega) (by omega) hs10
      rw [← e11, show 16 * n + 10 + 1 = 16 * n + 11 by omega] at hs11
      have hb11 : l11 "buf" = buf + 16 * (n : Int) := by rw [o11 _ (by decide) (by decide)]; exact hb10
      have hi11 : l11 "i" = K / 16 - n := by rw [o11 _ (by decide) (by decide)]; exact hi10
      have hk11 : l11 "k" = K := by rw [o11 _ (by decide) (by decide)]; exact hk10
      have hl11 : l11 "length" = len := by rw [o11 _ (by decide) (by decide)]; exact hl10
      clear o11 e11 hs10 hb10 hi10 hk10 hl10
      refine adler_pair (i := buf + 16 * (n : Int) + 11) (by tev [hb11, hk11]) (by omega) (by omega) ?_
      intro l12 e12 o12
      have hs12 := foldl_slice_step (n := 16 * n + 11) (i := buf + 16 * (n : Int) + 11) b0 (by omega) (by omega) hs11
      rw [← e12, show 16 * n + 11 + 1 = 16 * n + 12 by omega] at hs12
      have hb12 : l12 "buf" = buf + 16 * (n : Int) := by rw [o12 _ (by decide) (by decide)]; exact hb11
      have hi12 : l12 "i" = K / 16 - n := by rw [o12 _ (by decide) (by decide)]; exact hi11
      have hk12 : l12 "k" = K := by rw [o12 _ (by decide) (by decide)]; exact hk11
      have hl12 : l12 "length" = len := by rw [o12 _ (by decide) (by decide)]; exact hl11
      clear o12 e12 hs11 hb11 hi11 hk11 hl11
      refine adler_pair (i := buf + 16 * (n : Int) + 12) (by tev [hb12, hk12]) (by omega) (by omega) ?_
      intro l13 e13 o13
      have hs13 := foldl_slice_step (n := 16 * n + 12) (i := buf + 16 * (n : Int) + 12) b0 (by omega) (by omega) hs12
      rw [← e13, show 16 * n + 12 + 1 = 16 * n + 13 by omega] at hs13
      have hb13 : l13 "buf" = buf + 16 * (n : Int) := by rw [o13 _ (by decide) (by decide)]; exact hb12
      have hi13 : l13 "i" = K / 16 - n := by rw [o13 _ (by decide) (by decide)]; exact hi12
      have hk13 : l13 "k" = K := by rw [o13 _ (by decide) (by decide)]; exact hk12
      have hl13 : l13 "length" = len := by rw [o13 _ (by decide) (by decide)]; exact hl12
      clear o13 e13 hs12 hb12 hi12 hk12 hl12
      refine adler_pair (i := buf + 16 * (n : Int) + 13) (by tev [hb13, hk13]) (by omega) (by omega) ?_
      intro l14 e14 o14
      have hs14 := foldl_slice_step (n := 16 * n + 13) (i := buf + 16 * (n : Int) + 13) b0 (by omega) (by omega) hs13
      rw [← e14, show 16 * n + 13 + 1 = 16 * n + 14 by omega] at hs14
      have hb14 : l14 "buf" = buf + 16 * (n : Int) := by rw [o14 _ (by decide) (by decide)]; exact hb13
      have hi14 : l14 "i" = K / 16 - n := by rw [o14 _ (by decide) (by decide)]; exact hi13
      have hk14 : l14 "k" = K := by rw [o14 _ (by decide) (by decide)]; exact hk13
      have hl14 : l14 "length" = len := by rw [o14 _ (by decide) (by decide)]; exact hl13
      clear o14 e14 hs13 hb13 hi13 hk13 hl13
      refine adler_pair (i := buf + 16 * (n : Int) + 14) (by tev [hb14, hk14]) (by omega) (by omega) ?_
      intro l15 e15 o15
      have hs15 := foldl_slice_step (n := 16 * n + 14) (i := buf + 16 * (n : Int) + 14) b0 (by omega) (by omega) hs14
      rw [← e15, show 16 * n + 14 + 1 = 16 * n + 15 by omega] at hs15
      have hb15 : l15 "buf" = buf + 16 * (n : Int) := by rw [o15 _ (by decide) (by decide)]; exact hb14
      have hi15 : l15 "i" = K / 16 - n := by rw [o15 _ (by decide) (by decide)]; exact hi14
      have hk15 : l15 "k" = K := by rw [o15 _ (by decide) (by decide)]; exact hk14
      have hl15 : l15 "length" = len := by rw [o15 _ (by decide) (by decide)]; exact hl14
      clear o15 e15 hs14 hb14 hi14 hk14 hl14
      refine adler_pair (i := buf + 16 * (n : Int) + 15) (by tev [hb15, hk15]) (by omega) (by omega) ?_
      intro l16 e16 o16
      have hs16 := foldl_slice_step (n := 16 * n + 15) (i := buf + 16 * (n : Int) + 15) b0 (by omega) (by omega) hs15
      rw [← e16, show 16 * n + 15 + 1 = 16 * n + 16 by omega] at hs16
      have hb16 : l16 "buf" = buf + 16 * (n : Int) := by rw [o16 _ (by decide) (by decide)]; exact hb15
      have hi16 : l16 "i" = K / 16 - n := by rw [o16 _ (by decide) (by decide)]; exact hi15
      have hk16 : l16 "k" = K := by rw [o16 _ (by decide) (by decide)]; exact hk15
      have hl16 : l16 "length" = len := by rw [o16 _ (by decide) (by decide)]; exact hl15
      clear o16 e16 hs15 hb15 hi15 hk15 hl15
      tstep [hi16]
      tstep [hb16]
      refine ⟨rfl, n + 1, _, rfl, by omega, by simp [hk16], ?_, by simp [hb16]; omega,
        by simp [hl16], ?_⟩
      · simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, if_false, if_true, hi16]
        rw [bv_sub]; push_cast; omega
      · simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, if_false]
        rw [show 16 * (n + 1) = 16 * n + 16 by omega]
        exact hs16
    · rintro ⟨g, l1⟩ ⟨hg, n, l0, hl', hn, hk0, hi0, hb0, hl0, hs0⟩ hgd
      simp only at hg hl'
      subst hg hl'
      have done : ¬ (n : Int) < K / 16 := by
        refine guard_false (p := (n : Int) < K / 16) ?_ hgd
        tguard [hi0]
      have nK : 16 * (n : Int) ≤ K := hn
      have nK2 : (n : Int) = K / 16 := by omega
      tstep [hk0]
      have hrem : BV.binaryTotal 32 .urem K 16 = K % 16 := by bv_omega
      rw [hrem]
      refine WpD.while_seq (fun τ => τ.glob = withMemory γ M ∧ ∃ (m : Nat) (l' : Var → Int),
          τ.loc = l' ∧ (m : Int) ≤ K % 16 ∧ l' "k" = K ∧ l' "i" = K % 16 - m ∧
          l' "buf" = buf + 16 * (n : Int) + m ∧ l' "length" = len ∧
          (l' "s1", l' "s2") = (slice M buf ((16 * n + m : Nat) : Int)).foldl adlerByteM (s1, s2))
        ⟨rfl, 0, _, rfl, by omega, by simp [hk0], by simp, by simp [hb0], by simp [hl0],
          by simpa using hs0⟩ ?_ ?_ ?_
      · rintro ⟨g, l2⟩ ⟨hg, m, l3, hl', hm, hk, hi, hb', hl'', hs⟩
        simp only at hg hl'
        subst hg hl'
        exact ⟨!BV.relation 32 .eq (K % 16 - m) 0, by tev [hi, Bool.not_not]⟩
      · rintro ⟨g, l2⟩ ⟨hg, m, l3, hl', hm, hk, hi, hb', hl'', hs⟩ hgd
        simp only at hg hl'
        subst hg hl'
        have more : (m : Int) < K % 16 := by
          refine guard_true (p := (m : Int) < K % 16) ?_ hgd
          tguard [hi]
        have hs' := foldl_slice_step (n := 16 * n + m) (i := buf + 16 * (n : Int) + m) b0
          (by omega) (by omega) hs
        tsteps [hb', hi]
        refine ⟨rfl, m + 1, _, rfl, by omega, by simp [hk], ?_, by simp [hb']; omega,
          by simp [hl''], ?_⟩
        · simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, ite_false, ite_true, hi]
          rw [bv_sub]; push_cast; omega
        · simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, ite_false, ite_true]
          rw [show 16 * n + (m + 1) = 16 * n + m + 1 by omega, ← hs']
          rfl
      · rintro ⟨g, l2⟩ ⟨hg, m, l3, hl', hm, hk, hi, hb', hl'', hs⟩ hgd
        simp only at hg hl'
        subst hg hl'
        have fin : ¬ (m : Int) < K % 16 := by
          refine guard_false (p := (m : Int) < K % 16) ?_ hgd
          tguard [hi]
        have hKm : ((16 * n + m : Nat) : Int) = K := by omega
        rw [hKm] at hs
        have hsub : BV.binaryTotal 32 .sub len K = len - K := by rw [bv_sub]; omega
        tsteps [hl'', hk, hsub]
        refine ⟨rfl, len - K, buf + K, _, _, by simp, by simp [hb']; omega, rfl, rfl,
          by omega, by omega, by omega, by omega, ?_⟩
        have nonempty : slice M buf len ≠ [] := by
          intro empty
          have := congrArg List.length empty
          simp only [slice, List.length_take, List.length_drop, List.length_nil] at this
          omega
        rw [← inv, adlerLoopM.eq_1 (s1, s2), if_neg nonempty, adler_slice_take,
          adler_slice_drop _ _ _ b0 (by omega), hK]
        simp only [Lib.upd_apply, Var.mk.injEq, String.reduceEq, ite_false, ite_true]
        congr 1
        simp only [adlerChunkM, ← hs, Adler32.A32_BASE]
  · rintro ⟨g, l⟩ ⟨hg, len, buf, s1, s2, hl, hb, h1, h2, l0', l1', b0, bfit, inv⟩ hgd
    simp only at hg hl hb h1 h2
    subst hg
    have zero : ¬ 0 < len := by
      refine guard_false (p := 0 < len) ?_ hgd
      tguard [hl]
    have emptySlice : slice M buf len = [] := by
      simp [slice, show len = 0 by omega]
    rw [emptySlice, adlerLoopM.eq_1, if_pos rfl] at inv
    tsteps [h1, h2]
    refine ⟨?_, by rw [← hM]; exact withMemory_self γ⟩
    simp only [adlerM, ← inv]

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

end Meaning_CountsMSpec_
end TinfP.Meaning
namespace TinfP.Meaning
namespace Meaning_FillMSpec_
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

def off (L : List Nat) (l : Nat) : Nat :=
  ((List.range l).map fun j => if j = 0 then 0 else countOf L j).sum

def F (L : List Nat) (m : Nat) : List Nat :=
  (List.range m).flatMap fun l => symsOfLength L (l + 1)

def pos (L : List Nat) (i : Nat) : Nat :=
  off L (L.getD i 0) + countOf (L.take i) (L.getD i 0)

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

theorem tinf_tinf_adler32_ok :
    LHL.WP.ProcWp (specContracts Tinf.Specs.library.table Tinf.Specs.contractTable) Tinf.IntermediateSpecs.TinfAdler32.contract Tinf.Specs.library.table "tinf_adler32" := by
  exact TinfP.Code.adler32_wp
