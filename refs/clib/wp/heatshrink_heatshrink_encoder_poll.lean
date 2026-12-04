set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvT_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_add]

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_vars (state : Globals) (c : List Int) :
    (withMemory state c).vars = state.vars := rfl

theorem withMemory_withMemory (state : Globals) (c d : List Int) :
    withMemory (withMemory state c) d = withMemory state d := by
  simp only [withMemory, Globals.putArr]
  congr 1; funext a; simp [upd]; split <;> rfl

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory]
  congr 1; funext a; simp only [upd]; split <;> simp_all

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_writeBlock_inside {contents cells : List Int} {base : Int} {offset : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (inside : offset < cells.length) :
    (writeBlock contents base cells)[base.toNat + offset]?.getD 0 = cells[offset]?.getD 0 := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock, List.append_assoc]
  rw [List.getElem?_append_right (by omega), prefixLength, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

theorem getD_writeBlock_outside {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells)[address]?.getD 0 = contents[address]?.getD 0 := by
  have takeLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock]
  rcases outside with below | above
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt below]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.length_append, takeLength, List.getElem?_drop]
    congr 2
    omega

theorem writeBlock_set {contents cells : List Int} {base : Int} {index : Nat} {value : Int}
    (inside : index < cells.length) (fits : base.toNat + cells.length ≤ contents.length) :
    writeBlock contents base (cells.set index value) =
      (writeBlock contents base cells).set (base.toNat + index) value := by
  have prefix_length : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  unfold writeBlock
  rw [List.length_set, List.append_assoc, List.append_assoc,
    List.set_append_right _ _ (by omega), prefix_length, Nat.add_sub_cancel_left,
    List.set_append_left _ _ inside]

/-- A store outside a written block commutes with writing it. -/
theorem set_writeBlock {contents cells : List Int} {base : Int} {address : Nat} {value : Int}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells).set address value =
      writeBlock (contents.set address value) base cells := by
  apply List.ext_getElem?
  intro index
  have prefixLength : min base.toNat contents.length = base.toNat := by omega
  simp only [writeBlock, List.getElem?_set, List.getElem?_append, List.length_append,
    List.length_take, List.length_set, List.getElem?_take, List.getElem?_drop, List.length_drop,
    prefixLength]
  repeat' split
  all_goals first | rfl | omega | (congr 2; omega)

theorem writeBlock_writeBlock {contents first second : List Int} {base : Int}
    (sameLength : first.length = second.length)
    (fits : base.toNat + first.length ≤ contents.length) :
    writeBlock (writeBlock contents base first) base second = writeBlock contents base second := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    rw [List.length_take]; omega
  have keepsPrefix : (writeBlock contents base first).take base.toNat = contents.take base.toNat := by
    unfold writeBlock
    rw [List.append_assoc, List.take_left' prefixLength]
  have keepsSuffix : (writeBlock contents base first).drop (base.toNat + second.length)
      = contents.drop (base.toNat + second.length) := by
    unfold writeBlock
    rw [List.drop_left' (by rw [List.length_append, prefixLength, sameLength]), sameLength]
  show (writeBlock contents base first).take base.toNat ++ second
      ++ (writeBlock contents base first).drop (base.toNat + second.length) = _
  rw [keepsPrefix, keepsSuffix]
  rfl

theorem writeBlock_region_self {state : Globals} {base length : Int}
    (valid : RegionValid state base length) :
    writeBlock (memory state) base (region state base length) = memory state := by
  obtain ⟨_, _, fits⟩ := valid
  have length_eq : (region state base length).length = length.toNat := by
    simp only [region, List.length_take, List.length_drop]
    omega
  unfold writeBlock
  rw [length_eq, List.append_assoc, region, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

theorem region_writeBlock_self {state : Globals} {base : Int} {cells : List Int}
    (fits : base.toNat + cells.length ≤ (memory state).length) :
    region (withMemory state (writeBlock (memory state) base cells)) base cells.length = cells := by
  have prefixLength : ((memory state).take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  rw [region, memory_withMemory, writeBlock, List.append_assoc, List.drop_left' prefixLength,
    Int.toNat_natCast, List.take_left' rfl]

/-- Two memories of the same length agreeing below `bound` give the same region below it. -/
theorem agreeBelow_region {left right : List Int} {bound base length : Int} (state : Globals)
    (agree : AgreeBelow left right bound) (nonneg : 0 ≤ base) (below : base + length ≤ bound) :
    region (withMemory state left) base length = region (withMemory state right) base length := by
  obtain ⟨sameLength, sameCells⟩ := agree
  simp only [region, memory_withMemory]
  apply List.ext_getElem
  · simp [sameLength]
  · intro index inLeft inRight
    simp only [List.getElem_take, List.getElem_drop]
    have cellBelow : ((base.toNat + index : Nat) : Int) < bound := by
      simp only [List.length_take, List.length_drop] at inLeft
      omega
    have := sameCells (base.toNat + index) cellBelow
    simp only [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_eq_getElem (by simp at inLeft; omega),
      List.getElem?_eq_getElem (by simp at inRight; omega)] at this
    exact this

theorem glob_put {g γ : GlobalState} {m X : List Int} (h : g = withMemory γ m) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" X } : GlobalState) = withMemory γ X := by
  subst h; simp [withMemory, Globals.putArr, Lib.upd_upd_same]

theorem mem_of_glob {g γ : GlobalState} {m : List Int} (h : g = withMemory γ m) :
    g.arrs "mem" = m := by
  have := congrArg memory h; rwa [memory_withMemory] at this

theorem encSize : Encoder.size = 1035 := by decide

theorem enc_cells_length (e : Enc) : e.cells.length = 11 + e.index.length + e.buffer.length := by
  simp [Enc.cells]; omega

theorem encOf_lengths {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    (encOf state hse).index.length = 512 ∧ (encOf state hse).buffer.length = 512 ∧
      (encOf state hse).cells = region state hse Encoder.size := by
  rcases block with ⟨-, baseNonnegative, sizeNonnegative, within⟩
  have sizeEq : Encoder.size.toNat = 1035 := by decide
  have regionLength : (region state hse Encoder.size).length = 1035 := by
    simp only [region, List.length_take, List.length_drop]
    omega
  unfold encOf
  generalize region state hse Encoder.size = cells at regionLength ⊢
  match cells, regionLength with
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: rest, length =>
    simp only [List.length_cons] at length
    have tail : (rest.drop 512).take 512 = rest.drop 512 := by
      rw [List.take_of_length_le]; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · simp [Enc.ofCells]; omega
    · simp [Enc.ofCells]; omega
    · simp only [Enc.cells, Enc.ofCells]
      simp only [show (523 : Nat) = 11 + 512 from rfl, ← List.drop_drop]
      simp [tail]

theorem encOf_putEnc {state : Globals} {hse : Int} {e : Enc}
    (block : EncoderBlock state hse) (index : e.index.length = 512)
    (buffer : e.buffer.length = 512) :
    encOf (putEnc state hse e) hse = e := by
  obtain ⟨_, base, -, fits⟩ := block
  have length : e.cells.length = 1035 := by simp [Enc.cells, index, buffer]
  rw [encSize] at fits
  have read : region (putEnc state hse e) hse Encoder.size = e.cells := by
    have := region_writeBlock_self (state := state) (base := hse) (cells := e.cells)
      (by rw [length]; omega)
    rw [length] at this
    rw [encSize]; exact this
  rw [encOf, read]
  cases e
  simp_all [Enc.ofCells, Enc.cells, List.take_of_length_le]

theorem putEncMem_encOf {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    putEncMem (memory state) hse (encOf state hse) = memory state := by
  have cells_eq := (encOf_lengths block).2.2
  unfold putEncMem
  rw [cells_eq]
  exact writeBlock_region_self block.2

theorem putEnc_encOf {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    putEnc state hse (encOf state hse) = state := by
  unfold putEnc; rw [putEncMem_encOf block, withMemory_self]

theorem add64_one {position : Int} (nonnegative : 0 ≤ position)
    (below : position + 1 < 18446744073709551616) :
    BV.binaryTotal 64 .add position 1 = position + 1 := by
  rw [bvT_add, show (2 : Int) ^ 64 = 18446744073709551616 by rfl]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emitBytes_writeBlock {contents cells bytes : List Int} {base buf outputSize : Int}
    (fits : base.toNat + cells.length ≤ contents.length)
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (counterApart : Disjoint base cells.length outputSize 1)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + bytes.length < 18446744073709551616)
    (bytesInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat + bytes.length ≤ contents.length)
    (bytesApart : Disjoint base cells.length (buf + contents.getD outputSize.toNat 0) bytes.length)
    (counterNotBytes : Disjoint outputSize 1 (buf + contents.getD outputSize.toNat 0) bytes.length)
    (baseNonneg : 0 ≤ base) :
    emitBytes (writeBlock contents base cells) buf outputSize bytes =
      writeBlock (emitBytes contents buf outputSize bytes) base cells := by
  induction bytes generalizing contents with
  | nil => rfl
  | cons value rest ih =>
    unfold Disjoint at counterApart bytesApart counterNotBytes
    simp only [List.length_cons] at countRange bytesInside bytesApart counterNotBytes
    have counterOutside : outputSize.toNat < base.toNat ∨ base.toNat + cells.length ≤ outputSize.toNat := by
      omega
    have positionOutside : (buf + contents.getD outputSize.toNat 0).toNat < base.toNat ∨
        base.toNat + cells.length ≤ (buf + contents.getD outputSize.toNat 0).toNat := by
      omega
    have positionNotCounter : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat := by
      omega
    have emitLength : (emitByte contents buf outputSize value).length = contents.length := by
      simp only [emitByte, List.length_set]
    have emitCounter : (emitByte contents buf outputSize value).getD outputSize.toNat 0 =
        contents.getD outputSize.toNat 0 + 1 := by
      simp only [emitByte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne positionNotCounter,
        List.getElem?_set_self counterInside.2, Option.getD_some]
      exact add64_one countRange.1 (by omega)
    have stepCommutes : emitByte (writeBlock contents base cells) buf outputSize value =
        writeBlock (emitByte contents buf outputSize value) base cells := by
      unfold emitByte
      dsimp only
      have hr : (writeBlock contents base cells).getD outputSize.toNat 0 =
          contents.getD outputSize.toNat 0 := by
        simp only [List.getD_eq_getElem?_getD]; exact getD_writeBlock_outside fits counterOutside
      rw [hr, set_writeBlock fits counterOutside,
        set_writeBlock (by rw [List.length_set]; exact fits) positionOutside]
    show emitBytes (emitByte (writeBlock contents base cells) buf outputSize value) buf outputSize rest =
      writeBlock (emitBytes (emitByte contents buf outputSize value) buf outputSize rest) base cells
    rw [stepCommutes]
    apply ih <;> simp only [emitLength, emitCounter, Disjoint] <;> omega

theorem emitBytes_append (c : List Int) (buf os : Int) (l1 l2 : List Int) :
    emitBytes c buf os (l1 ++ l2) = emitBytes (emitBytes c buf os l1) buf os l2 := by
  induction l1 generalizing c with
  | nil => rfl
  | cons v rest ih => exact ih _

theorem emitBytes_length (c : List Int) (buf os : Int) (l : List Int) :
    (emitBytes c buf os l).length = c.length := by
  induction l generalizing c with
  | nil => rfl
  | cons v rest ih => rw [emitBytes, ih]; simp [emitByte]

/-- One `emitByte`: the counter advances, the byte lands at the old counter. -/
theorem emitByte_effect {contents : List Int} {buf outputSize value : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + 1 < 18446744073709551616)
    (byteInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat < contents.length)
    (apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat) :
    let after := emitByte contents buf outputSize value
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + 1 ∧
      after.getD start 0 = BV.norm 8 value ∧
      ∀ address : Nat, address ≠ outputSize.toNat → address ≠ start →
        after.getD address 0 = contents.getD address 0 := by
  intro after start
  have counted : BV.binaryTotal 64 .add (contents.getD outputSize.toNat 0) 1 =
      contents.getD outputSize.toNat 0 + 1 := add64_one countRange.1 countRange.2
  simp only [after, start, emitByte, counted]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne apart,
      List.getElem?_set_self counterInside.2]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using byteInside.2)]
    rfl
  · intro address notCounter notStart
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm notStart),
      List.getElem?_set_ne (Ne.symm notCounter), ← List.getD_eq_getElem?_getD]

theorem emitBytes_effect {contents bytes : List Int} {buf outputSize : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + bytes.length < 18446744073709551616)
    (bytesInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat + bytes.length ≤ contents.length)
    (counterNotBytes : Disjoint outputSize 1 (buf + contents.getD outputSize.toNat 0) bytes.length) :
    let after := emitBytes contents buf outputSize bytes
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + bytes.length ∧
      (after.drop start).take bytes.length = bytes.map (BV.norm 8) ∧
      ∀ address : Nat, address ≠ outputSize.toNat →
        (address < start ∨ start + bytes.length ≤ address) →
        after.getD address 0 = contents.getD address 0 := by
  induction bytes generalizing contents with
  | nil =>
      intro after start
      refine ⟨rfl, by simp [after, emitBytes], by simp, fun _ _ _ => rfl⟩
  | cons value rest ih =>
      intro after start
      unfold Disjoint at counterNotBytes
      simp only [List.length_cons] at countRange bytesInside counterNotBytes ⊢
      push_cast at countRange counterNotBytes ⊢
      have apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat := by
        omega
      obtain ⟨length₁, counter₁, byte₁, frame₁⟩ :=
        emitByte_effect (value := value) counterInside (by omega) (by omega) apart
      obtain ⟨length₂, counter₂, block₂, frame₂⟩ :=
        @ih (emitByte contents buf outputSize value) (by omega) (by rw [counter₁]; omega)
          (by rw [counter₁]; omega) (by unfold Disjoint; rw [counter₁]; omega)
      have next : (buf + (emitByte contents buf outputSize value).getD outputSize.toNat 0).toNat =
          start + 1 := by
        rw [counter₁]; simp only [start]; omega
      rw [next] at block₂ frame₂
      have atStart : after.getD start 0 = BV.norm 8 value := by
        rw [← byte₁]
        exact frame₂ start (by simp only [start]; omega) (Or.inl (by omega))
      have startInside : start < after.length := by
        simp only [after, emitBytes]; rw [length₂, length₁]; simp only [start]; omega
      refine ⟨by simp only [after, emitBytes]; rw [length₂, length₁], ?_, ?_, ?_⟩
      · simp only [after, emitBytes]; rw [counter₂, counter₁]; omega
      · rw [List.drop_eq_getElem_cons startInside, List.take_succ_cons, List.map_cons]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem startInside] at atStart
        simp only [Option.getD_some] at atStart
        rw [atStart]
        exact congrArg _ block₂
      · intro address notCounter outside
        have notStart : address ≠ start := by omega
        rw [← frame₁ address notCounter notStart]
        exact frame₂ address notCounter (by omega)

theorem store_seq_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr} {c : Cmd}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : WpD F Γ c Q ⟨g', σ.loc⟩) : WpD F Γ (.seq (.store "mem" idx val) c) Q σ := by
  refine WpD.store_seq hi hv h0 hlt ?_
  rw [updArr_def, hg']; exact k

theorem store_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : Q (.ok ⟨g', σ.loc⟩)) : WpD F Γ (.store "mem" idx val) Q σ := by
  refine WpD.store hi hv h0 hlt ?_
  rw [updArr_def, hg']; exact k

end HS
namespace HS
open LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem bvx_norm (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := by
  simp only [BV.norm, Lib.val_ofVal]

theorem bvx_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bvx_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]

theorem bvx_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]

theorem bvx_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

theorem bvx_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := by
  simp only [BV.relation, Lib.bvCmp_ult]

theorem bvx_val_range {w : Nat} (x : BitVec w) : 0 ≤ LHL.BV.val x ∧ LHL.BV.val x < 2 ^ w := by
  have bound := x.isLt
  refine ⟨Int.natCast_nonneg _, ?_⟩
  change ((x.toNat : Nat) : Int) < 2 ^ w
  exact_mod_cast bound

theorem bvx_norm_range (w : Nat) (v : Int) : 0 ≤ BV.norm w v ∧ BV.norm w v < 2 ^ w :=
  bvx_val_range _

theorem bvx_apply_range {w : Nat} {op : BvBinOp} {a b v : Int}
    (h : BvBinOp.apply w op a b = .ok v) : 0 ≤ v ∧ v < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply, Except.ok.injEq] at h <;> (try split at h) <;>
    first | (subst h; exact bvx_val_range _) | (simp at h; done) |
      (simp only [Except.ok.injEq] at h; subst h; exact bvx_val_range _)

theorem bvx_range (w : Nat) (op : BvBinOp) (a b : Int) :
    0 ≤ BV.binaryTotal w op a b ∧ BV.binaryTotal w op a b < 2 ^ w := by
  have positive : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  unfold BV.binaryTotal
  rcases h : BvBinOp.apply w op a b with k | v
  · exact ⟨Int.le_refl 0, positive⟩
  · exact bvx_apply_range h

namespace Format

/-- The eight bits of a byte, most significant first. -/
def byteBits (byte : Int) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun shift => byte.toNat.testBit shift

/-- The bits of a byte stream, each byte most significant bit first. -/
def streamBits (bytes : List Int) : List Bool := bytes.flatMap byteBits

/-- The low `width` bits of `value`, most significant first. -/
def natBits (width value : Nat) : List Bool :=
  (List.range width).reverse.map value.testBit

theorem byteBits_natBits {byte : Int} (nonneg : 0 ≤ byte) (below : byte < 256) :
    byteBits byte = natBits 8 byte.toNat := by
  simp [byteBits, natBits, List.range_succ]

theorem natBits_length (width value : Nat) : (natBits width value).length = width := by
  simp [natBits]

end Format
section EncFactsSection
open HS.Format LHL.Bench.Clib.Heatshrink.IntermediateSpecs.EncoderModel

/-- The number of bits already placed in `current_byte`: those above
`bit_index`. -/
def encBitsFilled (bitIndex : Int) : Nat := 7 - Nat.log2 bitIndex.toNat

/-- The bits already placed in `current_byte`, in order. -/
def encPendingBits (e : Enc) : List Bool :=
  (byteBits e.currentByte).take (encBitsFilled e.bitIndex)

theorem shl_one_PushBitsSpec {i : Nat} (hi : i < 8) : BV.binaryTotal 32 .shl 1 i = 2 ^ i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | decide | omega

theorem and_two_pow_ne_zero_PushBitsSpec (n i : Nat) : n &&& 2 ^ i ≠ 0 ↔ n.testBit i = true := by
  constructor
  · intro nonzero
    obtain ⟨k, set⟩ := Nat.exists_testBit_of_ne_zero nonzero
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at set
    obtain ⟨bit, rfl⟩ := set
    exact bit
  · intro bit zero
    have := congrArg (fun m => m.testBit i) zero
    simp [Nat.testBit_and, bit] at this

/-- The loop's test reads bit `i` of `bits`. -/
theorem bitTest_iff_PushBitsSpec {bits : Int} (bitsRange : 0 ≤ bits ∧ bits < 256) {i : Nat} (hi : i < 8) :
    BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 i) ≠ 0 ↔ bits.toNat.testBit i = true := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, bits = n := ⟨bits.toNat, by omega⟩
  have below : n < 2 ^ 32 := by omega
  have powBelow : 2 ^ i < 4294967296 := Nat.pow_lt_pow_right (by decide) (by omega : i < 32)
  have powInt : ((2 : Int) ^ i % 4294967296).toNat = 2 ^ i := by
    rw [show (2 : Int) ^ i = ((2 ^ i : Nat) : Int) by simp]
    generalize 2 ^ i = power at powBelow ⊢
    omega
  rw [shl_one_PushBitsSpec hi, bvx_and]
  have hn : ((n : Int) % 2 ^ 32).toNat = n := by omega
  rw [hn, show (2 : Int) ^ 32 = 4294967296 from rfl, powInt]
  have := and_two_pow_ne_zero_PushBitsSpec n i
  constructor
  · intro h; exact this.1 (fun h0 => h (by rw [h0]; rfl))
  · intro h h0; exact this.2 h (by exact_mod_cast h0)

theorem or_byte_PushBitsSpec {n m : Nat} (nBelow : n < 256) (mBelow : m < 256) :
    BV.binaryTotal 8 .or n m = ((n ||| m : Nat) : Int) := by
  rw [bvx_or]
  have hn : ((n : Int) % 2 ^ 8).toNat = n := by omega
  have hm : ((m : Int) % 2 ^ 8).toNat = m := by omega
  rw [hn, hm]

/-- Shifting the bit index right: the next bit down, or 0 past the last one. -/
theorem lshr_pow_PushBitsSpec {shift : Nat} (below : shift < 8) :
    BV.binaryTotal 8 .lshr ((2 ^ shift : Nat) : Int) 1 =
      if shift = 0 then 0 else ((2 ^ (shift - 1) : Nat) : Int) := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | decide | omega

theorem filled_pow_PushBitsSpec {shift : Nat} (below : shift < 8) :
    encBitsFilled ((2 ^ shift : Nat) : Int) = 7 - shift := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | decide | omega

/-- Setting bit `shift` (and nothing above it) adds one bit to the bits above it. -/
theorem take_byteBits_PushBitsSpec {n m shift : Nat} (below : shift < 8)
    (high : ∀ k, shift < k → m.testBit k = n.testBit k) :
    (byteBits (m : Int)).take (8 - shift) =
      (byteBits (n : Int)).take (7 - shift) ++ [m.testBit shift] := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | omega | simp [byteBits, high]

/-- The bits filled in a partial byte, `encPendingBits` on its two fields. -/
def pend_PushBitsSpec (current bitIndex : Int) : List Bool :=
  (byteBits current).take (encBitsFilled bitIndex)

/-- What `EncWf` says of the partial byte. -/
def LoopWf_PushBitsSpec (current bitIndex : Int) : Prop :=
  0 ≤ current ∧ current < 256 ∧ EncBitIndex bitIndex ∧ current % (2 * bitIndex) = 0

/-- One pass places bit `i` of `bits` after the filled bits; when the bit index runs out,
the byte is full and pushed. -/
theorem pass_spec_PushBitsSpec {bits current bitIndex : Int} {i : Nat}
    (bitsRange : 0 ≤ bits ∧ bits < 256) (hi : i < 8) (wf : LoopWf_PushBitsSpec current bitIndex) :
    let current' := if BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 i) ≠ 0 then
        BV.binaryTotal 8 .or current bitIndex else current
    let bitIndex' := BV.binaryTotal 8 .lshr bitIndex 1
    0 ≤ current' ∧ current' < 256 ∧
      (bitIndex' = 0 → byteBits current' = pend_PushBitsSpec current bitIndex ++ [bits.toNat.testBit i]) ∧
      (bitIndex' ≠ 0 → LoopWf_PushBitsSpec current' bitIndex' ∧
        pend_PushBitsSpec current' bitIndex' = pend_PushBitsSpec current bitIndex ++ [bits.toNat.testBit i]) := by
  obtain ⟨low, high, ⟨shift, shiftBelow, rfl⟩, aligned⟩ := wf
  obtain ⟨n, rfl⟩ : ∃ n : Nat, current = n := ⟨current.toNat, by omega⟩
  have nBelow : n < 256 := by omega
  have powBelow : 2 ^ shift < 256 := Nat.pow_lt_pow_right (by decide) shiftBelow
  have powCast : (2 : Int) ^ shift = ((2 ^ shift : Nat) : Int) := by simp
  have alignedNat : n % 2 ^ (shift + 1) = 0 := by
    rw [powCast, show (2 : Int) * ((2 ^ shift : Nat) : Int) = ((2 ^ (shift + 1) : Nat) : Int) by
      simp [Nat.pow_succ, Int.mul_comm]] at aligned
    exact_mod_cast aligned
  have clear : ∀ k, k ≤ shift → n.testBit k = false := by
    intro k below
    have bit := Nat.testBit_mod_two_pow n (shift + 1) k
    simp [alignedNat] at bit
    exact bit (by omega)
  simp only [bitTest_iff_PushBitsSpec bitsRange hi, powCast, or_byte_PushBitsSpec nBelow powBelow]
  generalize bits.toNat.testBit i = bit
  obtain ⟨m, current', mBelow, mBits⟩ : ∃ m : Nat,
      (if bit = true then ((n ||| 2 ^ shift : Nat) : Int) else n) = m ∧ m < 256 ∧
        ∀ k, m.testBit k = (n.testBit k || (bit && decide (shift = k))) := by
    cases bit
    · exact ⟨n, by simp, nBelow, by simp⟩
    · refine ⟨n ||| 2 ^ shift, by simp,
        Nat.or_lt_two_pow (show n < 2 ^ 8 from nBelow) (show 2 ^ shift < 2 ^ 8 from powBelow), ?_⟩
      intro k
      simp [Nat.testBit_or, Nat.testBit_two_pow]
  have high : ∀ k, shift < k → m.testBit k = n.testBit k := by
    intro k above
    simp [mBits, show decide (shift = k) = false by simp; omega]
  have low : m.testBit shift = bit := by simp [mBits, clear shift (Nat.le_refl _)]
  have filled := take_byteBits_PushBitsSpec shiftBelow high
  rw [current', lshr_pow_PushBitsSpec shiftBelow]
  refine ⟨by omega, by omega, ?_⟩
  rcases shift with _ | shift
  · simp only [if_true]
    refine ⟨fun _ => ?_, fun nonzero => absurd rfl nonzero⟩
    rw [pend_PushBitsSpec, filled_pow_PushBitsSpec shiftBelow, ← low, ← filled, List.take_of_length_le (by simp [byteBits])]
  · have powPos : 0 < 2 ^ shift := Nat.two_pow_pos shift
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    refine ⟨fun zero => by omega, fun _ => ⟨⟨by omega, by omega, ⟨shift, by omega, by simp⟩, ?_⟩, ?_⟩⟩
    · have mAligned : m % 2 ^ (shift + 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases below : k < shift + 1
        · simp [below, mBits, clear k (by omega), show decide (shift + 1 = k) = false by simp; omega]
        · simp [below]
      rw [show (2 : Int) * ((2 ^ shift : Nat) : Int) = ((2 ^ (shift + 1) : Nat) : Int) by
        simp [Nat.pow_succ, Int.mul_comm]]
      exact_mod_cast mAligned
    · simp only [pend_PushBitsSpec, filled_pow_PushBitsSpec shiftBelow, filled_pow_PushBitsSpec (by omega : shift < 8)]
      rw [low] at filled
      simpa [show 8 - (shift + 1) = 7 - shift by omega] using filled

theorem streamBits_length_PushBitsSpec (bytes : List Int) : (streamBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
      simp only [streamBits, List.flatMap_cons, List.length_append] at ih ⊢
      simp [byteBits, ih]
      omega

theorem pend_length_PushBitsSpec (current bitIndex : Int) : (pend_PushBitsSpec current bitIndex).length ≤ 7 := by
  simp only [pend_PushBitsSpec, encBitsFilled, List.length_take]
  omega

theorem natBits_succ_PushBitsSpec (width value : Nat) :
    natBits (width + 1) value = value.testBit width :: natBits width value := by
  simp [natBits, List.range_succ]

theorem loopWf_reset_PushBitsSpec : LoopWf_PushBitsSpec 0 128 := ⟨by decide, by decide, ⟨7, by decide, by decide⟩, by decide⟩

/-- `count` passes append the low `count` bits of `bits`, most significant first, to the
bits pushed and filled. -/
theorem loop_spec_PushBitsSpec {bits : Int} (bitsRange : 0 ≤ bits ∧ bits < 256) :
    ∀ (count : Nat) (current bitIndex : Int) (pushed : List Int), count ≤ 8 →
      LoopWf_PushBitsSpec current bitIndex →
      let result := pushBitsLoop bits count current bitIndex pushed
      ∃ emitted : List Int, result.2.2 = pushed ++ emitted ∧ ByteString emitted ∧
        streamBits emitted ++ pend_PushBitsSpec result.1 result.2.1 =
          pend_PushBitsSpec current bitIndex ++ natBits count bits.toNat ∧
        LoopWf_PushBitsSpec result.1 result.2.1
  | 0, current, bitIndex, pushed, _, wf =>
      ⟨[], by simp [pushBitsLoop], by simp [ByteString],
        by simp [pushBitsLoop, natBits, streamBits], wf⟩
  | count + 1, current, bitIndex, pushed, below, wf => by
      obtain ⟨low, high, zeroCase, nonzeroCase⟩ := pass_spec_PushBitsSpec bitsRange (i := count) (by omega) wf
      simp only [pushBitsLoop]
      split
      · rename_i zero
        obtain ⟨emitted, pushedEq, bytes, bitsEq, wf'⟩ :=
          loop_spec_PushBitsSpec bitsRange count 0 128 _ (by omega) loopWf_reset_PushBitsSpec
        refine ⟨_ :: emitted, by rw [pushedEq, List.append_assoc, List.singleton_append], ?_, ?_, wf'⟩
        · intro value member
          rcases List.mem_cons.1 member with rfl | rest
          · exact ⟨low, high⟩
          · exact bytes value rest
        · have reset : pend_PushBitsSpec 0 128 = [] := by decide
          rw [reset, List.nil_append] at bitsEq
          simp only [streamBits, List.flatMap_cons] at bitsEq ⊢
          rw [List.append_assoc, bitsEq, zeroCase zero, natBits_succ_PushBitsSpec, List.append_assoc]
          rfl
      · rename_i nonzero
        obtain ⟨wf', pendEq⟩ := nonzeroCase nonzero
        obtain ⟨emitted, pushedEq, bytes, bitsEq, wf''⟩ :=
          loop_spec_PushBitsSpec bitsRange count _ _ pushed (by omega) wf'
        refine ⟨emitted, pushedEq, bytes, ?_, wf''⟩
        rw [bitsEq, pendEq, natBits_succ_PushBitsSpec, List.append_assoc]
        rfl

theorem pushBits_spec {e : Enc} {count bits : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ 8) (bitsRange : 0 ≤ bits ∧ bits < 256) :
    let step := pushBits e count bits
    streamBits step.2 ++ (encPendingBits step.1) = (encPendingBits e) ++ natBits count.toNat bits.toNat ∧
      step.2.length ≤ 1 ∧ ByteString step.2 ∧
      step.1 = { e with currentByte := step.1.currentByte, bitIndex := step.1.bitIndex } ∧
      EncWf step.1 := by
  obtain ⟨indexLength, bufferLength, bufferBytes, inputLow, inputHigh, scanLow, matchLow, matchHigh,
    scanBound, outgoingLow, outgoingHigh, countLow, countHigh, flags, stateLow, stateHigh,
    currentLow, currentHigh, bitIndex, aligned, indexSound⟩ := wf
  unfold pushBits
  split
  · rename_i whole
    obtain ⟨rfl, emptyByte⟩ := whole
    have empty : (encPendingBits e) = [] := by
      simp only [encPendingBits, emptyByte, show encBitsFilled 0x80 = 0 from rfl, List.take_zero]
    refine ⟨?_, by simp, ?_, rfl, ⟨indexLength, bufferLength, bufferBytes, inputLow, inputHigh,
      scanLow, matchLow, matchHigh, scanBound, outgoingLow, outgoingHigh, countLow, countHigh,
      flags, stateLow, stateHigh, currentLow, currentHigh, bitIndex, aligned, indexSound⟩⟩
    · simp [empty, streamBits, byteBits_natBits bitsRange.1 bitsRange.2]
    · intro value member
      simp at member
      subst member
      exact bitsRange
  · obtain ⟨emitted, pushedEq, bytes, bitsEq, current', currentHigh', bitIndex', aligned'⟩ :=
      loop_spec_PushBitsSpec bitsRange count.toNat e.currentByte e.bitIndex [] (by omega)
        ⟨currentLow, currentHigh, bitIndex, aligned⟩
    generalize pushBitsLoop bits count.toNat e.currentByte e.bitIndex [] = result at *
    obtain ⟨current, bitIndex, pushed⟩ := result
    dsimp only at pushedEq bitsEq current' currentHigh' bitIndex' aligned' ⊢
    simp only [List.nil_append] at pushedEq
    subst pushedEq
    have lengths := congrArg List.length bitsEq
    simp only [List.length_append, streamBits_length_PushBitsSpec, natBits_length] at lengths
    have := pend_length_PushBitsSpec current bitIndex
    have := pend_length_PushBitsSpec e.currentByte e.bitIndex
    refine ⟨bitsEq, by omega, bytes, rfl, ⟨indexLength, bufferLength, bufferBytes, inputLow,
      inputHigh, scanLow, matchLow, matchHigh, scanBound, outgoingLow, outgoingHigh, countLow,
      countHigh, flags, stateLow, stateHigh, current', currentHigh', bitIndex', aligned',
      indexSound⟩⟩

theorem norm_range_EncAdvanceWf (width : Nat) (value : Int) :
    0 ≤ BV.norm width value ∧ BV.norm width value < 2 ^ width := by
  exact bvx_norm_range width value

theorem binaryTotal_range_EncAdvanceWf (width : Nat) (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal width op left right ∧ BV.binaryTotal width op left right < 2 ^ width := by
  exact bvx_range width op left right

theorem norm8_eq_EncAdvanceWf {value : Int} (low : 0 ≤ value) (high : value < 256) :
    BV.norm 8 value = value := by
  simp only [bvx_norm, Int.reducePow]; omega

theorem norm16_eq_EncAdvanceWf {value : Int} (low : 0 ≤ value) (high : value < 65536) :
    BV.norm 16 value = value := by
  simp only [bvx_norm, Int.reducePow]; omega

theorem add16_eq_EncAdvanceWf {left right : Int} (leftLow : 0 ≤ left) (rightLow : 0 ≤ right)
    (fits : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

theorem sub16_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

theorem sub8_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 256) : BV.binaryTotal 8 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

theorem sub64_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 18446744073709551616) :
    BV.binaryTotal 64 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

/-- The room test of the yield states: a full buffer never passes it. -/
theorem below_of_ult_EncAdvanceWf {count bufSize : Int} (le : count ≤ bufSize)
    (room : BV.relation 64 .ult count bufSize = true) : count < bufSize := by
  simp only [bvx_ult, Int.reducePow, decide_eq_true_eq] at room
  omega

theorem norm8_range_EncAdvanceWf (value : Int) : 0 ≤ BV.norm 8 value ∧ BV.norm 8 value < 256 := by
  simpa using norm_range_EncAdvanceWf 8 value

theorem binaryTotal16_range_EncAdvanceWf (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal 16 op left right ∧ BV.binaryTotal 16 op left right < 65536 := by
  simpa using binaryTotal_range_EncAdvanceWf 16 op left right

/-- `EncWf` without its conditions on `state`, which a pass overwrites. -/
def WfCore_EncAdvanceWf (e : Enc) : Prop :=
  e.index.length = 512 ∧ e.buffer.length = 512 ∧ ByteString e.buffer ∧
    0 ≤ e.inputSize ∧ e.inputSize ≤ 256 ∧
    0 ≤ e.matchScanIndex ∧ 0 ≤ e.matchLength ∧ e.matchLength ≤ 16 ∧
    e.matchScanIndex + e.matchLength ≤ e.inputSize ∧
    0 ≤ e.outgoingBits ∧ e.outgoingBits < 65536 ∧
    0 ≤ e.outgoingBitsCount ∧ e.outgoingBitsCount ≤ 8 ∧
    (e.flags = 0 ∨ e.flags = 1) ∧
    0 ≤ e.currentByte ∧ e.currentByte < 256 ∧ EncBitIndex e.bitIndex ∧
    e.currentByte % (2 * e.bitIndex) = 0

theorem encWfCore_EncAdvanceWf {e : Enc} (wf : EncWf e) : WfCore_EncAdvanceWf e := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, _, _, byteLow, byteHigh, single,
    aligned, _⟩ := wf
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, byteLow, byteHigh, single, aligned⟩

theorem encWfSound_EncAdvanceWf {e : Enc} (wf : EncWf e)
    (searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH) : IndexSound e :=
  wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 searching

theorem encWf_of_core_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x)
    (stateRange : 0 ≤ x.state ∧ x.state ≤ 9)
    (sound : Encoder.SEARCH ≤ x.state ∧ x.state ≤ Encoder.YIELD_BR_LENGTH → IndexSound x) :
    EncWf x := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, byteLow, byteHigh, single,
    aligned⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, stateRange.1, stateRange.2, byteLow,
    byteHigh, single, aligned, sound⟩

/-- Storing a state number keeps the encoder well formed, the index sound if the
state searches. -/
theorem encWf_store_EncAdvanceWf {x : Enc} {next : Int} (core : WfCore_EncAdvanceWf x)
    (nextRange : 0 ≤ next ∧ next ≤ 9)
    (sound : Encoder.SEARCH ≤ next ∧ next ≤ Encoder.YIELD_BR_LENGTH → IndexSound x) :
    EncWf { x with state := BV.norm 8 next } := by
  have stored : BV.norm 8 next = next := norm8_eq_EncAdvanceWf nextRange.1 (by omega)
  apply encWf_of_core_EncAdvanceWf (x := { x with state := BV.norm 8 next }) core
  · show 0 ≤ BV.norm 8 next ∧ BV.norm 8 next ≤ 9
    rw [stored]
    exact nextRange
  · show Encoder.SEARCH ≤ BV.norm 8 next ∧ BV.norm 8 next ≤ Encoder.YIELD_BR_LENGTH → IndexSound x
    rw [stored]
    exact sound

/-- New outgoing bits keep the encoder well formed. -/
theorem wfCore_outgoing_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x) {bits count : Int}
    (bitsRange : 0 ≤ bits ∧ bits < 65536) (countRange : 0 ≤ count ∧ count ≤ 8) :
    WfCore_EncAdvanceWf { x with outgoingBits := bits, outgoingBitsCount := count } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, _, _, _, _, rest⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsRange.1, bitsRange.2, countRange.1, countRange.2, rest⟩

/-- A new scan position and match length inside the input keep the encoder well
formed. -/
theorem wfCore_scan_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x) {scan length position : Int}
    (scanLow : 0 ≤ scan) (lengthRange : 0 ≤ length ∧ length ≤ 16)
    (scanEnd : scan + length ≤ x.inputSize) :
    WfCore_EncAdvanceWf { x with matchScanIndex := scan, matchLength := length, matchPos := position } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, _, _, _, _, rest⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthRange.1,
    lengthRange.2, scanEnd, rest⟩

/-- A new outgoing bit count keeps the encoder well formed. -/
theorem encWf_count_EncAdvanceWf {x : Enc} (wf : EncWf x) {count : Int}
    (countRange : 0 ≤ count ∧ count ≤ 8) : EncWf { x with outgoingBitsCount := count } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, _, _, rest⟩ := wf
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countRange.1, countRange.2, rest⟩

theorem byteString_writeBlock_EncAdvanceWf {contents cells : List Int} (old : ByteString contents)
    (new : ByteString cells) (base : Int) : ByteString (writeBlock contents base cells) := by
  intro value member
  simp only [writeBlock, List.mem_append] at member
  rcases member with (kept | written) | kept
  · exact old value (List.mem_of_mem_take kept)
  · exact new value written
  · exact old value (List.mem_of_mem_drop kept)

theorem norm8_getD_EncAdvanceWf {values : List Int} (bytes : ByteString values) (position : Nat) :
    BV.norm 8 (values.getD position 0) = values.getD position 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases entry : values[position]? with
  | none => rfl
  | some value =>
      have byte := bytes value (List.mem_of_getElem? entry)
      exact norm8_eq_EncAdvanceWf byte.1 byte.2

/-- `prevOccurrence` points back to the same byte, or ends the chain. -/
theorem prevOccurrence_sound_EncAdvanceWf {buffer : List Int} (bytes : ByteString buffer)
    (position : Nat) :
    prevOccurrence buffer position = 0xFFFF ∨
      (0 ≤ prevOccurrence buffer position ∧ prevOccurrence buffer position < position ∧
        buffer.getD (prevOccurrence buffer position).toNat 0 = buffer.getD position 0) := by
  unfold prevOccurrence
  dsimp only
  split
  · rename_i earlier found
    have member := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    simp only [List.mem_reverse, List.mem_range] at member
    simp only [decide_eq_true_eq, norm8_getD_EncAdvanceWf bytes] at same
    right
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact ⟨by omega, by omega, same⟩
  · left
    rfl

theorem doIndexing_wf_EncAdvanceWf {e : Enc} (core : WfCore_EncAdvanceWf e) :
    WfCore_EncAdvanceWf (doIndexing e) ∧ IndexSound (doIndexing e) := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, rest⟩ := core
  have indexEnd : BV.binaryTotal 16 .add 256 e.inputSize = 256 + e.inputSize :=
    add16_eq_EncAdvanceWf (by decide) sizeLow (by omega)
  refine ⟨⟨?_, bufferLength, bytes, sizeLow, sizeHigh, rest⟩, ?_⟩
  · simp only [doIndexing, indexEnd, writeBlock]
    simp
    omega
  · intro position below
    change (position : Int) < 256 + e.inputSize at below
    have entry : (doIndexing e).index.getD position 0 = prevOccurrence e.buffer position := by
      simp only [doIndexing, indexEnd, writeBlock]
      rw [List.getD_eq_getElem?_getD]
      simp only [Int.toNat_zero, List.take_zero, List.nil_append]
      have inside : position < (256 + e.inputSize).toNat := by omega
      rw [List.getElem?_append_left (by simpa using inside)]
      simp [List.getElem?_range inside]
    rw [entry]
    exact prevOccurrence_sound_EncAdvanceWf bytes position

theorem saveBacklog_wf_EncAdvanceWf {e : Enc} (core : WfCore_EncAdvanceWf e) : WfCore_EncAdvanceWf (saveBacklog e) := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, rest⟩ := core
  have remEq : BV.binaryTotal 16 .sub 256 e.matchScanIndex = 256 - e.matchScanIndex :=
    sub16_eq_EncAdvanceWf scanLow (by omega) (by decide)
  have fromEq : BV.binaryTotal 64 .sub 256 (256 - e.matchScanIndex) = e.matchScanIndex := by
    rw [sub64_eq_EncAdvanceWf (by omega) (by omega) (by decide)]
    omega
  have shiftEq : BV.binaryTotal 16 .add 256 (256 - e.matchScanIndex) = 512 - e.matchScanIndex := by
    rw [add16_eq_EncAdvanceWf (by decide) (by omega) (by omega)]
    omega
  have sizeEq : BV.binaryTotal 16 .sub e.inputSize e.matchScanIndex =
      e.inputSize - e.matchScanIndex := sub16_eq_EncAdvanceWf scanLow (by omega) (by omega)
  simp only [saveBacklog, remEq, fromEq, shiftEq, sizeEq]
  refine ⟨indexLength, ?_, ?_, ?_, ?_, Int.le_refl 0, lengthLow, lengthHigh, ?_, rest⟩
  · simp only [writeBlock]
    simp
    omega
  · refine byteString_writeBlock_EncAdvanceWf bytes ?_ 0
    intro value member
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 member
    exact norm8_range_EncAdvanceWf _
  · show 0 ≤ e.inputSize - e.matchScanIndex
    omega
  · show e.inputSize - e.matchScanIndex ≤ 256
    omega
  · show 0 + e.matchLength ≤ e.inputSize - e.matchScanIndex
    omega

theorem pushBits_wf_EncAdvanceWf {e : Enc} {count bits : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ 8) (bitsRange : 0 ≤ bits ∧ bits < 256) :
    let step := pushBits e count bits
    EncWf step.1 ∧ step.1.state = e.state ∧ step.1.flags = e.flags ∧
      step.1.outgoingBitsCount = e.outgoingBitsCount ∧ step.2.length ≤ 1 ∧ ByteString step.2 := by
  obtain ⟨_, length, bytes, frame, stepWf⟩ := pushBits_spec wf countRange bitsRange
  have state := congrArg Enc.state frame
  have flags := congrArg Enc.flags frame
  have sameCount := congrArg Enc.outgoingBitsCount frame
  exact ⟨stepWf, state, flags, sameCount, length, bytes⟩

theorem pushLiteralByte_wf_EncAdvanceWf {e : Enc} (wf : EncWf e) :
    let step := pushLiteralByte e
    EncWf step.1 ∧ step.1.state = e.state ∧ step.1.flags = e.flags ∧ step.2.length ≤ 1 ∧
      ByteString step.2 := by
  unfold pushLiteralByte
  obtain ⟨stepWf, state, flags, _, length, bytes⟩ :=
    pushBits_wf_EncAdvanceWf (count := 8) wf (by decide) (norm8_range_EncAdvanceWf _)
  exact ⟨stepWf, state, flags, length, bytes⟩

theorem pushOutgoingBits_wf_EncAdvanceWf {e : Enc} (wf : EncWf e) :
    let result := pushOutgoingBits e
    EncWf result.2.1 ∧ result.2.1.state = e.state ∧ result.2.1.flags = e.flags ∧
      result.2.2.length ≤ 1 ∧ ByteString result.2.2 := by
  have countLow : 0 ≤ e.outgoingBitsCount := (encWfCore_EncAdvanceWf wf).2.2.2.2.2.2.2.2.2.2.2.1
  have countHigh : e.outgoingBitsCount ≤ 8 := (encWfCore_EncAdvanceWf wf).2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold pushOutgoingBits
  simp only [show ¬ 8 < e.outgoingBitsCount by omega, if_false]
  split
  · have pushed := pushBits_wf_EncAdvanceWf wf (count := e.outgoingBitsCount)
      (bits := BV.norm 8 e.outgoingBits) ⟨countLow, countHigh⟩ (norm8_range_EncAdvanceWf _)
    generalize pushBits e e.outgoingBitsCount (BV.norm 8 e.outgoingBits) = step at pushed
    obtain ⟨e', bytes⟩ := step
    obtain ⟨stepWf, state, flags, sameCount, length, bytes⟩ := pushed
    dsimp only at state flags sameCount length bytes ⊢
    refine ⟨?_, state, flags, length, bytes⟩
    rw [sameCount, sub8_eq_EncAdvanceWf countLow (Int.le_refl e.outgoingBitsCount) (by omega), Int.sub_self]
    exact encWf_count_EncAdvanceWf stepWf (by decide)
  · exact ⟨wf, rfl, rfl, by simp, fun _ absurd => by simp at absurd⟩

/-- What a pass gives the poll's loop: the encoder well formed, the bytes within
the room left, the flag untouched. -/
def Passed_EncAdvanceWf (e next : Enc) (count bufSize : Int) (bytes : List Int) : Prop :=
  EncWf next ∧ count + bytes.length ≤ bufSize ∧ ByteString bytes ∧ next.flags = e.flags

theorem noBytes_EncAdvanceWf : ByteString [] := fun _ absurd => by simp at absurd

theorem search_wf_EncAdvanceWf {e : Enc} {found : Option (Int × Int)} (wf : EncWf e)
    (searching : e.state = Encoder.SEARCH) (matched : MatchFound e found) :
    EncWf { (stStepSearch e found).2 with state := BV.norm 8 (stStepSearch e found).1 } ∧
      (stStepSearch e found).2.flags = e.flags := by
  have core := encWfCore_EncAdvanceWf wf
  obtain ⟨_, _, _, _, _, scanLow, lengthLow, _, scanEnd, _⟩ := id core
  have sound : IndexSound e := encWfSound_EncAdvanceWf wf (by rw [searching]; decide)
  unfold stStepSearch
  dsimp only
  generalize BV.binaryTotal 8 .and e.flags Encoder.FLAG_IS_FINISHING = finishing
  generalize limitEq : (if finishing ≠ 0 then (1 : Int) else 16) = limit
  have limitLow : 1 ≤ limit := by
    split at limitEq <;> omega
  split
  · split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.FLUSH_BITS) core (by decide)
        (fun outside => absurd outside (by decide)), rfl⟩
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SAVE_BACKLOG) core (by decide)
        (fun outside => absurd outside (by decide)), rfl⟩
  · rename_i notExhausted
    rcases found with _ | ⟨distance, length⟩
    · dsimp only
      rw [add16_eq_EncAdvanceWf scanLow (by decide) (by omega)]
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT)
        (wfCore_scan_EncAdvanceWf core (scan := e.matchScanIndex + 1) (length := 0) (position := e.matchPos)
          (by omega) (by decide) (by omega)) (by decide) (fun _ => sound), rfl⟩
    · obtain ⟨_, _, lengthLow', lengthMax, _⟩ := matched
      have fits : length ≤ 16 ∧ e.matchScanIndex + length ≤ e.inputSize := by
        unfold searchMaxLength at lengthMax
        split at lengthMax
        · rw [norm16_eq_EncAdvanceWf (by omega) (by omega)] at lengthMax
          omega
        · omega
      dsimp only
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT)
        (wfCore_scan_EncAdvanceWf core (length := length) (position := distance) scanLow ⟨by omega, fits.1⟩
          fits.2) (by decide) (fun _ => sound), rfl⟩

theorem yieldTagBit_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_TAG_BIT) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldTagBit e count bufSize).2.1 with
        state := BV.norm 8 (stYieldTagBit e count bufSize).1 }
      count bufSize (stYieldTagBit e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldTagBit
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    split
    · have pushed := pushBits_wf_EncAdvanceWf wf (count := 1) (bits := LITERAL_MARKER) (by decide) (by decide)
      generalize pushBits e 1 LITERAL_MARKER = step at pushed
      obtain ⟨e', bytes⟩ := step
      obtain ⟨stepWf, stepState, flags, _, length, bytes⟩ := pushed
      dsimp only at stepWf stepState flags length bytes ⊢
      have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_LITERAL) (encWfCore_EncAdvanceWf stepWf) (by decide)
        (fun _ => stepSound), by omega, bytes, flags⟩
    · have pushed := pushBits_wf_EncAdvanceWf wf (count := 1) (bits := BACKREF_MARKER) (by decide) (by decide)
      generalize pushBits e 1 BACKREF_MARKER = step at pushed
      obtain ⟨e', bytes⟩ := step
      obtain ⟨stepWf, stepState, flags, _, length, bytes⟩ := pushed
      dsimp only at stepWf stepState flags length bytes ⊢
      have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX)
        (wfCore_outgoing_EncAdvanceWf (encWfCore_EncAdvanceWf stepWf) (count := 8)
          (binaryTotal16_range_EncAdvanceWf .sub e'.matchPos 1)
          (by decide)) (by decide) (fun _ => stepSound), by omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldLiteral_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_LITERAL) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldLiteral e count bufSize).2.1 with
        state := BV.norm 8 (stYieldLiteral e count bufSize).1 }
      count bufSize (stYieldLiteral e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldLiteral
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushLiteralByte_wf_EncAdvanceWf wf
    generalize pushLiteralByte e = step at pushed
    obtain ⟨e', bytes⟩ := step
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SEARCH) (encWfCore_EncAdvanceWf stepWf) (by decide)
      (fun _ => stepSound), by omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_LITERAL) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldBrIndex_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_BR_INDEX) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldBrIndex e count bufSize).2.1 with
        state := BV.norm 8 (stYieldBrIndex e count bufSize).1 }
      count bufSize (stYieldBrIndex e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldBrIndex
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushOutgoingBits_wf_EncAdvanceWf wf
    generalize pushOutgoingBits e = result at pushed
    obtain ⟨sent, e', bytes⟩ := result
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX) (encWfCore_EncAdvanceWf stepWf) (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH)
        (wfCore_outgoing_EncAdvanceWf (encWfCore_EncAdvanceWf stepWf) (count := 4)
          (binaryTotal16_range_EncAdvanceWf .sub e'.matchLength 1)
          (by decide)) (by decide) (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldBrLength_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_BR_LENGTH) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldBrLength e count bufSize).2.1 with
        state := BV.norm 8 (stYieldBrLength e count bufSize).1 }
      count bufSize (stYieldBrLength e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldBrLength
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushOutgoingBits_wf_EncAdvanceWf wf
    generalize pushOutgoingBits e = result at pushed
    obtain ⟨sent, e', bytes⟩ := result
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    have core := encWfCore_EncAdvanceWf stepWf
    split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH) core (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
    · obtain ⟨_, _, _, _, sizeHigh, scanLow, lengthLow, _, scanEnd, _⟩ := id core
      rw [add16_eq_EncAdvanceWf scanLow lengthLow (by omega)]
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SEARCH)
        (wfCore_scan_EncAdvanceWf core (scan := e'.matchScanIndex + e'.matchLength) (length := 0)
          (position := e'.matchPos) (by omega) (by decide) (by omega)) (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem encAdvance_wf {e next : Enc} {bytes : List Int} {count bufSize : Int}
    (wf : EncWf e) (advance : EncAdvance count bufSize e next bytes)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    EncWf next ∧ count + bytes.length ≤ bufSize ∧ ByteString bytes ∧ next.flags = e.flags := by
  have empty : count + (([] : List Int).length : Int) ≤ bufSize := by simpa using countRange.2
  cases advance with
  | filled _ =>
      obtain ⟨core, sound⟩ := doIndexing_wf_EncAdvanceWf (encWfCore_EncAdvanceWf wf)
      refine ⟨encWf_of_core_EncAdvanceWf (x := { doIndexing e with state := Encoder.SEARCH }) core ?_
        (fun _ => sound), empty, noBytes_EncAdvanceWf, rfl⟩
      show 0 ≤ Encoder.SEARCH ∧ Encoder.SEARCH ≤ 9
      decide
  | search searching matched =>
      obtain ⟨stepWf, flags⟩ := search_wf_EncAdvanceWf wf searching matched
      exact ⟨stepWf, empty, noBytes_EncAdvanceWf, flags⟩
  | yieldTagBit state => exact yieldTagBit_wf_EncAdvanceWf wf state countRange
  | yieldLiteral state => exact yieldLiteral_wf_EncAdvanceWf wf state countRange
  | yieldBrIndex state => exact yieldBrIndex_wf_EncAdvanceWf wf state countRange
  | yieldBrLength state => exact yieldBrLength_wf_EncAdvanceWf wf state countRange
  | saveBacklog _ =>
      exact ⟨encWf_store_EncAdvanceWf (saveBacklog_wf_EncAdvanceWf (encWfCore_EncAdvanceWf wf)) (by decide)
        (fun outside => absurd outside (by decide)), empty, noBytes_EncAdvanceWf, rfl⟩

/-- The encoder with its state set to `DONE` or `FLUSH_BITS` stays well formed:
neither is a search state, so the index need not be sound. -/
theorem wf_with_final_state_FlushWf {e : Enc} (wf : EncWf e) {s : Int}
    (hs : s = Encoder.DONE ∨ s = Encoder.FLUSH_BITS) :
    EncWf { e with state := BV.norm 8 s } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, _⟩ := wf
  have norm : BV.norm 8 s = s := by rcases hs with rfl | rfl <;> decide
  simp only [EncWf, norm]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, h17, h18,
    h19, h20, ?_⟩ <;> rcases hs with rfl | rfl <;>
    simp [Encoder.DONE, Encoder.FLUSH_BITS, Encoder.SEARCH, Encoder.YIELD_BR_LENGTH]

theorem flush_wf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stFlushBitBuffer e count bufSize
    EncWf { step.2.1 with state := BV.norm 8 step.1 } ∧ count + step.2.2.length ≤ bufSize ∧
      ByteString step.2.2 ∧ step.2.1.flags = e.flags := by
  intro step
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, byte0, byte1, -⟩ := id wf
  simp only [step, stFlushBitBuffer]
  split
  · exact ⟨wf_with_final_state_FlushWf wf (.inl rfl), by simp; omega, by simp [ByteString], rfl⟩
  · split
    · rename_i ult
      have lt : count < bufSize := by
        rcases Int.lt_or_eq_of_le countRange.2 with h | h
        · exact h
        · subst h; simp [bvx_ult] at ult
      exact ⟨wf_with_final_state_FlushWf wf (.inl rfl), by simp; omega,
        by simp [ByteString, byte0, byte1], rfl⟩
    · exact ⟨wf_with_final_state_FlushWf wf (.inr rfl), by simp; omega, by simp [ByteString], rfl⟩

end EncFactsSection
end HS
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem enc_len {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512) :
    (g.arrs "mem").length = (memory γ).length := by
  rw [mem_of_glob hg, putEncMem, writeBlock_length]
  rw [enc_cells_length, hl.1, hl.2]; have := blk.2.2.2; rw [encSize] at this; simpa using this

theorem enc_rd {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (k : Nat) (hk : k < 1035) :
    (g.arrs "mem")[(hse + k).toNat]?.getD 0 = e.cells[k]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [mem_of_glob hg, putEncMem, show (hse + k).toNat = hse.toNat + k by have := blk.2.1; omega]
  exact getD_writeBlock_inside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
    (by rw [enc_cells_length, hl.1, hl.2]; omega)

theorem enc_set_7 (e : Enc) (v : Int) : { e with state := v }.cells = e.cells.set 7 v := by
  simp [Enc.cells]

theorem enc_fields {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512) :
    (g.arrs "mem").length = (memory γ).length ∧
    (g.arrs "mem")[(hse + 0).toNat]?.getD 0 = e.inputSize ∧
    (g.arrs "mem")[hse.toNat]?.getD 0 = e.inputSize ∧
    (g.arrs "mem")[(hse + 1).toNat]?.getD 0 = e.matchScanIndex ∧
    (g.arrs "mem")[(hse + 2).toNat]?.getD 0 = e.matchLength ∧
    (g.arrs "mem")[(hse + 3).toNat]?.getD 0 = e.matchPos ∧
    (g.arrs "mem")[(hse + 4).toNat]?.getD 0 = e.outgoingBits ∧
    (g.arrs "mem")[(hse + 5).toNat]?.getD 0 = e.outgoingBitsCount ∧
    (g.arrs "mem")[(hse + 6).toNat]?.getD 0 = e.flags ∧
    (g.arrs "mem")[(hse + 7).toNat]?.getD 0 = e.state ∧
    (g.arrs "mem")[(hse + 8).toNat]?.getD 0 = e.currentByte ∧
    (g.arrs "mem")[(hse + 9).toNat]?.getD 0 = e.bitIndex := by
  have h0 := blk.2.1
  refine ⟨enc_len hg blk hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Enc.cells] using enc_rd hg blk hl 0 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 0 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 1 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 2 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 3 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 4 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 5 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 6 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 7 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 8 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 9 (by omega)

theorem ex_agree_refl (a : List Int) (t : Int) : AgreeBelow a a t := ⟨rfl, fun _ _ => rfl⟩

theorem ex_agree_trans {a b c : List Int} {t : Int} (h1 : AgreeBelow a b t) (h2 : AgreeBelow b c t) :
    AgreeBelow a c t :=
  ⟨h1.1.trans h2.1, fun x hx => (h1.2 x hx).trans (h2.2 x hx)⟩

theorem ex_agree_set {a b : List Int} {t : Int} (h : AgreeBelow a b t) (i : Nat) (v : Int) :
    AgreeBelow (a.set i v) (b.set i v) t := by
  refine ⟨by simp only [List.length_set, h.1], fun x hx => ?_⟩
  have := h.2 x hx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, h.1] at this ⊢
  split
  · rfl
  · exact this

theorem ex_agree_wb {a b : List Int} {t s : Int} (c : List Int) (h : AgreeBelow a b t)
    (fit : s.toNat + c.length ≤ a.length) :
    AgreeBelow (writeBlock a s c) (writeBlock b s c) t := by
  have fitb : s.toNat + c.length ≤ b.length := by rw [← h.1]; exact fit
  refine ⟨by rw [writeBlock_length fit, writeBlock_length fitb, h.1], fun x hx => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases hin : s.toNat ≤ x ∧ x < s.toNat + c.length
  · obtain ⟨k, rfl⟩ : ∃ k, x = s.toNat + k := ⟨x - s.toNat, by omega⟩
    rw [getD_writeBlock_inside fit (by omega), getD_writeBlock_inside fitb (by omega)]
  · rw [getD_writeBlock_outside fit (by omega), getD_writeBlock_outside fitb (by omega)]
    have := h.2 x hx
    simpa only [List.getD_eq_getElem?_getD] using this

theorem ex_agree_emit {a b : List Int} {t buf os : Int} (h : AgreeBelow a b t)
    (hos0 : 0 ≤ os) (hos : os < t) (l : List Int) :
    AgreeBelow (emitBytes a buf os l) (emitBytes b buf os l) t := by
  induction l generalizing a b with
  | nil => exact h
  | cons v rest ih =>
    apply ih
    have hpos : a.getD os.toNat 0 = b.getD os.toNat 0 := h.2 os.toNat (by omega)
    unfold emitByte
    dsimp only
    rw [hpos]
    exact ex_agree_set (ex_agree_set h _ _) _ _

theorem ex_putEnc_state (X : List Int) (hse : Int) (e : Enc) (v : Int)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) (fit : hse.toNat + 1035 ≤ X.length) :
    (putEncMem X hse e).set (hse.toNat + 7) v = putEncMem X hse { e with state := v } := by
  unfold putEncMem
  rw [show ({ e with state := v } : Enc).cells = e.cells.set 7 v from enc_set_7 e v,
    writeBlock_set (by rw [enc_cells_length, hl.1, hl.2]; omega)
    (by rw [enc_cells_length, hl.1, hl.2]; omega)]

theorem ex_putEnc_putEnc (X : List Int) (hse : Int) (e e' : Enc)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hl' : e'.index.length = 512 ∧ e'.buffer.length = 512) (fit : hse.toNat + 1035 ≤ X.length) :
    putEncMem (putEncMem X hse e) hse e' = putEncMem X hse e' := by
  unfold putEncMem
  exact writeBlock_writeBlock (by rw [enc_cells_length, enc_cells_length, hl.1, hl.2, hl'.1, hl'.2])
    (by rw [enc_cells_length, hl.1, hl.2]; omega)

/-- The fixed layout of a poll call. -/
def exPollLayout (γ : GlobalState) (hse buf bufSize os : Int) : Prop :=
  1 ≤ hse ∧ hse + 1035 ≤ γ.vars "heap_top" ∧ 1 ≤ buf ∧ buf + bufSize ≤ γ.vars "heap_top" ∧
  1 ≤ os ∧ os + 1 ≤ γ.vars "heap_top" ∧ γ.vars "heap_top" ≤ (memory γ).length ∧
  0 < bufSize ∧ bufSize < 18446744073709551616 ∧
  (hse + 1035 ≤ buf ∨ buf + bufSize ≤ hse) ∧ (hse + 1035 ≤ os ∨ os + 1 ≤ hse) ∧
  (buf + bufSize ≤ os ∨ os + 1 ≤ buf)

/-- The output area after `p` was pushed in this poll, the rest of memory as on entry. -/
def exO (γ : GlobalState) (buf os : Int) (p : List Int) : List Int :=
  emitBytes ((memory γ).set os.toNat 0) buf os p

theorem exO_facts {γ : GlobalState} {hse buf bufSize os : Int} {p : List Int}
    (L : exPollLayout γ hse buf bufSize os) (hp : (p.length : Int) ≤ bufSize) :
    (exO γ buf os p).length = (memory γ).length ∧
    (exO γ buf os p).getD os.toNat 0 = p.length ∧
    ∀ a : Nat, a ≠ os.toNat → (a < buf.toNat ∨ buf.toNat + p.length ≤ a) →
      (exO γ buf os p).getD a 0 = (memory γ).getD a 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L
  have hc : ((memory γ).set os.toNat 0).getD os.toNat 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  obtain ⟨l1, l2, -, l4⟩ := emitBytes_effect (contents := (memory γ).set os.toNat 0) (bytes := p)
    (buf := buf) (outputSize := os) ⟨by omega, by rw [List.length_set]; omega⟩
    (by rw [hc]; omega) (by rw [hc, List.length_set]; omega) (by rw [hc]; unfold Disjoint; omega)
  rw [hc] at l2 l4
  refine ⟨by rw [exO, l1, List.length_set], by rw [exO, l2]; simp, fun a ha hout => ?_⟩
  rw [exO, l4 a ha (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (Ne.symm ha)]

theorem ex_emit_putEnc {γ : GlobalState} {hse buf bufSize os : Int} {X b : List Int} {e : Enc}
    (L : exPollLayout γ hse buf bufSize os) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hX : X.length = (memory γ).length) (hc0 : 0 ≤ X.getD os.toNat 0)
    (hcb : X.getD os.toNat 0 + b.length ≤ bufSize) :
    emitBytes (putEncMem X hse e) buf os b = putEncMem (emitBytes X buf os b) hse e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L
  unfold putEncMem
  have hcl : e.cells.length = 1035 := by rw [enc_cells_length, hl.1, hl.2]
  exact emitBytes_writeBlock (by rw [hcl]; omega) ⟨by omega, by omega⟩
    (by unfold Disjoint; rw [hcl]; omega) ⟨hc0, by omega⟩ ⟨by omega, by omega⟩
    (by unfold Disjoint; rw [hcl]; omega) (by unfold Disjoint; omega) (by omega)

/-- What the invariant's memory says about the current globals. -/
theorem ex_poll_facts {γ : GlobalState} {hse buf bufSize os : Int} {p M : List Int} {e : Enc}
    (L : exPollLayout γ hse buf bufSize os) (hp : (p.length : Int) ≤ bufSize)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hM : AgreeBelow M (putEncMem (exO γ buf os p) hse e) (γ.vars "heap_top")) :
    M.length = (memory γ).length ∧ M.getD os.toNat 0 = p.length ∧
    EncoderBlock (withMemory γ M) hse ∧ encOf (withMemory γ M) hse = e := by
  obtain ⟨Ol, Oc, Oo⟩ := exO_facts (p := p) L hp
  have L' := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L'
  have hcl : e.cells.length = 1035 := by rw [enc_cells_length, hl.1, hl.2]
  have hPl : (putEncMem (exO γ buf os p) hse e).length = (memory γ).length := by
    unfold putEncMem; rw [writeBlock_length (by rw [hcl, Ol]; omega), Ol]
  have hMl : M.length = (memory γ).length := hM.1.trans hPl
  have blkM : EncoderBlock (withMemory γ M) hse := ⟨h1, by omega, by rw [encSize]; omega,
    by rw [memory_withMemory, hMl, encSize]; omega⟩
  refine ⟨hMl, ?_, blkM, ?_⟩
  · rw [hM.2 os.toNat (by omega)]
    unfold putEncMem
    rw [List.getD_eq_getElem?_getD, getD_writeBlock_outside (by rw [hcl, Ol]; omega) (by omega),
      ← List.getD_eq_getElem?_getD, Oc]
  · have blkX : EncoderBlock (withMemory γ (exO γ buf os p)) hse := ⟨h1, by omega, by rw [encSize]; omega,
      by rw [memory_withMemory, Ol, encSize]; omega⟩
    have := encOf_putEnc blkX hl.1 hl.2
    rw [putEnc, memory_withMemory, withMemory_withMemory] at this
    unfold encOf at this ⊢
    rw [agreeBelow_region γ hM (by omega) (by rw [encSize]; omega)]
    exact this

theorem ex_step_out {γ : GlobalState} {hse buf bufSize os : Int} {p M b : List Int} {e e1 : Enc} (v : Int)
    (L : exPollLayout γ hse buf bufSize os) (hpb : (p.length : Int) + b.length ≤ bufSize)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hl1 : e1.index.length = 512 ∧ e1.buffer.length = 512)
    (hM : AgreeBelow M (putEncMem (exO γ buf os p) hse e) (γ.vars "heap_top")) :
    AgreeBelow ((emitBytes (putEncMem M hse e1) buf os b).set (hse.toNat + 7) v)
      (putEncMem (exO γ buf os (p ++ b)) hse { e1 with state := v }) (γ.vars "heap_top") := by
  obtain ⟨hMl, hMc, -, -⟩ := ex_poll_facts L (by omega) hl hM
  obtain ⟨Ol, Oc, -⟩ := exO_facts (p := p) L (by omega)
  have L' := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L'
  rw [ex_emit_putEnc L hl1 hMl (by rw [hMc]; omega) (by rw [hMc]; exact hpb),
    ex_putEnc_state (emitBytes M buf os b) _ _ _ hl1 (by rw [emitBytes_length, hMl]; omega)]
  have hA := ex_agree_emit hM (buf := buf) (os := os) (by omega) (by omega) b
  rw [ex_emit_putEnc L hl (by rw [Ol]) (by rw [Oc]; omega) (by rw [Oc]; exact hpb), exO,
    ← emitBytes_append, ← exO] at hA
  have hB := ex_agree_wb (s := hse) ({ e1 with state := v } : Enc).cells hA
    (by rw [emitBytes_length, hMl, enc_cells_length]; simp only [hl1.1, hl1.2]; omega)
  have hOl : (exO γ buf os (p ++ b)).length = (memory γ).length := by rw [exO, emitBytes_length, List.length_set]
  rw [show writeBlock (putEncMem (exO γ buf os (p ++ b)) hse e) hse ({ e1 with state := v } : Enc).cells =
      putEncMem (putEncMem (exO γ buf os (p ++ b)) hse e) hse { e1 with state := v } from rfl,
    ex_putEnc_putEnc (exO γ buf os (p ++ b)) hse e { e1 with state := v } hl hl1 (by rw [hOl]; omega)] at hB
  exact hB

theorem ex_step_agree {γ : GlobalState} {hse buf bufSize os : Int} {p M C : List Int} {e e1 : Enc} (v : Int)
    (L : exPollLayout γ hse buf bufSize os) (hp : (p.length : Int) ≤ bufSize)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hl1 : e1.index.length = 512 ∧ e1.buffer.length = 512)
    (hM : AgreeBelow M (putEncMem (exO γ buf os p) hse e) (γ.vars "heap_top"))
    (hC : AgreeBelow C (putEncMem M hse e1) (γ.vars "heap_top")) :
    AgreeBelow (C.set (hse.toNat + 7) v)
      (putEncMem (exO γ buf os p) hse { e1 with state := v }) (γ.vars "heap_top") := by
  obtain ⟨hMl, hMc, -, -⟩ := ex_poll_facts L hp hl hM
  obtain ⟨Ol, Oc, -⟩ := exO_facts (p := p) L hp
  have L' := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L'
  have hB := ex_agree_wb (s := hse) e1.cells hM (by rw [hMl, enc_cells_length, hl1.1, hl1.2]; omega)
  rw [show writeBlock (putEncMem (exO γ buf os p) hse e) hse e1.cells =
      putEncMem (putEncMem (exO γ buf os p) hse e) hse e1 from rfl,
    ex_putEnc_putEnc (exO γ buf os p) _ _ _ hl hl1 (by rw [Ol]; omega)] at hB
  have hT := ex_agree_set (ex_agree_trans hC hB) (hse.toNat + 7) v
  rw [ex_putEnc_state (exO γ buf os p) _ _ _ hl1 (by rw [Ol]; omega)] at hT
  exact hT

theorem ex_target {γ : GlobalState} {hse buf bufSize os : Int} {p : List Int} {e : Enc}
    (L : exPollLayout γ hse buf bufSize os) (hp : (p.length : Int) ≤ bufSize)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) :
    emitBytes ((putEncMem (memory γ) hse e).set os.toNat 0) buf os p =
      putEncMem (exO γ buf os p) hse e := by
  have L' := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L'
  have hcl : e.cells.length = 1035 := by rw [enc_cells_length, hl.1, hl.2]
  have hs : (putEncMem (memory γ) hse e).set os.toNat 0 = putEncMem ((memory γ).set os.toNat 0) hse e := by
    unfold putEncMem; rw [set_writeBlock (by rw [hcl]; omega) (by rw [hcl]; omega)]
  have hc : ((memory γ).set os.toNat 0).getD os.toNat 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  rw [hs, ex_emit_putEnc L hl (by rw [List.length_set]) (by rw [hc]; omega) (by rw [hc]; omega)]
  rfl

/-- What every non-returning branch of a poll pass leaves. -/
def exPollMid (γ : GlobalState) (hse buf bufSize os : Int) (e : Enc) (p : List Int) (σ : State) : Prop :=
  ∃ (e' : Enc) (b M2 : List Int), σ.glob = withMemory γ M2 ∧ σ.loc "hse" = hse ∧
    σ.loc "output_size" = os ∧ σ.loc "out_buf_size" = bufSize ∧ σ.loc "in_state" = e.state ∧
    EncoderModel.EncAdvance p.length bufSize e e' b ∧
    AgreeBelow M2 (putEncMem (exO γ buf os (p ++ b)) hse e') (γ.vars "heap_top")

theorem ex_poll_store {F : ProcTable} {Γ : Contracts} {Q' : Exit → Prop} {σ : State} {γ : GlobalState}
    {hse buf bufSize os : Int} {e e' : Enc} {p b X : List Int} {val : Expr} {v : Int}
    (L : exPollLayout γ hse buf bufSize os) (hX : X.length = (memory γ).length)
    (hg : σ.glob = withMemory γ X) (lh : σ.loc "hse" = hse) (lo : σ.loc "output_size" = os)
    (lb : σ.loc "out_buf_size" = bufSize) (li : σ.loc "in_state" = e.state)
    (hv : evalExpr val σ = .ok v) (hadv : EncoderModel.EncAdvance p.length bufSize e e' b)
    (hag : AgreeBelow (X.set (hse.toNat + 7) v) (putEncMem (exO γ buf os (p ++ b)) hse e')
      (γ.vars "heap_top")) :
    WpD F Γ (.store "mem" (V "hse" + 7) val) (onOk (exPollMid γ hse buf bufSize os e p) Q') σ := by
  have L' := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3⟩ := L'
  refine store_g (i := hse + 7) (v := v) (g' := withMemory γ (X.set (hse + 7).toNat v))
    (by wp_eval [lh]) hv (by omega)
    (by rw [mem_of_glob hg, hX]; omega) (by rw [← mem_of_glob hg]; exact glob_put hg) ?_
  refine ⟨e', b, X.set (hse + 7).toNat v, rfl, lh, lo, lb, li, hadv, ?_⟩
  rw [show (hse + 7).toNat = hse.toNat + 7 by omega]; exact hag

macro "ex_cast8" : tactic =>
  `(tactic| first | rfl | (wp_eval; done) | (wp_eval; rw [bvN_def]; rfl) | (wp_eval; simp only [bvN_def]; rfl))

theorem encoderPoll_wp :
    ProcWp CT EncoderPoll.contract PT "heatshrink_encoder_poll" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderPoll.contract, ReturnSpec.toContract, EncoderPoll.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os
    obtain ⟨⟨blk, wf⟩, hb1, ho1, hbs0, hoa, ⟨⟨hcap, htop0, htop⟩, hbt⟩, hbtop, hostop⟩ := hpre
    obtain ⟨⟨hb0, hbs0', hbfit⟩, ⟨ho0, -, hofit⟩, ⟨-, hbs64⟩, hpd⟩ := hoa
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, encSize] at hpd
    obtain ⟨⟨d1, d2⟩, d3, -⟩ := hpd
    rw [encSize] at hbt
    have hcap' : γ.vars "mem_cap" = ((memory γ).length : Int) := hcap
    have L : exPollLayout γ hse buf bufSize os :=
      ⟨blk.1, hbt, hb1, hbtop, ho1, hostop, by omega, hbs0, hbs64, d1, d2, d3⟩
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    clear hl0
    simp only [heatshrink_encoder_poll, heatshrink_encoder_pollBody]
    wp_if hz
    · exfalso; have := blk.1; omega
    refine WpD.skip_seq ?_
    wp_if hz2
    · exfalso; omega
    refine WpD.skip_seq ?_
    refine store_seq_g (i := os) (v := 0) (g' := withMemory γ ((memory γ).set os.toNat 0))
      (by wp_eval) (by wp_eval) ho0 (by show os.toNat < (memory γ).length; omega)
      (glob_put (withMemory_self γ).symm) ?_
    wp_while_framed (fun τ => ∃ (e : Enc) (p M : List Int), τ.glob = withMemory γ M ∧ EncWf e ∧
      (p.length : Int) ≤ bufSize ∧
      (∀ fe fp r, EncoderModel.EncRun bufSize e p fe fp r →
        EncoderModel.EncRun bufSize (encOf γ hse) [] fe fp r) ∧
      AgreeBelow M (putEncMem (exO γ buf os p) hse e) (γ.vars "heap_top"))
    case init =>
      refine ⟨encOf γ hse, [], (memory γ).set os.toNat 0, rfl, wf, by simp; omega, fun _ _ _ h => h, ?_⟩
      rw [← ex_target L (by simp; omega) hl, putEncMem_encOf blk]
      exact ex_agree_refl _ _
    case guard => intro τ _ _; exact ⟨_, rfl⟩
    case exit => intro τ _ _ hb; simp [evalBExpr] at hb
    case body =>
      intro τ ⟨e, p, M, hgM, wfe, hp, hrun, hM⟩ hA _
      have lhse : τ.loc "hse" = hse := by have := hA.loc "hse" rfl; wp_eval at this; exact this
      have lbuf : τ.loc "out_buf" = buf := by have := hA.loc "out_buf" rfl; wp_eval at this; exact this
      have lbs : τ.loc "out_buf_size" = bufSize := by
        have := hA.loc "out_buf_size" rfl; wp_eval at this; exact this
      have los : τ.loc "output_size" = os := by have := hA.loc "output_size" rfl; wp_eval at this; exact this
      clear hA
      have hle : e.index.length = 512 ∧ e.buffer.length = 512 := ⟨wfe.1, wfe.2.1⟩
      obtain ⟨hMl, hMc, blkM, hencM⟩ := ex_poll_facts L hp hle hM
      have hgE : withMemory γ M = putEnc (withMemory γ M) hse e := by
        have := (putEnc_encOf blkM).symm; rwa [hencM] at this
      obtain ⟨-, -, -, -, -, -, -, -, -, h7f, -⟩ := enc_fields hgE blkM hle
      have fitb := blk.2.2.2; rw [encSize] at fitb
      have h1 := blk.1
      refine WpD.lassign_seq (v := e.state) (by
        wp_eval [lhse, hgM, h7f]
        refine ⟨by omega, ?_⟩
        rw [mem_of_glob rfl, hMl]; omega) ?_
      refine WpD.seq (exPollMid γ hse buf bufSize os e p) ?_ ?_
      · wp_if s0
        · refine WpD.retv (v := 0) rfl ?_
          simp only [onOk_ret, returning_post_ret_some]
          exact ⟨e, p, M, hrun _ _ _ (EncoderModel.EncRun.notFull (by simp only [Encoder.NOT_FULL]; simpa using s0)), hgM,
            by rw [ex_target L hp hle]; exact hM⟩
        have arena : ∀ k : Int, k ≤ 256 → EncoderArena (withMemory γ M) hse k := fun k hk =>
          ⟨⟨by rw [memory_withMemory, hMl]; exact hcap', htop0, by show γ.vars "heap_top" + k ≤ γ.vars "mem_cap"; omega⟩,
            by rw [encSize]; exact hbt⟩
        have rdy : EncoderReady (withMemory γ M) hse := ⟨blkM, by rw [hencM]; exact wfe⟩
        have oa : OutputArea (withMemory γ M) hse Encoder.size buf bufSize os := by
          refine ⟨⟨hb0, hbs0', by rw [memory_withMemory, hMl]; exact hbfit⟩,
            ⟨ho0, by omega, by rw [memory_withMemory, hMl]; exact hofit⟩, ⟨hbs0', hbs64⟩, ?_⟩
          simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
            forall_eq_or_imp, forall_eq, encSize]
          exact ⟨⟨d1, d2⟩, d3, fun _ h => h.elim, trivial⟩
        have hcellG : cell (withMemory γ M) os = p.length := by
          unfold cell; rw [memory_withMemory]; exact hMc
        have hPl : ∀ e1 : Enc, e1.index.length = 512 ∧ e1.buffer.length = 512 →
            (putEncMem M hse e1).length = (memory γ).length := fun e1 hl1 => by
          unfold putEncMem
          rw [writeBlock_length (by rw [enc_cells_length, hl1.1, hl1.2, hMl]; omega), hMl]
        wp_if s1
        · have hs1 : e.state = Encoder.FILLED := by simp only [Encoder.FILLED]; simpa using s1
          have adv := EncoderModel.EncAdvance.filled (count := p.length) (bufSize := bufSize) hs1
          obtain ⟨wf1, -, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderDoIndexing.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse]
            exact ⟨rdy, arena 256 (Int.le_refl _)⟩
          case post =>
          intro γ' h
          simp only [EncoderDoIndexing.spec, calleeEntry_def, updLocal_glob, hgM, memory_withMemory,
            withMemory_withMemory, lhse, hencM, withMemory_vars] at h
          obtain ⟨C, rfl, hC⟩ := h
          refine ex_poll_store (e' := { EncoderModel.doIndexing e with state := Encoder.SEARCH }) (b := []) (X := C) (v := 2)
            L (hC.1.trans (hPl _ ⟨wf1.1, wf1.2.1⟩)) rfl (by wp_eval [lhse]) (by wp_eval [los]) (by wp_eval [lbs]) (by wp_eval)
            (by wp_eval) adv ?_
          · rw [List.append_nil]
            exact ex_step_agree 2 L hp hle ⟨wf1.1, wf1.2.1⟩ hM hC
        wp_if s2
        · have hs : e.state = Encoder.SEARCH := by simp only [Encoder.SEARCH]; simpa using s2
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hIS⟩ := id wfe
          wp_call
          case pre =>
            simp only [EncoderStStepSearch.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse]
            exact ⟨rdy, by rw [hencM]; exact hIS ⟨by rw [hs]; exact Int.le_refl _, by rw [hs]; decide⟩, arena 1 (by omega)⟩
          case post =>
          intro r γ' h
          simp only [EncoderStStepSearch.spec, calleeEntry_def, updLocal_glob, hgM, memory_withMemory,
            withMemory_withMemory, lhse, hencM, withMemory_vars] at h
          obtain ⟨found, C, hmf, rfl, rfl, hC⟩ := h
          have adv := EncoderModel.EncAdvance.search (count := p.length) (bufSize := bufSize) hs hmf
          obtain ⟨wfn, -, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          refine ex_poll_store (b := []) (X := C) (v := BV.norm 8 (EncoderModel.stStepSearch e found).1)
            L (hC.1.trans (hPl _ ⟨wfn.1, wfn.2.1⟩)) rfl (by wp_eval [lhse]) (by wp_eval [los]) (by wp_eval [lbs])
            (by wp_eval) (by ex_cast8) adv ?_
          rw [List.append_nil]
          exact ex_step_agree _ L hp hle ⟨wfn.1, wfn.2.1⟩ hM hC
        wp_if s3
        · have hs : e.state = Encoder.YIELD_TAG_BIT := by simp only [Encoder.YIELD_TAG_BIT]; simpa using s3
          have adv := EncoderModel.EncAdvance.yieldTagBit (count := p.length) (bufSize := bufSize) hs
          obtain ⟨wfn, hcnt, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderStYieldTagBit.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse, lbuf, lbs, los]
            exact ⟨rdy, oa, by rw [hcellG]; omega, by rw [hcellG]; exact hp⟩
          case post =>
          intro r γ' h
          simp only [EncoderStYieldTagBit.spec, calleeEntry_def, updLocal_glob, hgM, lhse, lbuf, lbs, los, hencM, hcellG,
            encoderOutputMemory, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ex_poll_store (v := BV.norm 8 (EncoderModel.stYieldTagBit e p.length bufSize).1) L
            (by rw [emitBytes_length]; exact hPl _ ⟨wfn.1, wfn.2.1⟩) rfl (by wp_eval [lhse]) (by wp_eval [los])
            (by wp_eval [lbs]) (by wp_eval) (by ex_cast8) adv
            (ex_step_out _ L hcnt hle ⟨wfn.1, wfn.2.1⟩ hM)
        wp_if s4
        · have hs : e.state = Encoder.YIELD_LITERAL := by simp only [Encoder.YIELD_LITERAL]; simpa using s4
          have adv := EncoderModel.EncAdvance.yieldLiteral (count := p.length) (bufSize := bufSize) hs
          obtain ⟨wfn, hcnt, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderStYieldLiteral.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse, lbuf, lbs, los]
            exact ⟨rdy, oa, by rw [hcellG]; omega, by rw [hcellG]; exact hp⟩
          case post =>
          intro r γ' h
          simp only [EncoderStYieldLiteral.spec, calleeEntry_def, updLocal_glob, hgM, lhse, lbuf, lbs, los, hencM, hcellG,
            encoderOutputMemory, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ex_poll_store (v := BV.norm 8 (EncoderModel.stYieldLiteral e p.length bufSize).1) L
            (by rw [emitBytes_length]; exact hPl _ ⟨wfn.1, wfn.2.1⟩) rfl (by wp_eval [lhse]) (by wp_eval [los])
            (by wp_eval [lbs]) (by wp_eval) (by ex_cast8) adv
            (ex_step_out _ L hcnt hle ⟨wfn.1, wfn.2.1⟩ hM)
        wp_if s5
        · have hs : e.state = Encoder.YIELD_BR_INDEX := by simp only [Encoder.YIELD_BR_INDEX]; simpa using s5
          have adv := EncoderModel.EncAdvance.yieldBrIndex (count := p.length) (bufSize := bufSize) hs
          obtain ⟨wfn, hcnt, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderStYieldBrIndex.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse, lbuf, lbs, los]
            exact ⟨rdy, oa, by rw [hcellG]; omega, by rw [hcellG]; exact hp⟩
          case post =>
          intro r γ' h
          simp only [EncoderStYieldBrIndex.spec, calleeEntry_def, updLocal_glob, hgM, lhse, lbuf, lbs, los, hencM, hcellG,
            encoderOutputMemory, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ex_poll_store (v := BV.norm 8 (EncoderModel.stYieldBrIndex e p.length bufSize).1) L
            (by rw [emitBytes_length]; exact hPl _ ⟨wfn.1, wfn.2.1⟩) rfl (by wp_eval [lhse]) (by wp_eval [los])
            (by wp_eval [lbs]) (by wp_eval) (by ex_cast8) adv
            (ex_step_out _ L hcnt hle ⟨wfn.1, wfn.2.1⟩ hM)
        wp_if s6
        · have hs : e.state = Encoder.YIELD_BR_LENGTH := by simp only [Encoder.YIELD_BR_LENGTH]; simpa using s6
          have adv := EncoderModel.EncAdvance.yieldBrLength (count := p.length) (bufSize := bufSize) hs
          obtain ⟨wfn, hcnt, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderStYieldBrLength.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse, lbuf, lbs, los]
            exact ⟨rdy, oa, by rw [hcellG]; omega, by rw [hcellG]; exact hp⟩
          case post =>
          intro r γ' h
          simp only [EncoderStYieldBrLength.spec, calleeEntry_def, updLocal_glob, hgM, lhse, lbuf, lbs, los, hencM, hcellG,
            encoderOutputMemory, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ex_poll_store (v := BV.norm 8 (EncoderModel.stYieldBrLength e p.length bufSize).1) L
            (by rw [emitBytes_length]; exact hPl _ ⟨wfn.1, wfn.2.1⟩) rfl (by wp_eval [lhse]) (by wp_eval [los])
            (by wp_eval [lbs]) (by wp_eval) (by ex_cast8) adv
            (ex_step_out _ L hcnt hle ⟨wfn.1, wfn.2.1⟩ hM)
        wp_if s7
        · have hs : e.state = Encoder.SAVE_BACKLOG := by simp only [Encoder.SAVE_BACKLOG]; simpa using s7
          have adv := EncoderModel.EncAdvance.saveBacklog (count := p.length) (bufSize := bufSize) hs
          obtain ⟨wfn, hcnt, -, -⟩ := encAdvance_wf wfe adv ⟨by omega, hp⟩
          wp_call
          case pre =>
            simp only [EncoderStSaveBacklog.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse]; exact rdy
          case post =>
          intro r γ' h
          simp only [EncoderStSaveBacklog.spec, calleeEntry_def, updLocal_glob, hgM, lhse, hencM,
            putEnc, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ex_poll_store (b := []) (X := emitBytes (putEncMem M hse (EncoderModel.saveBacklog e)) buf os [])
            (v := BV.norm 8 Encoder.NOT_FULL) L
            (hPl _ ⟨wfn.1, wfn.2.1⟩) rfl (by wp_eval [lhse]) (by wp_eval [los])
            (by wp_eval [lbs]) (by wp_eval) (by ex_cast8) adv
            (ex_step_out _ L hcnt hle ⟨wfn.1, wfn.2.1⟩ hM)
        wp_if s8
        · have hs : e.state = Encoder.FLUSH_BITS := by simp only [Encoder.FLUSH_BITS]; simpa using s8
          obtain ⟨wfn, hcnt, -, -⟩ := flush_wf wfe (count := p.length) (bufSize := bufSize) ⟨by omega, hp⟩
          refine WpD.seq_wp ?_
          wp_call
          case pre =>
            simp only [EncoderStFlushBitBuffer.spec, calleeEntry_def, updLocal_glob, hgM]
            rw [lhse, lbuf, lbs, los]
            exact ⟨rdy, oa, by rw [hcellG]; omega, by rw [hcellG]; exact hp⟩
          case post =>
          intro r γ' h
          simp only [EncoderStFlushBitBuffer.spec, calleeEntry_def, updLocal_glob, hgM, lhse, lbuf, lbs, los,
            hencM, hcellG, encoderOutputMemory, memory_withMemory, withMemory_withMemory] at h
          obtain ⟨rfl, rfl⟩ := h
          have hag := ex_step_out (e1 := (EncoderModel.stFlushBitBuffer e p.length bufSize).2.1)
            (b := (EncoderModel.stFlushBitBuffer e p.length bufSize).2.2)
            (BV.norm 8 (EncoderModel.stFlushBitBuffer e p.length bufSize).1) L hcnt hle
            ⟨wfn.1, wfn.2.1⟩ hM
          refine store_g (i := hse + 7) (v := BV.norm 8 (EncoderModel.stFlushBitBuffer e p.length bufSize).1)
            (g' := withMemory γ ((emitBytes (putEncMem M hse (EncoderModel.stFlushBitBuffer e p.length bufSize).2.1)
              buf os (EncoderModel.stFlushBitBuffer e p.length bufSize).2.2).set (hse.toNat + 7)
              (BV.norm 8 (EncoderModel.stFlushBitBuffer e p.length bufSize).1)))
            (by wp_eval [lhse]) (by ex_cast8) (by omega) ?_ ?_ ?_
          · show (hse + 7).toNat < ((withMemory γ _).arrs "mem").length
            rw [mem_of_glob rfl, emitBytes_length,
              hPl (EncoderModel.stFlushBitBuffer e p.length bufSize).2.1 ⟨wfn.1, wfn.2.1⟩]; omega
          · rw [show (hse + 7).toNat = hse.toNat + 7 by omega]; exact glob_put rfl
          refine WpD.retv (v := 0) rfl ?_
          simp only [onOk_ret, returning_post_ret_some]
          refine ⟨_, _, _, hrun _ _ _ (EncoderModel.EncRun.flush hs), rfl, ?_⟩
          rw [ex_target L (by simp only [List.length_append]; push_cast; omega) ⟨wfn.1, wfn.2.1⟩]; exact hag
        wp_if s9
        · refine WpD.retv (v := 0) rfl ?_
          simp only [onOk_ret, returning_post_ret_some]
          exact ⟨e, p, M, hrun _ _ _ (EncoderModel.EncRun.done (by simp only [Encoder.DONE]; simpa using s9)), hgM,
            by rw [ex_target L hp hle]; exact hM⟩
        · exfalso
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hs0', hs9', -⟩ := id wfe
          omega
      · intro σ' ⟨e', b, M2, hg2, lh2, lo2, lb2, li2, hadv, hM2⟩
        obtain ⟨wfe', hpb, -, -⟩ := encAdvance_wf wfe hadv ⟨by omega, hp⟩
        have hle' : e'.index.length = 512 ∧ e'.buffer.length = 512 := ⟨wfe'.1, wfe'.2.1⟩
        have hpb' : ((p ++ b).length : Int) ≤ bufSize := by simp only [List.length_append]; push_cast; omega
        obtain ⟨hM2l, hM2c, blkM2, hencM2⟩ := ex_poll_facts L hpb' hle' hM2
        have hgE2 : withMemory γ M2 = putEnc (withMemory γ M2) hse e' := by
          have := (putEnc_encOf blkM2).symm; rwa [hencM2] at this
        obtain ⟨-, -, -, -, -, -, -, -, -, h7f2, -⟩ := enc_fields hgE2 blkM2 hle'
        have hosr : (M2)[os.toNat]?.getD 0 = ((p ++ b).length : Int) := by
          rw [← List.getD_eq_getElem?_getD]; exact hM2c
        have hgn : ∀ fe fp r, ¬ (e'.state = e.state ∧ (((p ++ b).length : Nat) : Int) = bufSize) →
            EncoderModel.EncRun bufSize e' (p ++ b) fe fp r →
            EncoderModel.EncRun bufSize (encOf γ hse) [] fe fp r :=
          fun fe fp r hn h => hrun _ _ _ (EncoderModel.EncRun.step hadv hn h)
        have hlenM2 : ((withMemory γ M2).arrs "mem").length = (memory γ).length := by
          rw [mem_of_glob rfl, hM2l]
        wp_if t1
        · simp only [lh2, li2, hg2, h7f2] at t1
          have t1' := t1.2
          clear t1
          wp_if t2
          · simp only [lo2, lb2, hg2] at t2
            rw [mem_of_glob rfl, hosr] at t2
            have t2' : (((p ++ b).length : Nat) : Int) = bufSize := by
              have := t2.2; rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
              exact this
            refine WpD.retv (v := 1) rfl ?_
            simp only [onOk_ret, returning_post_ret_some]
            exact ⟨e', p ++ b, M2, hrun _ _ _ (EncoderModel.EncRun.more hadv t1' t2'), hg2,
              by rw [ex_target L hpb' hle']; exact hM2⟩
          · simp only [lo2, lb2, hg2] at t2
            rw [mem_of_glob rfl, hosr] at t2
            refine WpD.skip ?_
            refine ⟨e', p ++ b, M2, hg2, wfe', hpb', fun fe fp r h => hgn fe fp r ?_ h, hM2⟩
            rintro ⟨-, h2⟩
            apply t2.2
            rw [h2]
          · rw [lo2, hg2, hlenM2]; omega
        · simp only [lh2, li2, hg2, h7f2] at t1
          refine WpD.skip ?_
          refine ⟨e', p ++ b, M2, hg2, wfe', hpb', fun fe fp r h => hgn fe fp r ?_ h, hM2⟩
          rintro ⟨h1', -⟩
          exact t1.2 h1'
        · rw [lh2, hg2, hlenM2]; omega
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_encoder_poll_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderPoll.contract Heatshrink.Specs.library.table "heatshrink_encoder_poll" :=
  HS.encoderPoll_wp
