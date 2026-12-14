open LHL.Vcgen LHL.Bench.Textbook.LinearSearch

/-- `idx` answers the search of `key` in `a[0..i)`: `-1` when absent, else the first index. -/
def linearSearch_P (a : List Int) (key i idx : Int) : Prop :=
  (idx = -1 ∧ ∀ k : Nat, (k : Int) < i → a[k]?.getD 0 ≠ key) ∨
  (0 ≤ idx ∧ idx < i ∧ a[idx.toNat]?.getD 0 = key ∧ ∀ k : Nat, (k : Int) < idx → a[k]?.getD 0 ≠ key)

/-- The loop invariant: `a` unchanged, `0 ≤ i ≤ n`, `idx` answers the search in `a[0..i)`. -/
def linearSearch_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  linearSearch_P (σ₀.glob.arrs "a") (σ₀.glob.vars "key") (σ.loc "i") (σ.loc "idx")

/-- After the conditional: `idx` answers the search in `a[0..i]`. -/
def linearSearch_cut : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧
  linearSearch_P (σ₀.glob.arrs "a") (σ₀.glob.vars "key") (σ.loc "i" + 1) (σ.loc "idx")

theorem linearSearch_hit {a : List Int} {key i idx : Int} (h : linearSearch_P a key i idx)
    (hidx : idx < 0) (hi : 0 ≤ i) (hk : a[i.toNat]?.getD 0 = key) : linearSearch_P a key (i + 1) i := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact Or.inr ⟨hi, by omega, hk, h⟩
  · omega

theorem linearSearch_miss {a : List Int} {key i idx : Int} (h : linearSearch_P a key i idx)
    (hk : a[i.toNat]?.getD 0 ≠ key) : linearSearch_P a key (i + 1) idx := by
  rcases h with ⟨h1, h⟩ | ⟨h1, h2, h3, h4⟩
  · refine Or.inl ⟨h1, fun k hk' => ?_⟩
    by_cases e : (k : Int) = i
    · subst e; simpa using hk
    · exact h k (by omega)
  · exact Or.inr ⟨h1, by omega, h3, h4⟩

theorem linearSearch_found {a : List Int} {key i idx : Int} (h : linearSearch_P a key i idx)
    (hidx : 0 ≤ idx) : linearSearch_P a key (i + 1) idx := by
  rcases h with ⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩
  · omega
  · exact Or.inr ⟨h1, by omega, h3, h4⟩

theorem linearSearch_exit {a : List Int} {key idx : Int} (h : linearSearch_P a key a.length idx) :
    ((idx = -1 ∧ ∀ x ∈ a, x ≠ key) ∨
      (0 ≤ idx ∧ idx.toNat < a.length ∧ a[idx.toNat]?.getD 0 = key ∧
        ∀ k : Nat, (k : Int) < idx → a[k]?.getD 0 ≠ key)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine Or.inl ⟨h1, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := h2 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this
  · exact Or.inr ⟨h1, by omega, h3, h4⟩

theorem linearSearch_vc : MainVC program [] spec [linearSearch_inv] [some linearSearch_cut] := by
  vc_gen [program, mainBody, spec, LenIs, linearSearch_inv, linearSearch_cut]
  vc_intros
  vc_entry
  all_goals try (first | rfl | omega)
  case while1.entry => exact Or.inl ⟨rfl, fun k hk => by omega⟩
  case if1.cut.then => exact linearSearch_hit inv1_4 cond1_2 inv1_2 cond1_1
  case if1.cut.else =>
    rcases cond1 with h | h
    · exact linearSearch_miss inv1_4 h
    · exact linearSearch_found inv1_4 h
  case post =>
    rw [show σw1.loc "i" = ((σ₀.glob.arrs "a").length : Int) by omega] at inv1_4
    exact linearSearch_exit inv1_4

theorem linearSearch_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.LinearSearch.spec LHL.Bench.Textbook.LinearSearch.program :=
  .of_main linearSearch_vc
