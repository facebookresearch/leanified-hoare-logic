open LHL.Vcgen LHL.Bench.Textbook.PrefixSums

/-- The loop invariant: `n` and `a` unchanged, `|p| = |a| = n`, `1 ≤ i ≤ n`, `p[k]` is the sum
of `a[0..k]` for `k < i`. -/
def prefixSums_inv : Inv := fun σ₀ σ =>
  let n := σ.glob.vars "n"
  let a := σ.glob.arrs "a"
  let p := σ.glob.arrs "p"
  n = σ₀.glob.vars "n" ∧ a = σ₀.glob.arrs "a" ∧ p.length = n.toNat ∧ a.length = n.toNat ∧
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ k : Nat, (k : Int) < σ.loc "i" → p[k]?.getD 0 = (a.take (k + 1)).sum

theorem prefixSums_sum_take_succ (l : List Int) (k : Nat) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]?.getD 0 := by
  rw [List.take_add_one, List.sum_append]
  cases l[k]? <;> simp

theorem prefixSums_vc : MainVC program [] spec [prefixSums_inv] := by
  vc_gen [program, mainBody, spec, LenIs, prefixSums_inv]
  vc_intros
  vc_entry
  all_goals try (first | rfl | omega)
  case while1.entry =>
    obtain rfl : k = 0 := by omega
    rw [List.getElem?_set_self (by omega)]
    rcases hA : σ₀.glob.arrs "a" with _ | ⟨x, xs⟩
    · simp [hA] at hlen_a; omega
    · simp
  case while1.inductive =>
    rw [List.getElem?_set]
    by_cases hk : (σw1.loc "i").toNat = k
    · subst hk
      have h1 := inv1_7 ((σw1.loc "i").toNat - 1) (by omega)
      rw [show (σw1.loc "i").toNat - 1 + 1 = (σw1.loc "i").toNat by omega] at h1
      have hl : (σw1.loc "i").toNat < (σw1.glob.arrs "p").length := by omega
      simp only [ite_true, hl, Option.getD_some]
      rw [h1, prefixSums_sum_take_succ]
    · simp only [hk, ite_false]
      exact inv1_7 k (by omega)
  case post => exact inv1_7 i (by omega)

theorem prefixSums_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.PrefixSums.spec LHL.Bench.Textbook.PrefixSums.program :=
  .of_main prefixSums_vc
