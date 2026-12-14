import LHLConc.Scope.Opsem
import LHLConc.Bench.ParallelQuickSort

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL

/-
  Migrated copy, not the record. `parallelQuickSort.claude-opus-5-5.lean`
  beside this file is the model's proof, unedited, with its provenance; it
  passes at 45f09abc98, the commit before basic commands, and no longer
  compiles. This copy was made for the basic-command refactor (`BCmd`,
  `CCmd.basic`, `Cmd.toC`; ed419bd326) in the commit that adds it, on
  5bdb73cd74 (rule names without the `c` prefix). Edits, mechanical, in the
  region only: `.cmd` leaves to `.basic …` or `….toC`; steps `cite_*` to
  `ite_*`. 32 of the region's 1,350 lines changed (`diff` against the
  original); the rest is the model's.
-/
-- !task @start

open LHL.Conc

/-! ## A rely-guarantee weakest precondition, step-indexed -/

def W (F : ProcTable) (R G : GlobalState → GlobalState → Prop) (Φ : Rt → State → Prop) :
    Nat → Rt → State → Prop
  | 0, _, _ => True
  | n+1, r, σ =>
    (r.isDone = true → Φ r σ) ∧
    (∀ res, CStep F r σ res → ∃ r' σ', res = .next r' σ' ∧ G σ.glob σ'.glob ∧ W F R G Φ n r' σ') ∧
    (∀ γ, R σ.glob γ → W F R G Φ n r ⟨γ, σ.loc⟩)

def WP (F : ProcTable) (R G : GlobalState → GlobalState → Prop) (Φ : Rt → State → Prop)
    (r : Rt) (σ : State) : Prop := ∀ n, W F R G Φ n r σ

structure Good (R G : GlobalState → GlobalState → Prop) : Prop where
  rr : ∀ a, R a a
  rt : ∀ a b c, R a b → R b c → R a c
  gr : ∀ a, G a a

def Stab (R : GlobalState → GlobalState → Prop) (Φ : Rt → State → Prop) : Prop :=
  ∀ r σ γ, Φ r σ → R σ.glob γ → Φ r ⟨γ, σ.loc⟩

def Stb (R : GlobalState → GlobalState → Prop) (P : State → Prop) : Prop :=
  ∀ σ γ, P σ → R σ.glob γ → P ⟨γ, σ.loc⟩

def post (P : State → Prop) : Rt → State → Prop := fun r σ => r = .src (.basic .skip) ∧ P σ

def Spec (F : ProcTable) (R G : GlobalState → GlobalState → Prop) (P : State → Prop) (c : Cmd)
    (Φ : Rt → State → Prop) : Prop := ∀ σ, P σ → WP F R G Φ (.src (c.toC)) σ

section Generic
variable {F : ProcTable} {R G : GlobalState → GlobalState → Prop}

theorem W_mono {Φ Ψ : Rt → State → Prop} (h : ∀ r σ, Φ r σ → Ψ r σ) :
    ∀ n r σ, W F R G Φ n r σ → W F R G Ψ n r σ
  | 0, _, _, _ => trivial
  | n+1, _, _, ⟨h1, h2, h3⟩ =>
    ⟨fun hd => h _ _ (h1 hd),
     fun res hs => by
       obtain ⟨r', σ', e, hg, hw⟩ := h2 res hs
       exact ⟨r', σ', e, hg, W_mono h n _ _ hw⟩,
     fun γ hγ => W_mono h n _ _ (h3 γ hγ)⟩

theorem wp_mono {Φ Ψ : Rt → State → Prop} {r σ} (h : ∀ r σ, Φ r σ → Ψ r σ)
    (hw : WP F R G Φ r σ) : WP F R G Ψ r σ :=
  fun n => W_mono h n r σ (hw n)

theorem wp_env {Φ r σ γ} (hw : WP F R G Φ r σ) (hγ : R σ.glob γ) : WP F R G Φ r ⟨γ, σ.loc⟩ :=
  fun n => (hw (n+1)).2.2 γ hγ

theorem wp_atomQ {Φ r} (Q : State → Prop) (hQ : ∀ σ γ, Q σ → R σ.glob γ → Q ⟨γ, σ.loc⟩)
    (hnd : r.isDone = false)
    (hstep : ∀ σ, Q σ → ∀ res, CStep F r σ res →
      ∃ r' σ', res = .next r' σ' ∧ G σ.glob σ'.glob ∧ WP F R G Φ r' σ') :
    ∀ σ, Q σ → WP F R G Φ r σ := by
  intro σ hq n
  induction n generalizing σ with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun hd => (by rw [hnd] at hd; cases hd), fun res hs => ?_, fun γ hγ => ih _ (hQ _ _ hq hγ)⟩
    obtain ⟨r', σ', e, hg, hw⟩ := hstep σ hq res hs
    exact ⟨r', σ', e, hg, hw n⟩

theorem wp_atom {Φ r σ} (hg : Good R G) (hnd : r.isDone = false)
    (hstep : ∀ γ, R σ.glob γ → ∀ res, CStep F r ⟨γ, σ.loc⟩ res →
      ∃ r' σ', res = .next r' σ' ∧ G γ σ'.glob ∧ WP F R G Φ r' σ') :
    WP F R G Φ r σ := by
  refine wp_atomQ (F := F) (R := R) (G := G) (Φ := Φ) (r := r)
    (fun σ' => σ'.loc = σ.loc ∧ R σ.glob σ'.glob) ?_ hnd ?_ σ ⟨rfl, hg.rr _⟩
  · rintro σ' γ ⟨h1, h2⟩ h3; exact ⟨h1, hg.rt _ _ _ h2 h3⟩
  · rintro ⟨γ, ℓ⟩ ⟨h1, h2⟩ res hs
    simp only at h1; subst h1
    exact hstep γ h2 res hs

theorem wp_done {Φ r σ} (hΦ : Stab R Φ) (hnone : ∀ σ res, ¬ CStep F r σ res) (h : Φ r σ) :
    WP F R G Φ r σ := by
  intro n
  induction n generalizing σ with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => h, fun res hs => absurd hs (hnone _ _), fun γ hγ => ih (hΦ _ _ _ h hγ)⟩

theorem nostep_skip {σ res} : ¬ CStep F (.src (.basic .skip)) σ res := by intro h; cases h
theorem nostep_ret {mv σ res} : ¬ CStep F (.ret mv) σ res := by intro h; cases h

theorem seq_cases {r c σ res} (h : CStep F (.seq r c) σ res) :
    (∃ res₁, CStep F r σ res₁ ∧ res = res₁.mapRt (.seq · c)) ∨
    (r = .src (.basic .skip) ∧ res = .next (.src c) σ) ∨
    (∃ mv, r = .ret mv ∧ res = .next (.ret mv) σ) := by
  cases h with
  | seqStep h => exact .inl ⟨_, h, rfl⟩
  | seqDone => exact .inr (.inl ⟨rfl, rfl⟩)
  | seqRet => exact .inr (.inr ⟨_, rfl, rfl⟩)

theorem frame_cases {dst ℓ r σ res} (h : CStep F (.frame dst ℓ r) σ res) :
    (∃ res₁, CStep F r σ res₁ ∧ res = res₁.mapRt (.frame dst ℓ ·)) ∨
    (r = .src (.basic .skip) ∧ res = returnTo dst ℓ σ.glob none) ∨
    (∃ mv, r = .ret mv ∧ res = returnTo dst ℓ σ.glob mv) := by
  cases h with
  | frameStep h => exact .inl ⟨_, h, rfl⟩
  | frameDone => exact .inr (.inl ⟨rfl, rfl⟩)
  | frameRet => exact .inr (.inr ⟨_, rfl, rfl⟩)

theorem par_cases {ℓ₁ r₁ ℓ₂ r₂ σ res} (h : CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ res) :
    (∃ res₁, CStep F r₁ { glob := σ.glob, loc := ℓ₁ } res₁ ∧
      res = res₁.inPar σ (fun r ℓ => .par ℓ r ℓ₂ r₂)) ∨
    (∃ res₂, CStep F r₂ { glob := σ.glob, loc := ℓ₂ } res₂ ∧
      res = res₂.inPar σ (fun r ℓ => .par ℓ₁ r₁ ℓ r)) ∨
    (r₁.isDone = true ∧ r₂.isDone = true ∧
      res = .next (.src (.basic .skip)) { glob := σ.glob, loc := ℓ₁ }) := by
  cases h with
  | parLeft h => exact .inl ⟨_, h, rfl⟩
  | parRight h => exact .inr (.inl ⟨_, h, rfl⟩)
  | parDone h₁ h₂ => exact .inr (.inr ⟨h₁, h₂, rfl⟩)

theorem wp_bind {Φ r c σ} (hw : WP F R G (fun r' σ' => WP F R G Φ (.seq r' c) σ') r σ) :
    WP F R G Φ (.seq r c) σ := by
  intro n
  induction n generalizing r σ with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun hd => by simp [Rt.isDone] at hd, fun res hs => ?_,
      fun γ hγ => ih (fun m => (hw (m+1)).2.2 γ hγ)⟩
    rcases seq_cases hs with ⟨res₁, h₁, rfl⟩ | ⟨rfl, rfl⟩ | ⟨mv, rfl, rfl⟩
    · obtain ⟨r', σ', rfl, hg, -⟩ := (hw 1).2.1 res₁ h₁
      refine ⟨_, _, rfl, hg, ih (fun m => ?_)⟩
      obtain ⟨r'', σ'', e, _, hw'⟩ := (hw (m+1)).2.1 _ h₁
      cases e; exact hw'
    · exact ((hw 1).1 rfl (n+1)).2.1 _ CStep.seqDone
    · exact ((hw 1).1 rfl (n+1)).2.1 _ CStep.seqRet

theorem wp_seqDone {Φ c σ} (hg : Good R G) (hw : WP F R G Φ (.src c) σ) :
    WP F R G Φ (.seq (.src (.basic .skip)) c) σ := by
  refine wp_atomQ (fun σ' => WP F R G Φ (.src c) σ') (fun σ' γ h hγ => wp_env h hγ) rfl ?_ σ hw
  intro σ' h res hs
  rcases seq_cases hs with ⟨res₁, h₁, rfl⟩ | ⟨-, rfl⟩ | ⟨mv, h, -⟩
  · exact absurd h₁ nostep_skip
  · exact ⟨_, _, rfl, hg.gr _, h⟩
  · cases h

theorem W_weaken {R' G' : GlobalState → GlobalState → Prop} {Φ}
    (hR : ∀ a b, R a b → R' a b) (hG : ∀ a b, G' a b → G a b) :
    ∀ n r σ, W F R' G' Φ n r σ → W F R G Φ n r σ
  | 0, _, _, _ => trivial
  | n+1, _, _, ⟨h1, h2, h3⟩ =>
    ⟨h1,
     fun res hs => by
       obtain ⟨r', σ', e, hg, hw⟩ := h2 res hs
       exact ⟨r', σ', e, hG _ _ hg, W_weaken hR hG n _ _ hw⟩,
     fun γ hγ => W_weaken hR hG n _ _ (h3 γ (hR _ _ hγ))⟩

theorem wp_weaken {R' G' : GlobalState → GlobalState → Prop} {Φ r σ}
    (hR : ∀ a b, R a b → R' a b) (hG : ∀ a b, G' a b → G a b)
    (hw : WP F R' G' Φ r σ) : WP F R G Φ r σ :=
  fun n => W_weaken hR hG n r σ (hw n)

theorem W_inv {Φ} (I : GlobalState → Prop) (hIR : ∀ a b, I a → R a b → I b)
    (hIG : ∀ a b, I a → G a b → I b) :
    ∀ n r σ, I σ.glob → W F R G Φ n r σ → W F R G (fun r σ => Φ r σ ∧ I σ.glob) n r σ
  | 0, _, _, _, _ => trivial
  | n+1, _, _, hi, ⟨h1, h2, h3⟩ =>
    ⟨fun hd => ⟨h1 hd, hi⟩,
     fun res hs => by
       obtain ⟨r', σ', e, hg, hw⟩ := h2 res hs
       exact ⟨r', σ', e, hg, W_inv I hIR hIG n _ _ (hIG _ _ hi hg) hw⟩,
     fun γ hγ => W_inv I hIR hIG n _ _ (hIR _ _ hi hγ) (h3 γ hγ)⟩

theorem wp_inv {Φ r σ} (I : GlobalState → Prop) (hIR : ∀ a b, I a → R a b → I b)
    (hIG : ∀ a b, I a → G a b → I b) (hi : I σ.glob) (hw : WP F R G Φ r σ) :
    WP F R G (fun r σ => Φ r σ ∧ I σ.glob) r σ :=
  fun n => W_inv I hIR hIG n r σ hi (hw n)

theorem wp_frame {Φ' Ψ : Rt → State → Prop} {dst ℓ r σ} (hw : WP F R G Φ' r σ)
    (hd : ∀ σ', Φ' (.src (.basic .skip)) σ' → ∃ r'' σ'', returnTo dst ℓ σ'.glob none = .next r'' σ'' ∧
      G σ'.glob σ''.glob ∧ WP F R G Ψ r'' σ'')
    (hr : ∀ mv σ', Φ' (.ret mv) σ' → ∃ r'' σ'', returnTo dst ℓ σ'.glob mv = .next r'' σ'' ∧
      G σ'.glob σ''.glob ∧ WP F R G Ψ r'' σ'') :
    WP F R G Ψ (.frame dst ℓ r) σ := by
  intro n
  induction n generalizing r σ with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun hd => by simp [Rt.isDone] at hd, fun res hs => ?_,
      fun γ hγ => ih (fun m => (hw (m+1)).2.2 γ hγ)⟩
    rcases frame_cases hs with ⟨res₁, h₁, rfl⟩ | ⟨rfl, rfl⟩ | ⟨mv, rfl, rfl⟩
    · obtain ⟨r', σ', rfl, hg, -⟩ := (hw 1).2.1 res₁ h₁
      refine ⟨_, _, rfl, hg, ih (fun m => ?_)⟩
      obtain ⟨r'', σ'', e, _, hw'⟩ := (hw (m+1)).2.1 _ h₁
      cases e; exact hw'
    · obtain ⟨r'', σ'', e, hg, hw'⟩ := hd σ ((hw 1).1 rfl)
      exact ⟨r'', σ'', e, hg, hw' n⟩
    · obtain ⟨r'', σ'', e, hg, hw'⟩ := hr mv σ ((hw 1).1 rfl)
      exact ⟨r'', σ'', e, hg, hw' n⟩

theorem W_par {R₁ G₁ R₂ G₂ : GlobalState → GlobalState → Prop} {Φ Φ₁ Φ₂ : Rt → State → Prop}
    (h12 : ∀ a b, G₁ a b → R₂ a b) (h21 : ∀ a b, G₂ a b → R₁ a b)
    (hR1 : ∀ a b, R a b → R₁ a b) (hR2 : ∀ a b, R a b → R₂ a b)
    (hG1 : ∀ a b, G₁ a b → G a b) (hG2 : ∀ a b, G₂ a b → G a b) (hGr : ∀ a, G a a)
    (hj : ∀ r₁ r₂ γ ℓ₁ ℓ₂, r₁.isDone = true → r₂.isDone = true → Φ₁ r₁ ⟨γ, ℓ₁⟩ → Φ₂ r₂ ⟨γ, ℓ₂⟩ →
      WP F R G Φ (.src (.basic .skip)) ⟨γ, ℓ₁⟩) :
    ∀ n ℓ₁ r₁ ℓ₂ r₂ (σ : State), W F R₁ G₁ Φ₁ n r₁ ⟨σ.glob, ℓ₁⟩ → W F R₂ G₂ Φ₂ n r₂ ⟨σ.glob, ℓ₂⟩ →
      W F R G Φ n (.par ℓ₁ r₁ ℓ₂ r₂) σ
  | 0, _, _, _, _, _, _, _ => trivial
  | n+1, ℓ₁, r₁, ℓ₂, r₂, σ, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ => by
    refine ⟨fun hd => by simp [Rt.isDone] at hd, fun res hs => ?_, fun γ hγ => ?_⟩
    · rcases par_cases hs with ⟨res₁, h₁, rfl⟩ | ⟨res₂, h₂, rfl⟩ | ⟨hd1, hd2, rfl⟩
      · obtain ⟨r', σ', rfl, hg, hw⟩ := a2 res₁ h₁
        refine ⟨_, _, rfl, hG1 _ _ hg, ?_⟩
        exact W_par h12 h21 hR1 hR2 hG1 hG2 hGr hj n _ _ _ _ ⟨σ'.glob, σ.loc⟩ hw
          (b3 _ (h12 _ _ hg))
      · obtain ⟨r', σ', rfl, hg, hw⟩ := b2 res₂ h₂
        refine ⟨_, _, rfl, hG2 _ _ hg, ?_⟩
        exact W_par h12 h21 hR1 hR2 hG1 hG2 hGr hj n _ _ _ _ ⟨σ'.glob, σ.loc⟩
          (a3 _ (h21 _ _ hg)) hw
      · exact ⟨_, _, rfl, hGr _, hj r₁ r₂ σ.glob ℓ₁ ℓ₂ hd1 hd2 (a1 hd1) (b1 hd2) n⟩
    · exact W_par h12 h21 hR1 hR2 hG1 hG2 hGr hj n _ _ _ _ ⟨γ, σ.loc⟩
        (a3 _ (hR1 _ _ hγ)) (b3 _ (hR2 _ _ hγ))

theorem csafe_of_wp {Φ r σ} {Q : State → Prop} (hw : WP F R G Φ r σ)
    (hQ : ∀ r σ, r.isDone = true → Φ r σ → Q σ) : CSafe F r σ Q := by
  intro o ho
  induction ho with
  | done hd => exact ⟨_, rfl, hQ _ _ hd ((hw 1).1 hd)⟩
  | step hs _ ih =>
    apply ih; intro n
    obtain ⟨r', σ', e, _, h⟩ := (hw (n+1)).2.1 _ hs
    cases e; exact h
  | fault hf =>
    obtain ⟨_, _, e, _⟩ := (hw 1).2.1 _ hf
    cases e

/-! ## Rules for sequential commands -/

theorem spec_pre {P P' : State → Prop} {c Φ} (h : Spec F R G P' c Φ) (hp : ∀ σ, P σ → P' σ) :
    Spec F R G P c Φ := fun σ h' => h σ (hp σ h')

theorem spec_post {P : State → Prop} {c Φ Ψ} (h : Spec F R G P c Φ) (hq : ∀ r σ, Φ r σ → Ψ r σ) :
    Spec F R G P c Ψ := fun σ h' => wp_mono hq (h σ h')

theorem spec_ex {α : Type} {P : α → State → Prop} {c Φ} (h : ∀ x, Spec F R G (P x) c Φ) :
    Spec F R G (fun σ => ∃ x, P x σ) c Φ := fun σ ⟨x, hx⟩ => h x σ hx

theorem stab_post {P : State → Prop} (h : Stb R P) : Stab R (post P) := by
  rintro r σ γ ⟨rfl, hp⟩ hγ; exact ⟨rfl, h _ _ hp hγ⟩

theorem stab_wp {Ψ : Rt → State → Prop} {c : CCmd} :
    Stab R (fun r σ => r = .src (.basic .skip) ∧ WP F R G Ψ (.src c) σ) := by
  rintro r σ γ ⟨rfl, hp⟩ hγ; exact ⟨rfl, wp_env hp hγ⟩

theorem spec_seq {P Q : State → Prop} {c₁ c₂ Φ} (hg : Good R G)
    (h1 : Spec F R G P c₁ (post Q)) (h2 : Spec F R G Q c₂ Φ) : Spec F R G P (.seq c₁ c₂) Φ := by
  intro σ hp
  refine wp_atomQ (fun σ' => WP F R G (post Q) (.src (c₁.toC)) σ') (fun σ' γ h hγ => wp_env h hγ)
    rfl ?_ σ (h1 σ hp)
  intro σ' h res hs
  cases hs
  refine ⟨_, _, rfl, hg.gr _, wp_bind (wp_mono ?_ h)⟩
  rintro r σ'' ⟨rfl, hq⟩
  exact wp_seqDone hg (h2 _ hq)

theorem spec_lassign {P : State → Prop} {x e Φ} (hg : Good R G) (hP : Stb R P) (hΦ : Stab R Φ)
    (h : ∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Φ (.src (.basic .skip)) (σ.updLocal x v)) :
    Spec F R G P (.lassign x e) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  obtain ⟨v, hv, hφ⟩ := h σ hp
  cases hs with
  | lassign_ok hv' =>
    rw [hv] at hv'; cases hv'
    exact ⟨_, _, rfl, hg.gr _, wp_done hΦ (fun _ _ => nostep_skip) hφ⟩
  | lassign_err hk => rw [hv] at hk; cases hk

theorem spec_store {P : State → Prop} {ga idx val Φ} (hP : Stb R P) (hΦ : Stab R Φ)
    (h : ∀ σ, P σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧ 0 ≤ i ∧
      i.toNat < (σ.glob.arrs ga).length ∧
      G σ.glob (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)).glob ∧
      Φ (.src (.basic .skip)) (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) :
    Spec F R G P (.store ga idx val) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  obtain ⟨i, v, hi, hv, h0, hl, hG, hφ⟩ := h σ hp
  cases hs with
  | store_ok hi' hv' _ _ =>
    rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
    exact ⟨_, _, rfl, hG, wp_done hΦ (fun _ _ => nostep_skip) hφ⟩
  | store_oob hi' hv' hn =>
    rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hl⟩ hn
  | store_err_idx hk => rw [hi] at hk; cases hk
  | store_err_val hi' hk => rw [hv] at hk; cases hk

theorem spec_retv {P : State → Prop} {e Φ} (hg : Good R G) (hP : Stb R P) (hΦ : Stab R Φ)
    (h : ∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Φ (.ret (some v)) σ) :
    Spec F R G P (.retv e) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  obtain ⟨v, hv, hφ⟩ := h σ hp
  cases hs with
  | retv_ok hv' =>
    rw [hv] at hv'; cases hv'
    exact ⟨_, _, rfl, hg.gr _, wp_done hΦ (fun _ _ => nostep_ret) hφ⟩
  | retv_err hk => rw [hv] at hk; cases hk

theorem spec_skip {P : State → Prop} {Φ} (hΦ : Stab R Φ) (h : ∀ σ, P σ → Φ (.src (.basic .skip)) σ) :
    Spec F R G P .skip Φ :=
  fun σ hp => wp_done hΦ (fun _ _ => nostep_skip) (h σ hp)

theorem spec_ite {P : State → Prop} {b c₁ c₂ Φ} (hg : Good R G) (hP : Stb R P)
    (hb : ∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv)
    (h1 : Spec F R G (fun σ => P σ ∧ evalBExpr b σ = .ok true) c₁ Φ)
    (h2 : Spec F R G (fun σ => P σ ∧ evalBExpr b σ = .ok false) c₂ Φ) :
    Spec F R G P (.ite b c₁ c₂) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  cases hs with
  | ite_true hb' => exact ⟨_, _, rfl, hg.gr _, h1 σ ⟨hp, hb'⟩⟩
  | ite_false hb' => exact ⟨_, _, rfl, hg.gr _, h2 σ ⟨hp, hb'⟩⟩
  | ite_err hk => obtain ⟨bv, hbv⟩ := hb σ hp; rw [hbv] at hk; cases hk

theorem spec_while {J : State → Prop} {b c Φ} (hg : Good R G) (hJ : Stb R J)
    (hb : ∀ σ, J σ → ∃ bv, evalBExpr b σ = .ok bv)
    (meas : State → Nat) (hm : ∀ (σ : State) γ, meas ⟨γ, σ.loc⟩ = meas σ)
    (hbody : ∀ k, Spec F R G (fun σ => J σ ∧ evalBExpr b σ = .ok true ∧ meas σ = k) c
      (post (fun σ => J σ ∧ meas σ < k)))
    (hΦ : Stab R Φ) (hexit : ∀ σ, J σ → evalBExpr b σ = .ok false → Φ (.src (.basic .skip)) σ) :
    Spec F R G J (.whileDo b c) Φ := by
  suffices H : ∀ k σ, meas σ = k → J σ → WP F R G Φ (.src ((Cmd.whileDo b c).toC)) σ from
    fun σ hj => H _ σ rfl hj
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro σ hk hj
  refine wp_atomQ (fun σ' => J σ' ∧ meas σ' = k)
    (fun σ' γ h hγ => ⟨hJ _ _ h.1 hγ, by rw [hm]; exact h.2⟩) rfl ?_ σ ⟨hj, hk⟩
  rintro σ' ⟨hj', hk'⟩ res hs
  cases hs with
  | while_true hb' =>
    refine ⟨_, _, rfl, hg.gr _, wp_bind (wp_mono ?_ (hbody k σ' ⟨hj', hb', hk'⟩))⟩
    rintro r σ'' ⟨rfl, hj'', hlt⟩
    exact wp_seqDone hg (ih _ hlt σ'' rfl hj'')
  | while_false hb' =>
    exact ⟨_, _, rfl, hg.gr _, wp_done hΦ (fun _ _ => nostep_skip) (hexit σ' hj' hb')⟩
  | while_err hk => obtain ⟨bv, hbv⟩ := hb σ' hj'; rw [hbv] at hk; cases hk

theorem spec_call {P : State → Prop} {p args Φ} (hg : Good R G) (hP : Stb R P)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      WP F R G Φ (.frame none σ.loc (.src (proc.body.toC))) (calleeEntry σ.glob proc vs)) :
    Spec F R G P (.call p args) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  obtain ⟨vs, proc, hvs, hpr, hw⟩ := h σ hp
  cases hs with
  | call hvs' hpr' =>
    rw [hvs] at hvs'; cases hvs'; rw [hpr] at hpr'; cases hpr'
    exact ⟨_, _, rfl, hg.gr _, hw⟩
  | call_err_args hk => rw [hvs] at hk; cases hk
  | call_undef hvs' hpr' => rw [hpr] at hpr'; cases hpr'

theorem spec_lcall {P : State → Prop} {x p args Φ} (hg : Good R G) (hP : Stb R P)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      WP F R G Φ (.frame (some x) σ.loc (.src (proc.body.toC))) (calleeEntry σ.glob proc vs)) :
    Spec F R G P (.lcall x p args) Φ := by
  refine wp_atomQ P hP rfl ?_
  intro σ hp res hs
  obtain ⟨vs, proc, hvs, hpr, hw⟩ := h σ hp
  cases hs with
  | lcall hvs' hpr' =>
    rw [hvs] at hvs'; cases hvs'; rw [hpr] at hpr'; cases hpr'
    exact ⟨_, _, rfl, hg.gr _, hw⟩
  | lcall_err_args hk => rw [hvs] at hk; cases hk
  | lcall_undef hvs' hpr' => rw [hpr] at hpr'; cases hpr'

end Generic

/-! ## Data: segments of arrays -/

abbrev aV : GAVar := ⟨"a"⟩
def get (l : List Int) (k : Nat) : Int := l[k]?.getD 0
def seg (l : List Int) (lo m : Nat) : List Int := (l.drop lo).take m

theorem get_seg {l : List Int} {lo m k : Nat} :
    get (seg l lo m) k = if k < m then get l (lo + k) else 0 := by
  simp only [get, seg]; rw [LHL.Lib.getD_take, LHL.Lib.getD_drop]

theorem length_seg' (l : List Int) (lo m : Nat) : (seg l lo m).length = min m (l.length - lo) := by
  simp [seg]

theorem length_seg {l : List Int} {lo m : Nat} (h : lo + m ≤ l.length) : (seg l lo m).length = m := by
  rw [length_seg']; omega

theorem get_out {l : List Int} {k : Nat} (h : l.length ≤ k) : get l k = 0 :=
  LHL.Lib.getD_of_le_length h

theorem list_ext {l l' : List Int} (hl : l.length = l'.length)
    (h : ∀ k, k < l.length → get l k = get l' k) : l = l' := LHL.Lib.ext_getD hl h

theorem get_set {l : List Int} {i j : Nat} {v : Int} :
    get (l.set i v) j = if i = j ∧ i < l.length then v else get l j := LHL.Lib.getD_set

theorem seg_ext {l l' : List Int} {lo m : Nat} (hl : l.length = l'.length)
    (h : ∀ k, lo ≤ k → k < lo + m → get l k = get l' k) : seg l lo m = seg l' lo m := by
  apply list_ext
  · simp [length_seg', hl]
  · intro k hk
    rw [length_seg'] at hk
    rw [get_seg, get_seg, if_pos (by omega), if_pos (by omega), h _ (by omega) (by omega)]

theorem seg_seg {l : List Int} {lo m a b : Nat} (h : a + b ≤ m) :
    seg (seg l lo m) a b = seg l (lo + a) b := by
  apply list_ext
  · simp [length_seg']; omega
  · intro k hk
    rw [length_seg', length_seg'] at hk
    rw [get_seg, get_seg, get_seg, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    congr 1; omega

theorem get_append {l₁ l₂ : List Int} {k : Nat} :
    get (l₁ ++ l₂) k = if k < l₁.length then get l₁ k else get l₂ (k - l₁.length) :=
  LHL.Lib.getD_append

theorem seg_split {l : List Int} {lo a b : Nat} (h : lo + a + b ≤ l.length) :
    seg l lo (a + b) = seg l lo a ++ seg l (lo + a) b := by
  apply list_ext
  · simp [length_seg']; omega
  · intro k hk
    rw [length_seg'] at hk
    have h1 : (seg l lo a).length = a := length_seg (by omega)
    rw [get_append, h1, get_seg]
    by_cases hka : k < a
    · rw [if_pos hka, get_seg, if_pos (by omega), if_pos hka]
    · rw [if_neg hka, get_seg, if_pos (by omega), if_pos (by omega)]; congr 1; omega

theorem seg_full {l : List Int} : seg l 0 l.length = l := by
  simp [seg]

theorem seg_set {l : List Int} {lo m k : Nat} {x : Int} (h : lo ≤ k) :
    seg (l.set k x) lo m = (seg l lo m).set (k - lo) x := by
  simp only [seg]; rw [LHL.Lib.drop_set_of_le h, LHL.Lib.take_set]

theorem seg_one {l : List Int} {lo : Nat} (h : lo < l.length) : seg l lo 1 = [get l lo] := by
  apply list_ext
  · simp [length_seg']; omega
  · intro k hk
    rw [length_seg'] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [get_seg, if_pos (by omega)]; rfl

example : (⟨"lo"⟩ : Var) ≠ ⟨"hi"⟩ := by simp
example (f : Var → Int) : upd f ⟨"lo"⟩ 3 ⟨"hi"⟩ = f ⟨"hi"⟩ := by simp [upd]

/-! ## Segment relies and guarantees -/

def Rs (lo m : Nat) (γ γ' : GlobalState) : Prop :=
  γ'.vars = γ.vars ∧ (γ'.arrs aV).length = (γ.arrs aV).length ∧
  ∀ k, lo ≤ k → k < lo + m → get (γ'.arrs aV) k = get (γ.arrs aV) k

def Gs (lo m : Nat) (γ γ' : GlobalState) : Prop :=
  γ'.vars = γ.vars ∧ (γ'.arrs aV).length = (γ.arrs aV).length ∧
  ∀ k, (k < lo ∨ lo + m ≤ k) → get (γ'.arrs aV) k = get (γ.arrs aV) k

theorem Rs_refl (lo m : Nat) (a : GlobalState) : Rs lo m a a := ⟨rfl, rfl, fun _ _ _ => rfl⟩
theorem Gs_refl (lo m : Nat) (a : GlobalState) : Gs lo m a a := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem Rs_trans {lo m : Nat} {a b c : GlobalState} (h1 : Rs lo m a b) (h2 : Rs lo m b c) :
    Rs lo m a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun k h h' => (h2.2.2 k h h').trans (h1.2.2 k h h')⟩
theorem Gs_trans {lo m : Nat} {a b c : GlobalState} (h1 : Gs lo m a b) (h2 : Gs lo m b c) :
    Gs lo m a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun k h => (h2.2.2 k h).trans (h1.2.2 k h)⟩

theorem good_Rs (lo m lo' m' : Nat) : Good (Rs lo m) (Gs lo' m') :=
  ⟨Rs_refl lo m, fun _ _ _ => Rs_trans, Gs_refl lo' m'⟩
theorem good_Gs (lo m lo' m' : Nat) : Good (Gs lo m) (Gs lo' m') :=
  ⟨Gs_refl lo m, fun _ _ _ => Gs_trans, Gs_refl lo' m'⟩
theorem good_top : Good (fun a b : GlobalState => a = b) (fun _ _ => True) :=
  ⟨fun _ => rfl, fun _ _ _ h1 h2 => h1.trans h2, fun _ => trivial⟩

theorem seg_of_Rs {lo m : Nat} {γ γ' : GlobalState} (h : Rs lo m γ γ') :
    seg (γ'.arrs aV) lo m = seg (γ.arrs aV) lo m :=
  seg_ext h.2.1 (fun k h1 h2 => h.2.2 k h1 h2)

def PL (lo m L : Nat) (S : List Int) (A : (Var → Int) → Prop) (σ : State) : Prop :=
  (σ.glob.arrs aV).length = L ∧ seg (σ.glob.arrs aV) lo m = S ∧
  σ.loc ⟨"lo"⟩ = (lo : Int) ∧ σ.loc ⟨"hi"⟩ = (lo : Int) + (m : Int) - 1 ∧ A σ.loc

theorem stb_PL {lo m L : Nat} {S : List Int} {A : (Var → Int) → Prop} :
    Stb (Rs lo m) (PL lo m L S A) := by
  rintro σ γ ⟨h1, h2, h3, h4, h5⟩ hR
  exact ⟨by rw [← h1]; exact hR.2.1, by rw [← h2]; exact seg_of_Rs hR, h3, h4, h5⟩

theorem get_of_seg {l S : List Int} {lo m kk : Nat} (h : seg l lo m = S) (hk : kk < m) :
    get l (lo + kk) = get S kk := by
  rw [← h, get_seg, if_pos hk]

theorem eval_read {σ : State} {e : Expr} {i : Int} (he : evalExpr e σ = .ok i) (h0 : 0 ≤ i)
    (hi : i.toNat < (σ.glob.arrs aV).length) :
    evalExpr (.aread aV e) σ = .ok (get (σ.glob.arrs aV) i.toNat) := by
  simp only [evalExpr, he, if_pos h0]
  rw [LHL.Lib.getElem?_eq_some_getD hi]; rfl

theorem eval_readPL {lo m L : Nat} {S : List Int} {A : (Var → Int) → Prop} {σ : State}
    (hp : PL lo m L S A σ) {e : Expr} {kk : Nat} (he : evalExpr e σ = .ok ((lo : Int) + kk))
    (hk : kk < m) (hLm : lo + m ≤ L) : evalExpr (.aread aV e) σ = .ok (get S kk) := by
  rw [eval_read he (by omega) (by rw [hp.1]; omega)]
  have : ((lo : Int) + kk).toNat = lo + kk := by omega
  rw [this, get_of_seg hp.2.1 hk]

section PLRules
variable {F : ProcTable}

theorem spec_pure {R G : GlobalState → GlobalState → Prop} {A : Prop} {P : State → Prop} {c Φ}
    (h : A → Spec F R G P c Φ) : Spec F R G (fun σ => A ∧ P σ) c Φ :=
  fun σ ⟨ha, hp⟩ => h ha σ hp

theorem spec_assignPL {lo m L : Nat} {S : List Int} {A B : (Var → Int) → Prop} {x : Var} {e : Expr}
    (hx1 : x ≠ ⟨"lo"⟩) (hx2 : x ≠ ⟨"hi"⟩)
    (h : ∀ σ, PL lo m L S A σ → ∃ v, evalExpr e σ = .ok v ∧ B (upd σ.loc x v)) :
    Spec F (Rs lo m) (Gs lo m) (PL lo m L S A) (.lassign x e) (post (PL lo m L S B)) := by
  refine spec_lassign (good_Rs lo m lo m) stb_PL (stab_post stb_PL) ?_
  intro σ hp
  obtain ⟨v, hv, hb⟩ := h σ hp
  refine ⟨v, hv, rfl, hp.1, hp.2.1, ?_, ?_, hb⟩
  · show upd σ.loc x v _ = _
    rw [LHL.Lib.upd_other (Ne.symm hx1)]; exact hp.2.2.1
  · show upd σ.loc x v _ = _
    rw [LHL.Lib.upd_other (Ne.symm hx2)]; exact hp.2.2.2.1

theorem spec_storePL {lo m L : Nat} {S S' : List Int} {A : (Var → Int) → Prop} {idx val : Expr}
    (hLm : lo + m ≤ L)
    (h : ∀ σ, PL lo m L S A σ → ∃ (kk : Nat) (v : Int), evalExpr idx σ = .ok ((lo : Int) + kk) ∧ kk < m ∧
      evalExpr val σ = .ok v ∧ S' = S.set kk v) :
    Spec F (Rs lo m) (Gs lo m) (PL lo m L S A) (.store aV idx val) (post (PL lo m L S' A)) := by
  refine spec_store stb_PL (stab_post stb_PL) ?_
  intro σ hp
  obtain ⟨kk, v, hi, hk, hv, rfl⟩ := h σ hp
  have hti : ((lo : Int) + kk).toNat = lo + kk := by omega
  have hlen := hp.1
  refine ⟨_, v, hi, hv, by omega, by rw [hti, hlen]; omega, ?_, rfl, ?_⟩
  · refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updArr, LHL.Lib.upd_same, List.length_set]
    · intro k hk'
      simp only [State.updArr, LHL.Lib.upd_same]
      rw [get_set, if_neg (by omega)]
  · refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · simp only [State.updArr, LHL.Lib.upd_same, List.length_set, hlen]
    · simp only [State.updArr, LHL.Lib.upd_same]
      rw [seg_set (by omega), hp.2.1]
      congr 1; omega

end PLRules

/-! ## Partition -/

theorem PL_mono {lo m L : Nat} {S : List Int} {A B : (Var → Int) → Prop} {σ : State}
    (h : PL lo m L S A σ) (hab : ∀ ℓ, A ℓ → B ℓ) : PL lo m L S B σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hab _ h.2.2.2.2⟩

theorem PL_len {lo m L : Nat} {S : List Int} {A : (Var → Int) → Prop} {σ : State}
    (h : PL lo m L S A σ) (hLm : lo + m ≤ L) : S.length = m := by
  rw [← h.2.1]; exact length_seg (by rw [h.1]; exact hLm)

theorem get_swap {S : List Int} {i j k : Nat} (hi : i < S.length) (hj : j < S.length) :
    get ((S.set i (get S j)).set j (get S i)) k =
      if k = j then get S i else if k = i then get S j else get S k := by
  rw [get_set, get_set, List.length_set]
  by_cases h1 : k = j
  · rw [if_pos ⟨h1.symm, hj⟩, if_pos h1]
  · rw [if_neg (fun h => h1 h.1.symm), if_neg h1]
    by_cases h2 : k = i
    · rw [if_pos ⟨h2.symm, hi⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.1.symm), if_neg h2]

theorem swap_perm' {S : List Int} {i j : Nat} (hi : i < S.length) (hj : j < S.length) :
    ((S.set i (get S j)).set j (get S i)).Perm S := LHL.Lib.swap_perm hi hj

def pInv (S0 S : List Int) (m ii jj : Nat) : Prop :=
  ii ≤ jj ∧ jj ≤ m - 1 ∧ (∀ k, k < ii → get S k ≤ get S0 (m-1)) ∧
  (∀ k, ii ≤ k → k < jj → get S0 (m-1) < get S k) ∧ get S (m-1) = get S0 (m-1) ∧ S.Perm S0

theorem pInv_init {S0 : List Int} {m : Nat} : pInv S0 S0 m 0 0 :=
  ⟨Nat.le_refl _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), rfl, List.Perm.refl _⟩

theorem pInv_skip {S0 S : List Int} {m ii jj : Nat} (h : pInv S0 S m ii jj) (hj : jj < m - 1)
    (hlt : get S0 (m-1) < get S jj) : pInv S0 S m ii (jj+1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_, h5, h6⟩
  by_cases hk : k < jj
  · exact h4 k hk1 hk
  · have : k = jj := by omega
    rw [this]; exact hlt

theorem pInv_swap {S0 S : List Int} {m ii jj : Nat} (h : pInv S0 S m ii jj) (hj : jj < m - 1)
    (hS : S.length = m) (hle : get S jj ≤ get S0 (m-1)) :
    pInv S0 ((S.set ii (get S jj)).set jj (get S ii)) m (ii+1) (jj+1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hi : ii < S.length := by omega
  have hj' : jj < S.length := by omega
  refine ⟨by omega, by omega, fun k hk => ?_, fun k hk1 hk2 => ?_, ?_, ?_⟩
  · rw [get_swap hi hj']
    by_cases e1 : k = jj
    · rw [if_pos e1]
      have : ii = jj := by omega
      rw [this]; exact hle
    · rw [if_neg e1]
      by_cases e2 : k = ii
      · rw [if_pos e2]; exact hle
      · rw [if_neg e2]; exact h3 k (by omega)
  · rw [get_swap hi hj']
    by_cases e1 : k = jj
    · rw [if_pos e1]; exact h4 ii (Nat.le_refl _) (by omega)
    · rw [if_neg e1, if_neg (by omega)]; exact h4 k (by omega) (by omega)
  · rw [get_swap hi hj', if_neg (by omega), if_neg (by omega)]; exact h5
  · exact (swap_perm' hi hj').trans h6

theorem pFinal {S0 S : List Int} {m ii : Nat} (h : pInv S0 S m ii (m-1)) (hS : S.length = m)
    (hm : 2 ≤ m) :
    let S2 := (S.set ii (get S0 (m-1))).set (m-1) (get S ii)
    S2.Perm S0 ∧ ii < m ∧ (∀ k, k < ii → get S2 k ≤ get S2 ii) ∧
      (∀ k, ii < k → k < m → get S2 ii ≤ get S2 k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hi : ii < S.length := by omega
  have hj : m - 1 < S.length := by omega
  intro S2
  have hS2 : S2 = (S.set ii (get S (m-1))).set (m-1) (get S ii) := by rw [h5]
  have hpiv : get S2 ii = get S0 (m-1) := by
    rw [hS2, get_swap hi hj]
    by_cases e : ii = m - 1
    · rw [if_pos e, ← h5, e]
    · rw [if_neg e, if_pos rfl, h5]
  refine ⟨?_, by omega, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [hS2]; exact (swap_perm' hi hj).trans h6
  · rw [hpiv, hS2, get_swap hi hj, if_neg (by omega), if_neg (by omega)]; exact h3 k hk
  · rw [hpiv, hS2, get_swap hi hj]
    by_cases e : k = m - 1
    · rw [if_pos e]; exact Int.le_of_lt (h4 ii (Nat.le_refl _) (by omega))
    · rw [if_neg e, if_neg (by omega)]; exact Int.le_of_lt (h4 k (by omega) (by omega))

def locJ (lo : Nat) (pv : Int) (ii jj : Nat) (ℓ : Var → Int) : Prop :=
  ℓ ⟨"piv"⟩ = pv ∧ ℓ ⟨"i"⟩ = (lo : Int) + ii - 1 ∧ ℓ ⟨"j"⟩ = (lo : Int) + jj

def pJ (lo m L : Nat) (S0 : List Int) (σ : State) : Prop :=
  ∃ S ii jj, pInv S0 S m ii jj ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii jj) σ

def pK (lo m L : Nat) (S0 : List Int) (jj : Nat) (σ : State) : Prop :=
  ∃ S ii, pInv S0 S m ii (jj+1) ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii jj) σ

def pX (lo m L : Nat) (S0 : List Int) (σ : State) : Prop :=
  ∃ S ii, pInv S0 S m ii (m-1) ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii (m-1)) σ

def pMeas (σ : State) : Nat := (σ.loc ⟨"hi"⟩ - σ.loc ⟨"j"⟩).toNat

def pPost (lo m L : Nat) (S0 : List Int) (r : Rt) (σ : State) : Prop :=
  ∃ p : Nat, r = .ret (some ((lo : Int) + p)) ∧ (σ.glob.arrs aV).length = L ∧ p < m ∧
    (seg (σ.glob.arrs aV) lo m).Perm S0 ∧
    (∀ k, k < p → get (seg (σ.glob.arrs aV) lo m) k ≤ get (seg (σ.glob.arrs aV) lo m) p) ∧
    (∀ k, p < k → k < m → get (seg (σ.glob.arrs aV) lo m) p ≤ get (seg (σ.glob.arrs aV) lo m) k)

theorem stb_pJ {lo m L : Nat} {S0 : List Int} : Stb (Rs lo m) (pJ lo m L S0) := by
  rintro σ γ ⟨S, ii, jj, h1, h2⟩ hR; exact ⟨S, ii, jj, h1, stb_PL _ _ h2 hR⟩
theorem stb_pK {lo m L : Nat} {S0 : List Int} {jj : Nat} : Stb (Rs lo m) (pK lo m L S0 jj) := by
  rintro σ γ ⟨S, ii, h1, h2⟩ hR; exact ⟨S, ii, h1, stb_PL _ _ h2 hR⟩
theorem stb_pX {lo m L : Nat} {S0 : List Int} : Stb (Rs lo m) (pX lo m L S0) := by
  rintro σ γ ⟨S, ii, h1, h2⟩ hR; exact ⟨S, ii, h1, stb_PL _ _ h2 hR⟩
theorem stab_pPost {lo m L : Nat} {S0 : List Int} : Stab (Rs lo m) (pPost lo m L S0) := by
  rintro r σ γ ⟨p, h1, h2, h3, h4, h5, h6⟩ hR
  have e1 : (γ.arrs aV).length = L := by rw [← h2]; exact hR.2.1
  have e2 : seg (γ.arrs aV) lo m = seg (σ.glob.arrs aV) lo m := seg_of_Rs hR
  exact ⟨p, h1, e1, h3, by rw [e2]; exact h4, by rw [e2]; exact h5, by rw [e2]; exact h6⟩

def loopBody : Cmd :=
    "v" ::= A "a" (V "j") ;;
    WHEN (V "v" <=? V "piv") (
      "i" ::= V "i" + 1 ;;
      "t" ::= A "a" (V "i") ;;
      "a"⟦V "i"⟧ ::= V "v" ;;
      "a"⟦V "j"⟧ ::= V "t") ;;
    "j" ::= V "j" + 1

theorem loop_eq : Programs.ParallelQuickSort.partitionLoop = .whileDo (V "j" <? V "hi") loopBody := rfl

def tailBody : Cmd :=
  "t" ::= A "a" (V "i" + 1) ;;
  "a"⟦V "i" + 1⟧ ::= V "piv" ;;
  "a"⟦V "hi"⟧ ::= V "t" ;;
  RETURN (V "i" + 1)

theorem pbody_eq : Programs.ParallelQuickSort.partitionBody =
    ("piv" ::= A "a" (V "hi") ;; "i" ::= V "lo" - 1 ;; "j" ::= V "lo" ;;
      Programs.ParallelQuickSort.partitionLoop ;; tailBody) := rfl

theorem ev_lvar (x : Var) (σ : State) : evalExpr (.lvar x) σ = .ok (σ.loc x) := rfl
theorem ev_add1' (x : Var) (σ : State) : evalExpr (V x + 1) σ = .ok (σ.loc x + 1) := rfl
theorem ev_add1 (x : Var) (σ : State) :
    evalExpr (.intBinop .add (.lvar x) (.lit 1)) σ = .ok (σ.loc x + 1) := rfl

section PartProof
variable {F : ProcTable}

theorem part_body {lo m L : Nat} {S0 : List Int} (hLm : lo + m ≤ L)
    {S : List Int} {ii jj : Nat} (hI : pInv S0 S m ii jj) (hj : jj < m - 1) (hS : S.length = m) :
    Spec F (Rs lo m) (Gs lo m) (PL lo m L S (locJ lo (get S0 (m-1)) ii jj)) loopBody
      (post (fun σ => pJ lo m L S0 σ ∧ pMeas σ < m - 1 - jj)) := by
  have hg := good_Rs lo m lo m
  have hjm : jj < m := by omega
  have hiim : ii < m := by have := hI.1; omega
  unfold loopBody
  refine spec_seq hg (Q := PL lo m L S (fun ℓ => locJ lo (get S0 (m-1)) ii jj ℓ ∧
    ℓ ⟨"v"⟩ = get S jj)) ?_ ?_
  · apply spec_assignPL (by simp) (by simp)
    intro σ hp
    obtain ⟨_, _, _, _, hpiv, hi, hjv⟩ := id hp
    refine ⟨get S jj, eval_readPL hp (by rw [ev_lvar, hjv]) hjm hLm, ?_⟩
    simp [locJ, upd, hpiv, hi, hjv]
  refine spec_seq hg (Q := pK lo m L S0 jj) ?_ ?_
  · apply spec_ite hg stb_PL (fun σ _ => ⟨_, rfl⟩)
    · -- the swap
      refine spec_pre (P' := fun σ => get S jj ≤ get S0 (m-1) ∧
        PL lo m L S (fun ℓ => locJ lo (get S0 (m-1)) ii jj ℓ ∧ ℓ ⟨"v"⟩ = get S jj) σ) ?_ ?_
      · apply spec_pure; intro hle
        refine spec_seq hg (Q := PL lo m L S (fun ℓ => ℓ ⟨"piv"⟩ = get S0 (m-1) ∧
          ℓ ⟨"i"⟩ = (lo : Int) + ii ∧ ℓ ⟨"j"⟩ = (lo : Int) + jj ∧ ℓ ⟨"v"⟩ = get S jj)) ?_ ?_
        · apply spec_assignPL (by simp) (by simp)
          intro σ hp
          obtain ⟨_, _, _, _, ⟨hpiv, hi, hjv⟩, hv⟩ := id hp
          refine ⟨_, ev_add1 _ _, ?_⟩
          simp [upd, hpiv, hi, hjv, hv]
        refine spec_seq hg (Q := PL lo m L S (fun ℓ => ℓ ⟨"piv"⟩ = get S0 (m-1) ∧
          ℓ ⟨"i"⟩ = (lo : Int) + ii ∧ ℓ ⟨"j"⟩ = (lo : Int) + jj ∧ ℓ ⟨"v"⟩ = get S jj ∧
          ℓ ⟨"t"⟩ = get S ii)) ?_ ?_
        · apply spec_assignPL (by simp) (by simp)
          intro σ hp
          obtain ⟨_, _, _, _, hpiv, hi, hjv, hv⟩ := id hp
          refine ⟨get S ii, eval_readPL hp (by rw [ev_lvar, hi]) hiim hLm, ?_⟩
          simp [upd, hpiv, hi, hjv, hv]
        refine spec_seq hg (Q := PL lo m L (S.set ii (get S jj)) (fun ℓ => ℓ ⟨"piv"⟩ = get S0 (m-1) ∧
          ℓ ⟨"i"⟩ = (lo : Int) + ii ∧ ℓ ⟨"j"⟩ = (lo : Int) + jj ∧ ℓ ⟨"v"⟩ = get S jj ∧
          ℓ ⟨"t"⟩ = get S ii)) ?_ ?_
        · apply spec_storePL hLm
          intro σ hp
          obtain ⟨_, _, _, _, hpiv, hi, hjv, hv, ht⟩ := id hp
          exact ⟨ii, _, by rw [ev_lvar, hi], hiim, by rw [ev_lvar, hv], rfl⟩
        · refine spec_post (spec_storePL (S' := (S.set ii (get S jj)).set jj (get S ii)) hLm ?_) ?_
          · intro σ hp
            obtain ⟨_, _, _, _, hpiv, hi, hjv, hv, ht⟩ := id hp
            exact ⟨jj, _, by rw [ev_lvar, hjv], hjm, by rw [ev_lvar, ht], rfl⟩
          · rintro r σ ⟨rfl, hp⟩
            refine ⟨rfl, _, ii + 1, pInv_swap hI hj hS hle, PL_mono hp ?_⟩
            rintro ℓ ⟨hpiv, hi, hjv, -, -⟩
            refine ⟨hpiv, ?_, hjv⟩
            rw [hi]; push_cast; omega
      · rintro σ ⟨hp, hb⟩
        refine ⟨?_, hp⟩
        obtain ⟨_, _, _, _, ⟨hpiv, -, -⟩, hv⟩ := id hp
        have : evalBExpr (V "v" <=? V "piv") σ = .ok (decide (σ.loc ⟨"v"⟩ ≤ σ.loc ⟨"piv"⟩)) := rfl
        rw [this, hv, hpiv] at hb
        simpa using hb
    · apply spec_skip (stab_post stb_pK)
      rintro σ ⟨hp, hb⟩
      obtain ⟨_, _, _, _, ⟨hpiv, -, -⟩, hv⟩ := id hp
      have : evalBExpr (V "v" <=? V "piv") σ = .ok (decide (σ.loc ⟨"v"⟩ ≤ σ.loc ⟨"piv"⟩)) := rfl
      rw [this, hv, hpiv] at hb
      have hlt : get S0 (m-1) < get S jj := by simpa using hb
      exact ⟨rfl, S, ii, pInv_skip hI hj hlt, PL_mono hp (fun ℓ h => h.1)⟩
  · refine spec_pre (P' := fun σ => ∃ S', ∃ ii', pInv S0 S' m ii' (jj+1) ∧
      PL lo m L S' (locJ lo (get S0 (m-1)) ii' jj) σ) ?_ (fun σ h => h)
    apply spec_ex; intro S'; apply spec_ex; intro ii'; apply spec_pure; intro hI'
    refine spec_post (spec_assignPL (B := locJ lo (get S0 (m-1)) ii' (jj+1)) (by simp) (by simp) ?_) ?_
    · intro σ hp
      obtain ⟨_, _, _, _, hpiv, hi, hjv⟩ := id hp
      refine ⟨_, ev_add1 _ _, ?_⟩
      simp only [locJ, upd]
      simp [hpiv, hi, hjv]
      omega
    · rintro r σ ⟨rfl, hp⟩
      refine ⟨rfl, ⟨S', ii', jj+1, hI', hp⟩, ?_⟩
      obtain ⟨_, _, _, hhi, _, _, hjv⟩ := hp
      simp only [pMeas, hhi, hjv]
      omega

end PartProof

section PartProof2
variable {F : ProcTable}

theorem ev_guard (σ : State) : evalBExpr (V "j" <? V "hi") σ =
    .ok (decide (σ.loc ⟨"j"⟩ < σ.loc ⟨"hi"⟩)) := rfl

theorem part_loop {lo m L : Nat} {S0 : List Int} (hLm : lo + m ≤ L) (hm : 2 ≤ m) :
    Spec F (Rs lo m) (Gs lo m) (pJ lo m L S0) Programs.ParallelQuickSort.partitionLoop
      (post (pX lo m L S0)) := by
  rw [loop_eq]
  refine spec_while (good_Rs lo m lo m) stb_pJ (fun σ _ => ⟨_, rfl⟩) pMeas (fun σ γ => rfl) ?_
    (stab_post stb_pX) ?_
  · intro k
    refine spec_pre (P' := fun σ => ∃ S, ∃ ii, ∃ jj, (pInv S0 S m ii jj ∧ jj < m - 1 ∧
      k = m - 1 - jj) ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii jj) σ) ?_ ?_
    · apply spec_ex; intro S; apply spec_ex; intro ii; apply spec_ex; intro jj
      apply spec_pure; rintro ⟨hI, hj, rfl⟩
      refine spec_pre (P' := fun σ => S.length = m ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii jj) σ)
        ?_ (fun σ h => ⟨PL_len h hLm, h⟩)
      apply spec_pure; intro hS
      exact part_body hLm hI hj hS
    · rintro σ ⟨⟨S, ii, jj, hI, hp⟩, hb, hk⟩
      obtain ⟨_, _, _, hhi, _, _, hjv⟩ := id hp
      rw [ev_guard, hhi, hjv] at hb
      have hb' : (lo : Int) + jj < (lo : Int) + m - 1 := by simpa using hb
      simp only [pMeas, hhi, hjv] at hk
      exact ⟨S, ii, jj, ⟨hI, by omega, by omega⟩, hp⟩
  · rintro σ ⟨S, ii, jj, hI, hp⟩ hb
    obtain ⟨_, _, _, hhi, _, _, hjv⟩ := id hp
    rw [ev_guard, hhi, hjv] at hb
    have hb' : ¬ ((lo : Int) + jj < (lo : Int) + m - 1) := by simpa using hb
    have e : jj = m - 1 := by have := hI.2.1; omega
    subst e
    exact ⟨rfl, S, ii, hI, hp⟩

theorem part_tail {lo m L : Nat} {S0 : List Int} (hLm : lo + m ≤ L) (hm : 2 ≤ m) :
    Spec F (Rs lo m) (Gs lo m) (pX lo m L S0) tailBody (pPost lo m L S0) := by
  have hg := good_Rs lo m lo m
  refine spec_pre (P' := fun σ => ∃ S, ∃ ii, pInv S0 S m ii (m-1) ∧
    PL lo m L S (locJ lo (get S0 (m-1)) ii (m-1)) σ) ?_ (fun σ h => h)
  apply spec_ex; intro S; apply spec_ex; intro ii; apply spec_pure; intro hI
  refine spec_pre (P' := fun σ => S.length = m ∧ PL lo m L S (locJ lo (get S0 (m-1)) ii (m-1)) σ)
    ?_ (fun σ h => ⟨PL_len h hLm, h⟩)
  apply spec_pure; intro hS
  have hiim : ii < m := by have := hI.1; omega
  unfold tailBody
  refine spec_seq hg (Q := PL lo m L S (fun ℓ => locJ lo (get S0 (m-1)) ii (m-1) ℓ ∧
    ℓ ⟨"t"⟩ = get S ii)) ?_ ?_
  · apply spec_assignPL (by simp) (by simp)
    intro σ hp
    obtain ⟨_, _, _, _, hpiv, hi, hjv⟩ := id hp
    refine ⟨get S ii, eval_readPL hp (by rw [ev_add1', hi]; congr 1; omega) hiim hLm, ?_⟩
    simp [locJ, upd, hpiv, hi, hjv]
  refine spec_seq hg (Q := PL lo m L (S.set ii (get S0 (m-1))) (fun ℓ =>
    locJ lo (get S0 (m-1)) ii (m-1) ℓ ∧ ℓ ⟨"t"⟩ = get S ii)) ?_ ?_
  · apply spec_storePL hLm
    intro σ hp
    obtain ⟨_, _, _, _, ⟨hpiv, hi, hjv⟩, ht⟩ := id hp
    exact ⟨ii, _, by rw [ev_add1', hi]; congr 1; omega, hiim, by rw [ev_lvar, hpiv], rfl⟩
  refine spec_seq hg (Q := PL lo m L ((S.set ii (get S0 (m-1))).set (m-1) (get S ii)) (fun ℓ =>
    locJ lo (get S0 (m-1)) ii (m-1) ℓ ∧ ℓ ⟨"t"⟩ = get S ii)) ?_ ?_
  · apply spec_storePL hLm
    intro σ hp
    obtain ⟨_, _, _, hhi, ⟨hpiv, hi, hjv⟩, ht⟩ := id hp
    exact ⟨m-1, _, by rw [ev_lvar, hhi]; congr 1; omega, by omega, by rw [ev_lvar, ht], rfl⟩
  · apply spec_retv hg stb_PL stab_pPost
    intro σ hp
    obtain ⟨hlen, hseg, _, _, ⟨hpiv, hi, hjv⟩, ht⟩ := id hp
    obtain ⟨f1, f2, f3, f4⟩ := pFinal hI hS hm
    refine ⟨(lo : Int) + ii, by rw [ev_add1', hi]; congr 1; omega, ii, rfl, hlen, f2, ?_, ?_, ?_⟩
    · rw [hseg]; exact f1
    · rw [hseg]; exact f3
    · rw [hseg]; exact f4

theorem part_head {lo m L : Nat} {S0 : List Int} (hLm : lo + m ≤ L) (hm : 2 ≤ m) :
    Spec F (Rs lo m) (Gs lo m) (PL lo m L S0 (fun _ => True))
      ("piv" ::= A "a" (V "hi") ;; "i" ::= V "lo" - 1 ;; "j" ::= V "lo" ;;
        Programs.ParallelQuickSort.partitionLoop ;; tailBody) (pPost lo m L S0) := by
  have hg := good_Rs lo m lo m
  refine spec_seq hg (Q := PL lo m L S0 (fun ℓ => ℓ ⟨"piv"⟩ = get S0 (m-1))) ?_ ?_
  · apply spec_assignPL (by simp) (by simp)
    intro σ hp
    obtain ⟨_, _, _, hhi, _⟩ := id hp
    refine ⟨get S0 (m-1), eval_readPL hp (by rw [ev_lvar, hhi]; congr 1; omega) (by omega) hLm, ?_⟩
    simp [upd]
  refine spec_seq hg (Q := PL lo m L S0 (fun ℓ => ℓ ⟨"piv"⟩ = get S0 (m-1) ∧
    ℓ ⟨"i"⟩ = (lo : Int) - 1)) ?_ ?_
  · apply spec_assignPL (by simp) (by simp)
    intro σ hp
    obtain ⟨_, _, hlo, _, hpiv⟩ := id hp
    refine ⟨_, rfl, ?_⟩
    simp [upd, hpiv, hlo]
  refine spec_seq hg (Q := pJ lo m L S0) ?_ ?_
  · refine spec_post (spec_assignPL (B := locJ lo (get S0 (m-1)) 0 0) (by simp) (by simp) ?_) ?_
    · intro σ hp
      obtain ⟨_, _, hlo, _, hpiv, hi⟩ := id hp
      refine ⟨_, rfl, ?_⟩
      simp [locJ, upd, hpiv, hi, hlo]
    · rintro r σ ⟨rfl, hp⟩
      exact ⟨rfl, S0, 0, 0, pInv_init, hp⟩
  refine spec_seq hg (Q := pX lo m L S0) (part_loop hLm hm) ?_
  exact part_tail hLm hm

theorem part_spec (γ : GlobalState) {lo m : Nat} (hLm : lo + m ≤ (γ.arrs aV).length) (hm : 2 ≤ m) :
    WP F (Rs lo m) (Gs lo m) (pPost lo m (γ.arrs aV).length (seg (γ.arrs aV) lo m))
      (.src (Programs.ParallelQuickSort.partition.body.toC))
      (calleeEntry γ Programs.ParallelQuickSort.partition [(lo : Int), (lo : Int) + (m : Int) - 1]) := by
  refine part_head (F := F) hLm hm _ ⟨rfl, rfl, ?_, ?_, trivial⟩ <;>
    simp [calleeEntry, assignParams, upd, Programs.ParallelQuickSort.partition]

end PartProof2

/-! ## The program's procedure table and the call rules -/

def PQF : ProcTable := Programs.ParallelQuickSort.program.table

theorem hF_part : PQF ⟨"partition"⟩ = some Programs.ParallelQuickSort.partition := by
  simp [PQF, CProgram.table, tableOf, findProc, Programs.ParallelQuickSort.program]

theorem hF_qs : PQF ⟨"quicksort"⟩ = some Programs.ParallelQuickSort.quicksort := by
  simp [PQF, CProgram.table, tableOf, findProc, Programs.ParallelQuickSort.program]

def qPostG (lo m L : Nat) (S0 : List Int) (r : Rt) (σ : State) : Prop :=
  r = .src (.basic .skip) ∧ (σ.glob.arrs aV).length = L ∧
  (seg (σ.glob.arrs aV) lo m).Pairwise (· ≤ ·) ∧ (seg (σ.glob.arrs aV) lo m).Perm S0

def qPost (lo m : Nat) (A0 : List Int) : Rt → State → Prop := qPostG lo m A0.length (seg A0 lo m)

def QSpecAt (m : Nat) : Prop := ∀ (lo : Nat) (γ : GlobalState), lo + m ≤ (γ.arrs aV).length →
  WP PQF (Rs lo m) (Gs lo m) (qPost lo m (γ.arrs aV))
    (.src (Programs.ParallelQuickSort.quicksort.body.toC))
    (calleeEntry γ Programs.ParallelQuickSort.quicksort [(lo : Int), (lo : Int) + (m : Int) - 1])

theorem qs_call {R G : GlobalState → GlobalState → Prop} (hg : Good R G) {lo m : Nat}
    (hq : QSpecAt m)
    (hR : ∀ a b, R a b → Rs lo m a b) (hG : ∀ a b, Gs lo m a b → G a b)
    {P : State → Prop} (hP : Stb R P) {args : List Expr} {Φ : Rt → State → Prop} (hΦ : Stab R Φ)
    (I : State → GlobalState → Prop) (hI0 : ∀ σ, P σ → I σ σ.glob)
    (hIR : ∀ σ a b, I σ a → R a b → I σ b) (hIG : ∀ σ a b, I σ a → Gs lo m a b → I σ b)
    (hpre : ∀ σ, P σ → evalArgs args σ = .ok [(lo : Int), (lo : Int) + (m : Int) - 1] ∧
      lo + m ≤ (σ.glob.arrs aV).length)
    (hpost : ∀ σ γ', P σ → I σ γ' → (γ'.arrs aV).length = (σ.glob.arrs aV).length →
      (seg (γ'.arrs aV) lo m).Pairwise (· ≤ ·) →
      (seg (γ'.arrs aV) lo m).Perm (seg (σ.glob.arrs aV) lo m) →
      Φ (.src (.basic .skip)) ⟨γ', σ.loc⟩) :
    Spec PQF R G P (.call ⟨"quicksort"⟩ args) Φ := by
  apply spec_call hg hP
  intro σ hp
  obtain ⟨hargs, hLm⟩ := hpre σ hp
  refine ⟨_, _, hargs, hF_qs, ?_⟩
  have h1 := hq lo σ.glob hLm
  have h2 := wp_weaken (R := R) (G := Gs lo m) hR (fun _ _ h => h) h1
  have h3 := wp_inv (σ := calleeEntry σ.glob Programs.ParallelQuickSort.quicksort
    [(lo : Int), (lo : Int) + (m : Int) - 1]) (I σ) (hIR σ) (hIG σ) (hI0 σ hp) h2
  have h4 := wp_weaken (R := R) (G := G) (fun _ _ h => h) hG h3
  refine wp_frame h4 ?_ ?_
  · rintro σ' ⟨⟨-, hlen, hs, hperm⟩, hI⟩
    exact ⟨_, _, rfl, hg.gr _,
      wp_done hΦ (fun _ _ => nostep_skip) (hpost σ σ'.glob hp hI hlen hs hperm)⟩
  · rintro mv σ' ⟨⟨h, -⟩, -⟩; cases h

theorem part_call {R G : GlobalState → GlobalState → Prop} (hg : Good R G) {lo m : Nat}
    (hR : ∀ a b, R a b → Rs lo m a b) (hG : ∀ a b, Gs lo m a b → G a b)
    {P : State → Prop} (hP : Stb R P) {args : List Expr} {Φ : Rt → State → Prop} (hΦ : Stab R Φ)
    (hpre : ∀ σ, P σ → evalArgs args σ = .ok [(lo : Int), (lo : Int) + (m : Int) - 1] ∧
      lo + m ≤ (σ.glob.arrs aV).length ∧ 2 ≤ m)
    (hpost : ∀ σ (γ' : GlobalState) (p : Nat), P σ → γ'.vars = σ.glob.vars →
      (γ'.arrs aV).length = (σ.glob.arrs aV).length → p < m →
      (seg (γ'.arrs aV) lo m).Perm (seg (σ.glob.arrs aV) lo m) →
      (∀ k, k < p → get (seg (γ'.arrs aV) lo m) k ≤ get (seg (γ'.arrs aV) lo m) p) →
      (∀ k, p < k → k < m → get (seg (γ'.arrs aV) lo m) p ≤ get (seg (γ'.arrs aV) lo m) k) →
      Φ (.src (.basic .skip)) ⟨γ', upd σ.loc ⟨"p"⟩ ((lo : Int) + p)⟩) :
    Spec PQF R G P (.lcall ⟨"p"⟩ ⟨"partition"⟩ args) Φ := by
  apply spec_lcall hg hP
  intro σ hp
  obtain ⟨hargs, hLm, hm⟩ := hpre σ hp
  refine ⟨_, _, hargs, hF_part, ?_⟩
  have h1 := part_spec (F := PQF) σ.glob hLm hm
  have h2 := wp_weaken (R := R) (G := Gs lo m) hR (fun _ _ h => h) h1
  have h3 := wp_inv (σ := calleeEntry σ.glob Programs.ParallelQuickSort.partition
    [(lo : Int), (lo : Int) + (m : Int) - 1]) (fun γ' : GlobalState => γ'.vars = σ.glob.vars)
    (fun a b ha hab => (hR a b hab).1.trans ha)
    (fun a b (ha : a.vars = σ.glob.vars) (hab : Gs lo m a b) => hab.1.trans ha) rfl h2
  have h4 := wp_weaken (R := R) (G := G) (fun _ _ h => h) hG h3
  refine wp_frame h4 ?_ ?_
  · rintro σ' ⟨⟨p, h, -⟩, -⟩; cases h
  · rintro mv σ' ⟨⟨p, h, hlen, hpm, hperm, hl, hr⟩, hv⟩
    cases h
    exact ⟨_, _, rfl, hg.gr _,
      wp_done hΦ (fun _ _ => nostep_skip) (hpost σ σ'.glob p hp hv hlen hpm hperm hl hr)⟩

/-! ## Assembling a sorted segment -/

theorem split3 {S : List Int} {m pp : Nat} (hl : S.length = m) (h : pp < m) :
    S = seg S 0 pp ++ ([get S pp] ++ seg S (pp+1) (m-pp-1)) := by
  have e1 : seg S 0 m = S := by rw [← hl]; exact seg_full
  have e2 := @seg_split S 0 pp (m - pp) (by omega)
  have e3 := @seg_split S pp 1 (m - pp - 1) (by omega)
  rw [show pp + (m - pp) = m by omega, e1, Nat.zero_add] at e2
  rw [show 1 + (m - pp - 1) = m - pp by omega, seg_one (by omega)] at e3
  rw [e3] at e2
  exact e2

theorem mem_seg {S : List Int} {a b : Nat} {x : Int} (hx : x ∈ seg S a b) (hab : a + b ≤ S.length) :
    ∃ j, a ≤ j ∧ j < a + b ∧ get S j = x := by
  rw [LHL.Lib.mem_iff_getD] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [length_seg hab] at hi
  exact ⟨a + i, by omega, by omega, (by rw [get_seg, if_pos hi] : get (seg S a b) i = get S (a + i)).symm⟩

theorem pairwise_short {l : List Int} (h : l.length ≤ 1) : l.Pairwise (· ≤ ·) := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [a], _ => exact List.pairwise_singleton _ a
  | _ :: _ :: _, h => simp at h

theorem assemble {S S2 : List Int} {m pp : Nat} (hS : S.length = m) (hS2 : S2.length = m)
    (hpp : pp < m)
    (hl : ∀ k, k < pp → get S k ≤ get S pp) (hr : ∀ k, pp < k → k < m → get S pp ≤ get S k)
    (hLp : (seg S2 0 pp).Perm (seg S 0 pp)) (hLs : (seg S2 0 pp).Pairwise (· ≤ ·))
    (hM : get S2 pp = get S pp)
    (hRp : (seg S2 (pp+1) (m-pp-1)).Perm (seg S (pp+1) (m-pp-1)))
    (hRs : (seg S2 (pp+1) (m-pp-1)).Pairwise (· ≤ ·)) :
    S2.Perm S ∧ S2.Pairwise (· ≤ ·) := by
  have e := split3 hS hpp
  have e2 := split3 hS2 hpp
  have memL : ∀ x, x ∈ seg S2 0 pp → x ≤ get S pp := by
    intro x hx
    obtain ⟨j, -, hj, rfl⟩ := mem_seg (hLp.mem_iff.mp hx) (by omega)
    exact hl j (by omega)
  have memR : ∀ x, x ∈ seg S2 (pp+1) (m-pp-1) → get S pp ≤ x := by
    intro x hx
    obtain ⟨j, hj1, hj2, rfl⟩ := mem_seg (hRp.mem_iff.mp hx) (by omega)
    exact hr j (by omega) (by omega)
  constructor
  · have h := hLp.append ((List.Perm.refl [get S pp]).append hRp)
    rw [← e, ← hM, ← e2] at h
    exact h
  · have h : (seg S2 0 pp ++ ([get S pp] ++ seg S2 (pp+1) (m-pp-1))).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hLs, ?_, ?_⟩
      · simp only [List.singleton_append, List.pairwise_cons]; exact ⟨memR, hRs⟩
      · intro a ha b hb
        simp only [List.singleton_append, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact memL a ha
        · exact Int.le_trans (memL a ha) (memR b hb)
    rw [← hM, ← e2] at h
    exact h

theorem Rs_sub {lo m lo' m' : Nat} {a b : GlobalState} (h : Rs lo m a b) (h1 : lo ≤ lo')
    (h2 : lo' + m' ≤ lo + m) : Rs lo' m' a b :=
  ⟨h.1, h.2.1, fun k hk1 hk2 => h.2.2 k (by omega) (by omega)⟩

theorem Gs_sub {lo m lo' m' : Nat} {a b : GlobalState} (h : Gs lo' m' a b) (h1 : lo ≤ lo')
    (h2 : lo' + m' ≤ lo + m) : Gs lo m a b :=
  ⟨h.1, h.2.1, fun k hk => h.2.2 k (by omega)⟩

def qPart (S0 S : List Int) (m pp : Nat) : Prop :=
  pp < m ∧ S.Perm S0 ∧ (∀ k, k < pp → get S k ≤ get S pp) ∧
  (∀ k, pp < k → k < m → get S pp ≤ get S k)

def qL (S S' : List Int) (m pp : Nat) : Prop :=
  (seg S' 0 pp).Perm (seg S 0 pp) ∧ (seg S' 0 pp).Pairwise (· ≤ ·) ∧
  ∀ k, pp ≤ k → k < m → get S' k = get S k

def locP (lo pp : Nat) (ℓ : Var → Int) : Prop := ℓ ⟨"p"⟩ = (lo : Int) + pp

def qQ1 (lo m L : Nat) (S0 : List Int) (σ : State) : Prop :=
  ∃ S pp, qPart S0 S m pp ∧ PL lo m L S (locP lo pp) σ

def qQ2 (lo m L : Nat) (S0 : List Int) (σ : State) : Prop :=
  ∃ S pp S', (qPart S0 S m pp ∧ qL S S' m pp) ∧ PL lo m L S' (locP lo pp) σ

theorem stb_qQ1 {lo m L : Nat} {S0 : List Int} : Stb (Rs lo m) (qQ1 lo m L S0) := by
  rintro σ γ ⟨S, pp, h1, h2⟩ hR; exact ⟨S, pp, h1, stb_PL _ _ h2 hR⟩
theorem stb_qQ2 {lo m L : Nat} {S0 : List Int} : Stb (Rs lo m) (qQ2 lo m L S0) := by
  rintro σ γ ⟨S, pp, S', h1, h2⟩ hR; exact ⟨S, pp, S', h1, stb_PL _ _ h2 hR⟩
theorem stab_qPostG {lo m L : Nat} {S0 : List Int} : Stab (Rs lo m) (qPostG lo m L S0) := by
  rintro r σ γ ⟨h1, h2, h3, h4⟩ hR
  have e1 : (γ.arrs aV).length = L := by rw [← h2]; exact hR.2.1
  have e2 : seg (γ.arrs aV) lo m = seg (σ.glob.arrs aV) lo m := seg_of_Rs hR
  exact ⟨h1, e1, by rw [e2]; exact h3, by rw [e2]; exact h4⟩

theorem qsbody_eq : Programs.ParallelQuickSort.quicksort.body =
    .ite (V "lo" <? V "hi") (("p" ::= CALL "partition" [V "lo", V "hi"]) ;;
      CALL "quicksort" [V "lo", V "p" - 1] ;; CALL "quicksort" [V "p" + 1, V "hi"]) .skip := rfl

theorem ok2 {a b c d : Int} (h1 : a = c) (h2 : b = d) :
    (Except.ok [a, b] : Except Fault (List Int)) = .ok [c, d] := by rw [h1, h2]

theorem qs_bodyG {lo m L : Nat} {S0 : List Int} (hS0 : S0.length = m) (hLm : lo + m ≤ L)
    (ih : ∀ m', m' < m → QSpecAt m') :
    Spec PQF (Rs lo m) (Gs lo m) (PL lo m L S0 (fun _ => True))
      Programs.ParallelQuickSort.quicksort.body (qPostG lo m L S0) := by
  have hg := good_Rs lo m lo m
  rw [qsbody_eq]
  apply spec_ite hg stb_PL (fun σ _ => ⟨_, rfl⟩)
  · refine spec_pre (P' := fun σ => 2 ≤ m ∧ PL lo m L S0 (fun _ => True) σ) ?_ ?_
    · apply spec_pure; intro hm
      refine spec_seq hg (Q := qQ1 lo m L S0) ?_ ?_
      · refine part_call hg (fun _ _ h => h) (fun _ _ h => h) stb_PL (stab_post stb_qQ1) ?_ ?_
        · intro σ hp
          obtain ⟨hlen, _, hlo, hhi, _⟩ := id hp
          refine ⟨?_, by rw [hlen]; exact hLm, hm⟩
          show Except.ok [σ.loc ⟨"lo"⟩, σ.loc ⟨"hi"⟩] = _
          rw [hlo, hhi]
        · intro σ γ' p hp hv hlen hpm hperm hl hr
          obtain ⟨hlen0, hseg0, hlo, hhi, _⟩ := id hp
          refine ⟨rfl, seg (γ'.arrs aV) lo m, p, ⟨hpm, by rw [← hseg0]; exact hperm, hl, hr⟩, ?_⟩
          refine ⟨by rw [hlen, hlen0], rfl, ?_, ?_, ?_⟩ <;> simp [upd, hlo, hhi, locP]
      refine spec_seq hg (Q := qQ2 lo m L S0) ?_ ?_
      · refine spec_pre (P' := fun σ => ∃ S, ∃ pp, qPart S0 S m pp ∧ PL lo m L S (locP lo pp) σ)
          ?_ (fun σ h => h)
        apply spec_ex; intro S; apply spec_ex; intro pp; apply spec_pure; intro hq
        have hpp := hq.1
        refine qs_call hg (ih pp hpp) (fun a b h => Rs_sub h (Nat.le_refl _) (by omega))
          (fun a b h => Gs_sub h (Nat.le_refl _) (by omega)) stb_PL (stab_post stb_qQ2)
          (fun σ γ' => (γ'.arrs aV).length = (σ.glob.arrs aV).length ∧
            ∀ k, lo + pp ≤ k → k < lo + m → get (γ'.arrs aV) k = get (σ.glob.arrs aV) k)
          (fun σ _ => ⟨rfl, fun _ _ _ => rfl⟩) ?_ ?_ ?_ ?_
        · rintro σ a b ⟨h1, h2⟩ ⟨_, h3, h4⟩
          exact ⟨h3.trans h1, fun k hk1 hk2 => (h4 k (by omega) hk2).trans (h2 k hk1 hk2)⟩
        · rintro σ a b ⟨h1, h2⟩ ⟨_, h3, h4⟩
          exact ⟨h3.trans h1, fun k hk1 hk2 => (h4 k (Or.inr hk1)).trans (h2 k hk1 hk2)⟩
        · intro σ hp
          obtain ⟨hlen, _, hlo, hhi, hpv⟩ := id hp
          refine ⟨?_, by rw [hlen]; omega⟩
          show Except.ok [σ.loc ⟨"lo"⟩, σ.loc ⟨"p"⟩ - 1] = _
          rw [hlo, hpv]
        · rintro σ γ' hp ⟨hI1, hI2⟩ hlen hs hperm
          obtain ⟨hlen0, hseg0, hlo, hhi, hpv⟩ := id hp
          refine ⟨rfl, S, pp, seg (γ'.arrs aV) lo m, ⟨hq, ?_⟩,
            ⟨by rw [hlen, hlen0], rfl, hlo, hhi, hpv⟩⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [seg_seg (by omega), Nat.add_zero, ← hseg0, seg_seg (by omega), Nat.add_zero]
            exact hperm
          · rw [seg_seg (by omega), Nat.add_zero]; exact hs
          · intro k hk1 hk2
            rw [← hseg0, get_seg, get_seg, if_pos hk2, if_pos hk2]
            exact hI2 _ (by omega) (by omega)
      · refine spec_pre (P' := fun σ => ∃ S, ∃ pp, ∃ S', (qPart S0 S m pp ∧ qL S S' m pp) ∧
          PL lo m L S' (locP lo pp) σ) ?_ (fun σ h => h)
        apply spec_ex; intro S; apply spec_ex; intro pp; apply spec_ex; intro S'
        apply spec_pure; rintro ⟨hq, hql⟩
        have hpp := hq.1
        have hSlen : S.length = m := by rw [hq.2.1.length_eq, hS0]
        refine qs_call (lo := lo + pp + 1) (m := m - pp - 1) hg (ih (m - pp - 1) (by omega))
          (fun a b h => Rs_sub h (by omega) (by omega))
          (fun a b h => Gs_sub h (by omega) (by omega)) stb_PL stab_qPostG
          (fun σ γ' => (γ'.arrs aV).length = (σ.glob.arrs aV).length ∧
            ∀ k, lo ≤ k → k < lo + pp + 1 → get (γ'.arrs aV) k = get (σ.glob.arrs aV) k)
          (fun σ _ => ⟨rfl, fun _ _ _ => rfl⟩) ?_ ?_ ?_ ?_
        · rintro σ a b ⟨h1, h2⟩ ⟨_, h3, h4⟩
          exact ⟨h3.trans h1, fun k hk1 hk2 => (h4 k hk1 (by omega)).trans (h2 k hk1 hk2)⟩
        · rintro σ a b ⟨h1, h2⟩ ⟨_, h3, h4⟩
          exact ⟨h3.trans h1, fun k hk1 hk2 => (h4 k (Or.inl hk2)).trans (h2 k hk1 hk2)⟩
        · intro σ hp
          obtain ⟨hlen, _, hlo, hhi, hpv⟩ := id hp
          refine ⟨?_, by rw [hlen]; omega⟩
          show Except.ok [σ.loc ⟨"p"⟩ + 1, σ.loc ⟨"hi"⟩] = _
          rw [hhi, hpv]
          exact ok2 (by push_cast; omega) (by push_cast; omega)
        · rintro σ γ' hp ⟨hI1, hI2⟩ hlen hs hperm
          obtain ⟨hlen0, hseg0, hlo, hhi, hpv⟩ := id hp
          have hlenL : (γ'.arrs aV).length = L := by rw [hlen, hlen0]
          have hS2len : (seg (γ'.arrs aV) lo m).length = m := length_seg (by omega)
          -- the left part and the pivot are those of S'
          have hleft : ∀ k, k < pp + 1 → get (seg (γ'.arrs aV) lo m) k = get S' k := by
            intro k hk
            rw [← hseg0, get_seg, get_seg, if_pos (by omega), if_pos (by omega)]
            exact hI2 _ (by omega) (by omega)
          have hS'len : S'.length = m := by rw [← hseg0]; exact length_seg (by omega)
          have eL : seg (seg (γ'.arrs aV) lo m) 0 pp = seg S' 0 pp := by
            apply seg_ext (by rw [hS2len, hS'len])
            intro k _ hk; exact hleft k (by omega)
          have eR1 : seg (seg (γ'.arrs aV) lo m) (pp+1) (m-pp-1) =
              seg (γ'.arrs aV) (lo + pp + 1) (m - pp - 1) := by
            rw [seg_seg (by omega)]; congr 1
          have eR2 : seg S' (pp+1) (m-pp-1) = seg (σ.glob.arrs aV) (lo + pp + 1) (m - pp - 1) := by
            rw [← hseg0, seg_seg (by omega)]; congr 1
          have eR3 : seg S' (pp+1) (m-pp-1) = seg S (pp+1) (m-pp-1) := by
            apply seg_ext (by rw [hS'len, hSlen])
            intro k hk1 hk2; exact hql.2.2 k (by omega) (by omega)
          obtain ⟨hP, hSorted⟩ := assemble hSlen hS2len hpp hq.2.2.1 hq.2.2.2
            (by rw [eL]; exact hql.1) (by rw [eL]; exact hql.2.1)
            (by rw [hleft pp (by omega)]; exact hql.2.2 pp (Nat.le_refl _) hpp)
            (by rw [eR1, ← eR3, eR2]; exact hperm) (by rw [eR1]; exact hs)
          exact ⟨rfl, hlenL, hSorted, hP.trans hq.2.1⟩
    · rintro σ ⟨hp, hb⟩
      refine ⟨?_, hp⟩
      obtain ⟨_, _, hlo, hhi, _⟩ := id hp
      have : evalBExpr (V "lo" <? V "hi") σ = .ok (decide (σ.loc ⟨"lo"⟩ < σ.loc ⟨"hi"⟩)) := rfl
      rw [this, hlo, hhi] at hb
      have : (lo : Int) < (lo : Int) + m - 1 := by simpa using hb
      omega
  · apply spec_skip stab_qPostG
    rintro σ ⟨hp, hb⟩
    obtain ⟨hlen, hseg, hlo, hhi, _⟩ := id hp
    have : evalBExpr (V "lo" <? V "hi") σ = .ok (decide (σ.loc ⟨"lo"⟩ < σ.loc ⟨"hi"⟩)) := rfl
    rw [this, hlo, hhi] at hb
    have hm : ¬ ((lo : Int) < (lo : Int) + m - 1) := by simpa using hb
    refine ⟨rfl, hlen, ?_, by rw [hseg]⟩
    rw [hseg]; exact pairwise_short (by omega)

theorem qs_spec : ∀ m, QSpecAt m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro lo γ hLm
  exact qs_bodyG (length_seg hLm) hLm ih _ ⟨rfl, rfl,
    by simp [calleeEntry, assignParams, upd, Programs.ParallelQuickSort.quicksort],
    by simp [calleeEntry, assignParams, upd, Programs.ParallelQuickSort.quicksort], trivial⟩

/-! ## The main program -/

theorem stb_eq {P : State → Prop} : Stb (fun a b => a = b) P := by
  rintro ⟨g, l⟩ γ h rfl; exact h
theorem stab_eq {Φ : Rt → State → Prop} : Stab (fun a b => a = b) Φ := by
  rintro r ⟨g, l⟩ γ h rfl; exact h

theorem main_guard (σ : State) : evalBExpr (0 <? G "n" - 1) σ =
    .ok (decide (0 < σ.glob.vars ⟨"n"⟩ - 1)) := rfl

def topPost (σ₀ : State) : Rt → State → Prop := fun _ σ =>
  (σ.glob.arrs aV).Pairwise (· ≤ ·) ∧ (σ.glob.arrs aV).Perm (σ₀.glob.arrs aV)

theorem seg_full' {l : List Int} {N : Nat} (h : l.length = N) : seg l 0 N = l := by
  rw [← h]; exact seg_full

theorem threads_wp (σ₀ : State) (N : Nat) (hlen : (σ₀.glob.arrs aV).length = N)
    (hn : σ₀.glob.vars ⟨"n"⟩ = (N : Int)) (γ' : GlobalState) (p : Nat)
    (hv : γ'.vars = σ₀.glob.vars) (hlen' : (γ'.arrs aV).length = N) (hpm : p < N)
    (hperm : (seg (γ'.arrs aV) 0 N).Perm (seg (σ₀.glob.arrs aV) 0 N))
    (hl : ∀ k, k < p → get (seg (γ'.arrs aV) 0 N) k ≤ get (seg (γ'.arrs aV) 0 N) p)
    (hr : ∀ k, p < k → k < N → get (seg (γ'.arrs aV) 0 N) p ≤ get (seg (γ'.arrs aV) 0 N) k)
    (ℓ : Var → Int) (hℓ : ℓ ⟨"p"⟩ = ((0 : Nat) : Int) + p) :
    WP PQF (fun a b => a = b) (fun _ _ => True) (topPost σ₀)
      (.par ℓ (.src Programs.ParallelQuickSort.left) ℓ (.src Programs.ParallelQuickSort.right))
      ⟨γ', ℓ⟩ := by
  let m2 := N - p - 1
  let Φ₁ : Rt → State → Prop := fun r σ => r = .src (.basic .skip) ∧ (σ.glob.arrs aV).length = N ∧
    (seg (σ.glob.arrs aV) 0 p).Pairwise (· ≤ ·) ∧
    (seg (σ.glob.arrs aV) 0 p).Perm (seg (γ'.arrs aV) 0 p) ∧ get (σ.glob.arrs aV) p = get (γ'.arrs aV) p
  let Φ₂ : Rt → State → Prop := fun r σ => r = .src (.basic .skip) ∧ (σ.glob.arrs aV).length = N ∧
    (seg (σ.glob.arrs aV) (p+1) m2).Pairwise (· ≤ ·) ∧
    (seg (σ.glob.arrs aV) (p+1) m2).Perm (seg (γ'.arrs aV) (p+1) m2)
  have hT1 : WP PQF (Gs (p+1) m2) (Gs 0 p) Φ₁ (.src Programs.ParallelQuickSort.left) ⟨γ', ℓ⟩ := by
    show WP _ _ _ _ (.src (.basic (.call ⟨"quicksort"⟩ [0, V "p" - 1]))) _
    refine qs_call (lo := 0) (m := p) (good_Gs _ _ _ _) (qs_spec p)
      (fun a b h => ⟨h.1, h.2.1, fun k _ hk => h.2.2 k (Or.inl (by omega))⟩) (fun _ _ h => h)
      (P := fun σ => σ.loc = ℓ ∧ Gs (p+1) m2 γ' σ.glob)
      (fun σ γ h hγ => ⟨h.1, Gs_trans h.2 hγ⟩) ?_
      (fun σ γ'' => (γ''.arrs aV).length = (σ.glob.arrs aV).length ∧
        get (γ''.arrs aV) p = get (σ.glob.arrs aV) p)
      (fun σ _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_ _ ⟨rfl, Gs_refl _ _ _⟩
    · rintro r σ γ ⟨h1, h2, h3, h4, h5⟩ hγ
      refine ⟨h1, by rw [← h2]; exact hγ.2.1, ?_, ?_, ?_⟩
      · rw [seg_ext hγ.2.1 (fun k _ hk => hγ.2.2 k (Or.inl (by omega)))]; exact h3
      · rw [seg_ext hγ.2.1 (fun k _ hk => hγ.2.2 k (Or.inl (by omega)))]; exact h4
      · rw [hγ.2.2 p (Or.inl (by omega))]; exact h5
    · rintro σ a b ⟨h1, h2⟩ hab
      exact ⟨hab.2.1.trans h1, (hab.2.2 p (Or.inl (by omega))).trans h2⟩
    · rintro σ a b ⟨h1, h2⟩ hab
      exact ⟨hab.2.1.trans h1, (hab.2.2 p (Or.inr (by omega))).trans h2⟩
    · rintro σ ⟨hl1, hg1⟩
      refine ⟨?_, by rw [hg1.2.1, hlen']; omega⟩
      show Except.ok [0, σ.loc ⟨"p"⟩ - 1] = _
      rw [hl1, hℓ]
      exact ok2 (by simp) rfl
    · rintro σ γ'' ⟨hl1, hg1⟩ ⟨hI1, hI2⟩ hlen2 hs hp
      refine ⟨rfl, by rw [hlen2, hg1.2.1, hlen'], hs, ?_, by rw [hI2, hg1.2.2 p (Or.inl (by omega))]⟩
      rw [← seg_ext hg1.2.1 (fun k _ hk => hg1.2.2 k (Or.inl (by omega)))]; exact hp
  have hT2 : WP PQF (Gs 0 p) (Gs (p+1) m2) Φ₂ (.src Programs.ParallelQuickSort.right) ⟨γ', ℓ⟩ := by
    show WP _ _ _ _ (.src (.basic (.call ⟨"quicksort"⟩ [V "p" + 1, G "n" - 1]))) _
    refine qs_call (lo := p + 1) (m := m2) (good_Gs _ _ _ _) (qs_spec m2)
      (fun a b h => ⟨h.1, h.2.1, fun k hk _ => h.2.2 k (Or.inr (by omega))⟩) (fun _ _ h => h)
      (P := fun σ => σ.loc = ℓ ∧ Gs 0 p γ' σ.glob)
      (fun σ γ h hγ => ⟨h.1, Gs_trans h.2 hγ⟩) ?_
      (fun σ γ'' => (γ''.arrs aV).length = (σ.glob.arrs aV).length)
      (fun σ _ => rfl) ?_ ?_ ?_ ?_ _ ⟨rfl, Gs_refl _ _ _⟩
    · rintro r σ γ ⟨h1, h2, h3, h4⟩ hγ
      refine ⟨h1, by rw [← h2]; exact hγ.2.1, ?_, ?_⟩
      · rw [seg_ext hγ.2.1 (fun k hk _ => hγ.2.2 k (Or.inr (by omega)))]; exact h3
      · rw [seg_ext hγ.2.1 (fun k hk _ => hγ.2.2 k (Or.inr (by omega)))]; exact h4
    · rintro σ a b h1 hab; exact hab.2.1.trans h1
    · rintro σ a b h1 hab; exact hab.2.1.trans h1
    · rintro σ ⟨hl1, hg1⟩
      refine ⟨?_, by rw [hg1.2.1, hlen']; omega⟩
      show Except.ok [σ.loc ⟨"p"⟩ + 1, σ.glob.vars ⟨"n"⟩ - 1] = _
      rw [hl1, hℓ, hg1.1, hv, hn]
      exact ok2 (by push_cast; omega) (by push_cast; omega)
    · rintro σ γ'' ⟨hl1, hg1⟩ hI1 hlen2 hs hp
      refine ⟨rfl, by rw [hlen2, hg1.2.1, hlen'], hs, ?_⟩
      rw [← seg_ext hg1.2.1 (fun k hk _ => hg1.2.2 k (Or.inr (by omega)))]; exact hp
  intro n
  refine W_par (R₁ := Gs (p+1) m2) (G₁ := Gs 0 p) (R₂ := Gs 0 p) (G₂ := Gs (p+1) m2)
    (Φ₁ := Φ₁) (Φ₂ := Φ₂) (fun _ _ h => h) (fun _ _ h => h)
    (fun a b h => by subst h; exact Gs_refl _ _ _) (fun a b h => by subst h; exact Gs_refl _ _ _)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) ?_ n _ _ _ _ _ (hT1 n) (hT2 n)
  rintro r₁ r₂ γf ℓ₁ ℓ₂ _ _ ⟨_, hl1, hs1, hp1, hpiv⟩ ⟨_, -, hs2, hp2⟩
  dsimp only at hl1 hs1 hp1 hpiv hs2 hp2
  refine wp_done stab_eq (fun _ _ => nostep_skip) ?_
  have hS : (seg (γ'.arrs aV) 0 N).length = N := length_seg (by omega)
  have hS2 : (seg (γf.arrs aV) 0 N).length = N := length_seg (by omega)
  obtain ⟨hP, hSorted⟩ := assemble hS hS2 hpm hl hr
    (by rw [seg_seg (by omega), seg_seg (by omega)]; exact hp1)
    (by rw [seg_seg (by omega)]; exact hs1)
    (by rw [get_seg, get_seg, if_pos hpm, if_pos hpm, Nat.zero_add]; exact hpiv)
    (by rw [seg_seg (by omega), seg_seg (by omega), Nat.zero_add]; exact hp2)
    (by rw [seg_seg (by omega), Nat.zero_add]; exact hs2)
  rw [seg_full' hl1, seg_full' hlen'] at hP
  rw [seg_full' hl1] at hSorted
  rw [seg_full' hlen', seg_full' hlen] at hperm
  exact ⟨hSorted, hP.trans hperm⟩

theorem parallelQuickSort_ok :
    LHL.Conc.CHolds LHL.Conc.Programs.ParallelQuickSort.spec LHL.Conc.Programs.ParallelQuickSort.program := by
  intro σ₀ _ hpre
  obtain ⟨hn, hlen⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : Nat, (σ₀.glob.vars ⟨"n"⟩).toNat = N := ⟨_, rfl⟩
  have hnN : σ₀.glob.vars ⟨"n"⟩ = (N : Int) := by
    have : (0 : Int) ≤ σ₀.glob.vars ⟨"n"⟩ := hn
    omega
  have hlenN : (σ₀.glob.arrs aV).length = N := by rw [← hN]; exact hlen
  refine csafe_of_wp (Φ := topPost σ₀) (R := fun a b => a = b) (G := fun _ _ => True) ?_
    (fun r σ _ h => h)
  have hg := good_top
  show WP PQF _ _ _ (.src (.ite (0 <? G "n" - 1)
    (.seq (("p" ::= CALL "partition" [0, G "n" - 1]).toC)
      (.par Programs.ParallelQuickSort.left Programs.ParallelQuickSort.right)) (.basic .skip))) σ₀
  apply wp_atom hg rfl
  rintro γ rfl res hs
  cases hs with
  | ite_err hk => rw [main_guard] at hk; cases hk
  | ite_false hb =>
    rw [main_guard] at hb
    have : ¬ (0 < σ₀.glob.vars ⟨"n"⟩ - 1) := by simpa using hb
    refine ⟨_, _, rfl, trivial, wp_done stab_eq (fun _ _ => nostep_skip) ?_⟩
    refine ⟨pairwise_short ?_, List.Perm.refl _⟩
    show (σ₀.glob.arrs aV).length ≤ 1
    omega
  | ite_true hb =>
    rw [main_guard] at hb
    have hN2 : 2 ≤ N := by
      have : 0 < σ₀.glob.vars ⟨"n"⟩ - 1 := by simpa using hb
      omega
    refine ⟨_, _, rfl, trivial, ?_⟩
    apply wp_atom hg rfl
    rintro γ rfl res hs
    cases hs
    refine ⟨_, _, rfl, trivial, wp_bind ?_⟩
    refine part_call (lo := 0) (m := N) hg (fun a b h => by subst h; exact Rs_refl _ _ _)
      (fun _ _ _ => trivial) (P := fun σ => σ = ⟨σ₀.glob, σ₀.loc⟩) stb_eq stab_eq ?_ ?_ _ rfl
    · rintro σ rfl
      refine ⟨?_, ?_, hN2⟩
      · show Except.ok [0, σ₀.glob.vars ⟨"n"⟩ - 1] = _
        exact ok2 (by simp) (by rw [hnN]; simp)
      · show 0 + N ≤ (σ₀.glob.arrs aV).length
        omega
    · rintro σ γ' p rfl hv hlen' hpm hperm hl hr
      refine wp_seqDone hg ?_
      apply wp_atom hg rfl
      rintro γ rfl res hs
      cases hs
      refine ⟨_, _, rfl, trivial, ?_⟩
      exact threads_wp σ₀ N hlenN hnN γ' p hv (by rw [hlen']; exact hlenN) hpm hperm hl hr _
        (by simp [upd])
-- !task @end

end LHL.Task
