-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Reference proofs of the hoare arm: programs of
  `LHL/Examples/Programs.lean`, proved as `ProgramProvable` (or as a valid
  contract table) with the rules of `LHL/Hoare/Hoare.lean` and the
  helpers of `LHL/Hoare/HoareHelpers.lean`.  The file imports only the
  arm's scope (`LHL.Hoare.HoareHelpers`) and the programs, and no proof
  term of its own mentions `BigStep`, `Safe` or `ExactContracts`
  (`arms/hoare.json`, checked by `LHL/Tests/HoareScope.lean`).

  * `fact_valid`, `factMain_provable`: recursion, `retv`, `lcall`, through
    `specContracts_valid` and `programProvable_of_specs` with `factSpec`.
  * `arrayMax_provable`: a loop over an input array, with `while_inv`.
  * `write32_valid`: bit-vector code storing into a byte array.
  * `bytesProg_provable`: `main` through the contracts of `write32` and of
    `read32` (`read32Spec`, a contract written here).
  * `clampProg_provable`: `clamp` and `main` by Hoare.
  * `rangeProg_provable`: a short-circuit guard, by `hoare_vcg` and
    `hoare_simp`.
  * `addAll_provable`: a loop over an array with `while_framed` (the
    invariant relative to the loop-entry state, the frame for free),
    `seq_assoc'`, reads in the form `l[k]?.getD 0`, `hoare_simp_omega`.
  * `max3_provable`: calls in straight-line code, by `hoare_vcg`.
  * `bvProg_provable`: a bit-vector guard and bit-vector arithmetic.
  * `twice_provable`: calls through a framed contract
    (`Contract.framed`, `call_void_framed_bw`).
  * `countdown_derivable` (`while_bw` and `hoare_bw`),
    `once_derivable` (`while_unfold`).
  * `svBug_not_holds`, `arrayMaxBuggy_not_holds`, `divProg_not_holds`,
    `noValProg_not_holds`: refutations through the interpreter.

  The same results as `Holds`/`ProcHolds` (through soundness), and mixing
  methods (contracts from semantic proofs, calls under exact contracts),
  are in `LHL/Examples/HoareMixed.lean`, outside the arm.
-/

import LHL.Hoare.HoareHelpers
import LHL.Examples.Programs

namespace LHL.Hoare.Examples

open LHL LHL.Examples

attribute [local simp] factProc write32 read32 clampProc

/-- The values `write32` stores: byte `0` of `v`, and the bytes it
    shifts down. -/
theorem eval_byte0 (σ : State) :
    evalExpr (BV.cast 8 (V "v")) σ = .ok (byteOf (σ.loc "v") 0) := by
  hoare_simp [byteOf]

theorem eval_byte (σ : State) (s : Nat) (hs : s < 32) (h0 : 0 ≤ σ.loc "v")
    (h1 : σ.loc "v" < 2 ^ 32) :
    evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ =
      .ok ((σ.loc "v" / 2 ^ s) % 256) := by
  hoare_simp_omega [Int.emod_eq_of_lt]

/-- The loop invariant of `arrayMax`: globals unchanged, `1 ≤ i ≤ n`,
    `m` bounds `a[0..i)` and is one of its elements. -/
def MaxInv (γ₀ : GlobalState) (a : List Int) (n : Int) (σ : State) : Prop :=
  σ.glob = γ₀ ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  (∀ k (hk : k < a.length), (k : Int) < σ.loc "i" → a[k] ≤ σ.loc "m") ∧
  ∃ k, ∃ hk : k < a.length, a[k] = σ.loc "m"

/-- The four cells `write32` sets read back as its bytes. -/
theorem write32Mem_get (mem : List Int) (p v : Int) (hp : 0 ≤ p)
    (hlen : p + 4 ≤ mem.length) (k : Nat) (hk : k < 4) :
    (write32Mem mem p v)[(p + k).toNat]? = some (byteOf v k) := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by omega
  have h2 : (p + 2).toNat = p.toNat + 2 := by omega
  have h3 : (p + 3).toNat = p.toNat + 3 := by omega
  have hk' : (p + k).toNat = p.toNat + k := by omega
  have hl : p.toNat + 3 < mem.length := by omega
  rw [hk']
  simp only [write32Mem, h1, h2, h3]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.getElem?_set, hl] <;> omega


/-! ## Recursion: `fact` -/

theorem factorial_pos (n : Int) (hn : 0 < n) :
    factorial n.toNat = n * factorial (n - 1).toNat := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, n.toNat = k + 1 := ⟨(n - 1).toNat, by omega⟩
  have hk' : (n - 1).toNat = k := by omega
  rw [hk, hk', factorial]
  congr 1
  omega

def factSpecs : List (PName × Contract) := [("fact", factSpec)]

theorem fact_body : ∀ p s, specOf factSpecs p = some s → ∃ proc, factProg.table p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
      HoareP factProg.table (specContracts factProg.table factSpecs)
        (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (s.post i) := by
  intro p s hs
  simp only [factSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨factProc, rfl, ?_⟩
    rintro ⟨γ, vs⟩ - ⟨n, rfl, hn⟩
    refine .ite (fun σ hσ => ⟨decide (n ≤ 0), by subst σ; hoare_simp [factProc]⟩) ?_ ?_
    · refine .retv fun σ ⟨hσ, hb⟩ => ⟨1, rfl, ?_⟩
      subst σ
      have : n = 0 := by revert hb; hoare_simp [factProc]; omega
      subst this
      exact ⟨0, rfl, rfl, rfl⟩
    · refine .seq (R := fun σ => σ.glob = γ ∧ σ.loc "n" = n ∧
        σ.loc "r" = factorial (n - 1).toNat ∧ 0 < n) ?_ ?_
      · refine lcall_returning (hs := rfl) fun σ ⟨hσ, hb⟩ => ?_
        subst σ
        have hpos : 0 < n := by revert hb; hoare_simp [factProc]
        refine ⟨[n - 1], factProc, by hoare_simp [factProc], rfl, rfl, ⟨n - 1, rfl, by omega⟩, ?_⟩
        rintro v γ' ⟨n', hargs, hv, hγ⟩
        simp only [List.cons.injEq, and_true] at hargs
        subst hargs hv hγ
        exact ⟨rfl, by hoare_simp [factProc], by hoare_simp [factProc], hpos⟩
      · refine .retv fun σ ⟨hg, hn', hr, hpos⟩ => ⟨n * factorial (n - 1).toNat, ?_, ?_⟩
        · hoare_simp [hn', hr]
        · exact ⟨n, rfl, factorial_pos n hpos ▸ rfl, hg⟩
  · cases hs

/-- The contract table of `fact` is valid: its body is derivable under
    its own contract (recursion). -/
theorem fact_valid : Valid factProg.table (specContracts factProg.table factSpecs) :=
  specContracts_valid fact_body

theorem factMain_provable : ProgramProvable factMainSpec factProg := by
  refine programProvable_of_specs fact_body ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  refine .seq (R := fun σ => σ.loc "t" = factorial (σ₀.gv "k").toNat) ?_ ?_
  · refine lcall_returning (hs := rfl) fun σ hσ => ?_
    subst σ
    refine ⟨[σ₀.gv "k"], factProc, rfl, rfl, rfl, ⟨_, rfl, hpre⟩, ?_⟩
    rintro v γ' ⟨n', hargs, hv, -⟩
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs hv
    simp [SeqPost, upd]
  · refine .gassign fun σ hσ => ⟨_, rfl, ?_⟩
    simp [factMainSpec, Exit.state, State.updGVar, State.gv, upd, hσ]

/-! ## A loop over an array: `arrayMax` -/

/-- The assertion in the middle of the loop body, after the conditional
    update of `m`: `m` bounds `a[0..i]`, `i` included. -/
def MaxMid (γ₀ : GlobalState) (a : List Int) (n : Int) (σ : State) : Prop :=
  σ.glob = γ₀ ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" < n ∧
  (∀ k (hk : k < a.length), (k : Int) ≤ σ.loc "i" → a[k] ≤ σ.loc "m") ∧
  ∃ k, ∃ hk : k < a.length, a[k] = σ.loc "m"

theorem arrayMax_provable : ProgramProvable arrayMaxSpec arrayMax := by
  refine programProvable_of_main ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hla : (contents "a").length = (gv "n").toNat := by
    simpa [arrayMax, findSize, evalExpr] using hlen "a"
  simp only [arrayMaxSpec, State.gv] at hpre
  generalize ha : contents "a" = a at hla
  generalize hn : gv "n" = n at hla hpre
  have ha0 : 0 < a.length := by omega
  -- evaluation facts, for any state with the entry globals
  have hguard : ∀ σ : State, σ.glob = ⟨gv, contents⟩ →
      evalBExpr (V "i" <? G "n") σ = .ok (decide (σ.loc "i" < n)) := by
    intro σ hg; hoare_simp [hg, hn]
  have hread : ∀ σ : State, σ.glob = ⟨gv, contents⟩ → ∀ (hi : (σ.loc "i").toNat < a.length),
      0 ≤ σ.loc "i" → evalExpr (A "a" (V "i")) σ = .ok a[(σ.loc "i").toNat] := by
    intro σ hg hi h0; simp [evalExpr, hg, ha, hi, h0]
  -- `m := a[0]`
  refine seq_ok (R := fun σ => σ.glob = ⟨gv, contents⟩ ∧ σ.loc "m" = a[0]) ?_ ?_
  · refine .lassign fun σ hσ => ⟨a[0], ?_, ?_⟩
    · subst σ; simp [evalExpr, ha, ha0]
    · subst σ; simp [OkPost, State.updLocal, upd]
  -- `i := 1`
  refine seq_ok (R := MaxInv ⟨gv, contents⟩ a n) ?_ ?_
  · refine .lassign fun σ ⟨hg, hm⟩ => ⟨1, rfl, ?_⟩
    refine ⟨hg, by hoare_simp, by hoare_simp; omega, fun k hk hki => ?_, ⟨0, ha0, by hoare_simp [hm]⟩⟩
    have : k = 0 := by simp [State.updLocal, upd] at hki; omega
    subst this
    simp [State.updLocal, upd, hm]
  -- the loop
  refine while_inv (MaxInv ⟨gv, contents⟩ a n) (fun _ h => h) ?_ ?_
  · -- guard and exit: `i = n`, so `m` is the maximum
    intro σ ⟨hg, hi1, hin, hle, k₀, hk₀, hk₀m⟩
    refine ⟨_, hguard σ hg, fun hge => ?_⟩
    simp only [decide_eq_false_iff_not, Int.not_lt] at hge
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (by simpa [State.arr, hg, ha] using hv)
      exact hle k hk (by omega)
    · simp only [Exit.state, State.lv, State.arr, ha]
      rw [← hk₀m]; exact List.getElem_mem hk₀
    · simp [Exit.state, State.arr, hg]
  -- the body
  refine seq_ok (R := MaxMid ⟨gv, contents⟩ a n) ?_ ?_
  · refine .ite (fun σ ⟨⟨hg, hi1, hin, _⟩, hb⟩ => ?_) ?_ ?_
    · have hlt : σ.loc "i" < n := by rw [hguard σ hg] at hb; simpa using hb
      exact ⟨_, by simp only [evalBExpr, hread σ hg (by omega) (by omega)]; rfl⟩
    · -- `a[i] > m`: `m := a[i]`
      refine .lassign fun σ ⟨⟨⟨hg, hi1, hin, hle, _⟩, hb⟩, hc⟩ => ?_
      have hlt : σ.loc "i" < n := by rw [hguard σ hg] at hb; simpa using hb
      have hiN : (σ.loc "i").toNat < a.length := by omega
      have hgt : a[(σ.loc "i").toNat] > σ.loc "m" := by
        simp only [evalBExpr, hread σ hg hiN (by omega)] at hc
        simpa [evalExpr, IntCmpOp.apply] using hc
      refine ⟨_, hread σ hg hiN (by omega), hg, by hoare_simp; omega, by hoare_simp; omega, ?_,
        ⟨_, hiN, by hoare_simp⟩⟩
      intro k hk hki
      simp [State.updLocal, upd] at hki ⊢
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact Int.le_of_lt (Int.lt_of_le_of_lt (hle k hk hki') hgt)
      · have : k = (σ.loc "i").toNat := by omega
        subst this; exact Int.le_refl _
    · -- `a[i] ≤ m`: skip
      refine .skip fun σ ⟨⟨⟨hg, hi1, hin, hle, hex⟩, hb⟩, hc⟩ => ?_
      have hlt : σ.loc "i" < n := by rw [hguard σ hg] at hb; simpa using hb
      have hiN : (σ.loc "i").toNat < a.length := by omega
      have hngt : ¬ a[(σ.loc "i").toNat] > σ.loc "m" := by
        simp only [evalBExpr, hread σ hg hiN (by omega)] at hc
        simpa [evalExpr, IntCmpOp.apply] using hc
      refine ⟨hg, hi1, hlt, fun k hk hki => ?_, hex⟩
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact hle k hk hki'
      · have : k = (σ.loc "i").toNat := by omega
        subst this; omega
  · -- `i := i + 1` restores the invariant
    refine .lassign fun σ ⟨hg, hi1, hin, hle, k₀, hk₀, hk₀m⟩ =>
      ⟨σ.loc "i" + 1, by hoare_simp, ?_⟩
    refine ⟨hg, by hoare_simp; omega, by hoare_simp; omega, fun k hk hki => ?_,
      ⟨k₀, hk₀, by simp [State.updLocal, upd, hk₀m]⟩⟩
    simp [State.updLocal, upd] at hki ⊢
    exact hle k hk (by omega)

/-! ## Bit-vector code over a byte array: `write32` -/

/-- `mem[q] := b`. -/
def setMem (σ : State) (q b : Int) : State :=
  σ.updArr "mem" ((σ.glob.arrs "mem").set q.toNat b)

/-- The body of `write32` meets its contract, under any contract table
    (it calls nothing). -/
theorem write32_derivable (Γ : Contracts) (γ : GlobalState) (vs : List Int)
    (hpre : write32Spec.pre (γ, vs)) :
    HoareP bytesProg.table Γ (fun σ => σ = calleeEntry γ write32 vs) write32.body
      (write32Spec.post (γ, vs)) := by
  obtain ⟨p, v, rfl, hp0, hplen, hv0, hv1⟩ := hpre
  simp only [GlobalState.arr] at hplen
  have hb : ∀ s : Nat, s < 32 → ∀ σ : State, σ.loc "v" = v →
      evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ = .ok ((v / 2 ^ s) % 256) := by
    intro s hs σ hσ
    rw [eval_byte σ s hs (by omega) (by omega), hσ]
  have hlen : ∀ σ : State, (σ.glob.arrs "mem").length = (γ.arrs "mem").length →
      ∀ q b, ((setMem σ q b).glob.arrs "mem").length = (γ.arrs "mem").length := by
    intro σ h q b; simp [setMem, State.updArr, upd, h]
  let σ₀ := calleeEntry γ write32 [p, v]
  let σ₁ := setMem σ₀ p (byteOf v 0)
  let σ₂ := setMem σ₁ (p + 1) ((v / 2 ^ 8) % 256)
  let σ₃ := setMem σ₂ (p + 2) ((v / 2 ^ 16) % 256)
  have h₀ : (σ₀.glob.arrs "mem").length = (γ.arrs "mem").length := rfl
  have h₁ := hlen σ₀ h₀ p (byteOf v 0)
  have h₂ := hlen σ₁ h₁ (p + 1) ((v / 2 ^ 8) % 256)
  have h₃ := hlen σ₂ h₂ (p + 2) ((v / 2 ^ 16) % 256)
  refine seq_ok (R := fun σ => σ = σ₁) ?_ ?_
  · refine .store fun σ hσ => ?_
    subst σ
    exact ⟨p, _, rfl, eval_byte0 _, hp0, by rw [h₀]; omega, rfl⟩
  refine seq_ok (R := fun σ => σ = σ₂) ?_ ?_
  · refine .store fun σ hσ => ⟨p + 1, _, ?_, hb 8 (by omega) _ ?_, by omega, ?_, ?_⟩
    · subst σ; rfl
    · subst σ; rfl
    · subst σ; rw [h₁]; omega
    · subst σ; rfl
  refine seq_ok (R := fun σ => σ = σ₃) ?_ ?_
  · refine .store fun σ hσ => ⟨p + 2, _, ?_, hb 16 (by omega) _ ?_, by omega, ?_, ?_⟩
    · subst σ; rfl
    · subst σ; rfl
    · subst σ; rw [h₂]; omega
    · subst σ; rfl
  refine .store fun σ hσ => ⟨p + 3, _, ?_, hb 24 (by omega) _ ?_, by omega, ?_, ?_⟩
  · subst σ; rfl
  · subst σ; rfl
  · subst σ; rw [h₃]; omega
  · subst σ
    refine ⟨p, v, rfl, ?_⟩
    simp only [σ₁, σ₂, σ₃, σ₀, setMem, State.updArr, calleeEntry, write32Mem, byteOf,
      GlobalState.arr]
    congr 1
    funext a
    by_cases ha : a = "mem" <;> simp [upd, ha]

def write32Specs : List (PName × Contract) := [("write32", write32Spec)]

theorem write32_valid :
    Valid bytesProg.table (specContracts bytesProg.table write32Specs) := by
  refine specContracts_valid fun q s hs => ?_
  simp only [write32Specs, specOf] at hs
  split at hs
  · next hq =>
    cases hs; subst hq
    exact ⟨write32, rfl, fun i _ hpre => write32_derivable _ i.1 i.2 hpre⟩
  · cases hs

/-! ## `bytesProg`: `main` through the contracts of `write32` and `read32` -/

/-- Byte `k` of `mem` after position `p` (`0` out of bounds). -/
def byteAt (mem : List Int) (p : Int) (k : Nat) : Int := (mem[(p + k).toNat]?).getD 0

/-- 32-bit `|` and `<<` on values, as `BvBinOp.apply` computes them. -/
def bor32 (a b : Int) : Int := BV.val (BV.ofVal 32 a ||| BV.ofVal 32 b)
def shl32 (a s : Int) : Int := BV.val (BV.ofVal 32 a <<< (BV.ofVal 32 s).toNat)

/-- The value `read32` computes: the little-endian combination of four
    cells. -/
def read32Val (mem : List Int) (p : Int) : Int :=
  bor32 (bor32 (byteAt mem p 0) (shl32 (byteAt mem p 1) 8))
    (bor32 (shl32 (byteAt mem p 2) 16) (shl32 (byteAt mem p 3) 24))

/-- The contract of `read32`: four cells in bounds; it returns
    `read32Val` of them and changes no global. -/
def read32Spec : Contract :=
  .returning (fun (γ, args) => ∃ p, args = [p] ∧ 0 ≤ p ∧ p + 4 ≤ (γ.arr "mem").length)
    (fun (γ, args) v γ' => ∃ p, args = [p] ∧ v = read32Val (γ.arr "mem") p ∧ γ' = γ)

theorem read32_derivable (Γ : Contracts) (γ : GlobalState) (vs : List Int)
    (hpre : read32Spec.pre (γ, vs)) :
    HoareP bytesProg.table Γ (fun σ => σ = calleeEntry γ read32 vs) read32.body
      (read32Spec.post (γ, vs)) := by
  obtain ⟨p, rfl, hp0, hplen⟩ := hpre
  simp only [GlobalState.arr] at hplen
  refine .retv fun σ hσ => ⟨read32Val (γ.arrs "mem") p, ?_, p, rfl, rfl, by subst σ; rfl⟩
  subst σ
  have h0 : p.toNat < (γ.arrs "mem").length := by omega
  have h1 : (p + 1).toNat < (γ.arrs "mem").length := by omega
  have h2 : (p + 2).toNat < (γ.arrs "mem").length := by omega
  have h3 : (p + 3).toNat < (γ.arrs "mem").length := by omega
  have h1' : 0 ≤ p + 1 := by omega
  have h2' : 0 ≤ p + 2 := by omega
  have h3' : 0 ≤ p + 3 := by omega
  simp [evalExpr, BvBinOp.apply, IntBinOp.apply, calleeEntry, assignParams, upd, read32Val,
    byteAt, bor32, shl32, hp0, h0, h1, h2, h3, h1', h2', h3']

def bytesSpecs : List (PName × Contract) := [("write32", write32Spec), ("read32", read32Spec)]

theorem bytes_bodies : ∀ q s, specOf bytesSpecs q = some s → ∃ proc, bytesProg.table q = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
      HoareP bytesProg.table (specContracts bytesProg.table bytesSpecs)
        (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (s.post i) := by
  intro q s hs
  simp only [bytesSpecs, specOf] at hs
  split at hs
  · next hq =>
    cases hs; subst hq
    exact ⟨write32, rfl, fun i _ hpre => write32_derivable _ i.1 i.2 hpre⟩
  · split at hs
    · next hq =>
      cases hs; subst hq
      exact ⟨read32, rfl, fun i _ hpre => read32_derivable _ i.1 i.2 hpre⟩
    · cases hs

theorem read32Val_write32 (mem : List Int) (p : Int) (hp : 0 ≤ p) (hlen : p + 4 ≤ mem.length) :
    read32Val (write32Mem mem p 0x12345678) p = 0x12345678 := by
  simp only [read32Val, byteAt, write32Mem_get mem p _ hp hlen _ (by decide : 0 < 4),
    write32Mem_get mem p _ hp hlen _ (by decide : 1 < 4),
    write32Mem_get mem p _ hp hlen _ (by decide : 2 < 4),
    write32Mem_get mem p _ hp hlen _ (by decide : 3 < 4)]
  decide

theorem bytesProg_provable : ProgramProvable bytesSpec bytesProg := by
  refine programProvable_of_specs bytes_bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hml : (contents "mem").length = (gv "size").toNat := by
    simpa [bytesProg, findSize, evalExpr] using hlen "mem"
  simp only [bytesSpec, State.gv] at hpre
  obtain ⟨hp0, hps⟩ := hpre
  generalize hb : gv "buf" = p at hp0 hps
  have hmem : p + 4 ≤ (contents "mem").length := by omega
  let mem' := write32Mem (contents "mem") p 0x12345678
  -- `write32(buf, 0x12345678)`
  refine .seq (R := fun σ => σ.glob = { vars := gv, arrs := upd contents "mem" mem' }) ?_ ?_
  · refine call_void (hs := rfl) fun σ hσ => ?_
    subst σ
    refine ⟨[p, 0x12345678], write32, by hoare_simp [hb], rfl, rfl,
      ⟨_, _, rfl, hp0, by simp [GlobalState.arr]; omega, by decide, by decide⟩, ?_⟩
    rintro γ' ⟨p', v', hargs, rfl⟩
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    rfl
  -- `r := read32(buf)`
  refine .seq (R := fun σ => σ.loc "r" = 0x12345678) ?_ ?_
  · refine lcall_returning (hs := rfl) fun σ hσ => ?_
    have hmem' : p + 4 ≤ (mem').length := by simp [mem', write32Mem]; omega
    refine ⟨[p], read32, by hoare_simp [hσ, hb], rfl, rfl,
      ⟨p, rfl, hp0, by simpa [GlobalState.arr, hσ, upd] using hmem'⟩, ?_⟩
    rintro v γ' ⟨p', hargs, rfl, -⟩
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
    simp only [SeqPost, GlobalState.arr, hσ, upd]
    simpa using read32Val_write32 (contents "mem") p hp0 hmem
  -- `assert(r == 0x12345678)`
  · exact .assert fun σ hσ => ⟨by simp [evalBExpr, evalExpr, hσ]; rfl, trivial⟩

/-! ## A library function: `clamp`, by Hoare and from a semantic proof -/

theorem clamp_derivable (Γ : Contracts) (γ : GlobalState) (vs : List Int)
    (hpre : clampSpec.pre (γ, vs)) :
    HoareP clampProg.table Γ (fun σ => σ = calleeEntry γ clampProc vs) clampProc.body
      (clampSpec.post (γ, vs)) := by
  obtain ⟨x, lo, hi, rfl, hle⟩ := hpre
  have post : ∀ v σ, σ.glob = γ → lo ≤ v → v ≤ hi → (lo ≤ x → x ≤ hi → v = x) →
      clampSpec.post (γ, [x, lo, hi]) (.ret (some v) σ) :=
    fun v σ hg h1 h2 h3 => ⟨x, lo, hi, rfl, h1, h2, h3, hg⟩
  refine .ite (fun σ hσ => ⟨decide (x < lo), by subst σ; hoare_simp [clampProc]⟩) ?_ ?_
  · refine .retv fun σ ⟨hσ, hb⟩ => ⟨lo, by subst σ; hoare_simp [clampProc], ?_⟩
    subst σ
    have : x < lo := by revert hb; hoare_simp [clampProc]
    exact post _ _ rfl (by omega) hle (fun h _ => by omega)
  · refine .ite (fun σ hσ => ⟨decide (x > hi), by obtain ⟨rfl, -⟩ := hσ; hoare_simp [clampProc]⟩) ?_ ?_
    · refine .retv fun σ ⟨⟨hσ, hb⟩, hb'⟩ => ⟨hi, by subst σ; hoare_simp [clampProc], ?_⟩
      subst σ
      have : x > hi := by revert hb'; hoare_simp [clampProc]
      exact post _ _ rfl hle (by omega) (fun _ h => by omega)
    · refine .retv fun σ ⟨⟨hσ, hb⟩, hb'⟩ => ⟨x, by subst σ; hoare_simp [clampProc], ?_⟩
      subst σ
      have : ¬ x < lo := by revert hb; hoare_simp [clampProc]
      have : ¬ x > hi := by revert hb'; hoare_simp [clampProc]
      exact post _ _ rfl (by omega) (by omega) (fun _ _ => rfl)

def clampSpecs : List (PName × Contract) := [("clamp", clampSpec)]

/-- `main` of `clampProg`, under the contract of `clamp` taken from a
    table `lib ++ specs` (here either way: proved by Hoare, or given). -/
theorem clampMain_derivable (specs : List (PName × Contract))
    (hs : specOf specs "clamp" = some clampSpec) (σ₀ : State) :
    HoareP clampProg.table (specContracts clampProg.table specs) (fun σ => σ = σ₀)
      (proc [] ["t"] ("t" ::= CALL "clamp" [G "g", 0, 255] ;; G "out" ::= V "t")).body
      (clampMainSpec.post σ₀) := by
  refine .seq (R := fun σ => 0 ≤ σ.loc "t" ∧ σ.loc "t" ≤ 255) ?_ ?_
  · refine lcall_returning (hs := hs) fun σ _ => ?_
    refine ⟨[σ.glob.vars "g", 0, 255], clampProc, by hoare_simp [clampProc], rfl, rfl,
      ⟨_, _, _, rfl, by omega⟩, ?_⟩
    rintro v γ' ⟨x, lo, hi, hargs, hlo, hhi, -, -⟩
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨-, rfl, rfl⟩ := hargs
    simp only [SeqPost, upd]
    exact ⟨hlo, hhi⟩
  · exact .gassign fun σ hσ => ⟨_, rfl, by simpa [clampMainSpec, Exit.state, State.updGVar, upd]⟩

/-- Everything by Hoare: `clamp`'s body and `main`. -/
theorem clampProg_provable : ProgramProvable clampMainSpec clampProg := by
  refine programProvable_of_specs (specs := clampSpecs) (fun q s hs => ?_)
    ⟨_, rfl, fun σ₀ _ _ => clampMain_derivable _ rfl σ₀⟩
  simp only [clampSpecs, specOf] at hs
  split at hs
  · next hq =>
    cases hs; subst hq
    exact ⟨clampProc, rfl, fun i _ hpre => clamp_derivable _ i.1 i.2 hpre⟩
  · cases hs

/-! ## Short-circuit guards, by `hoare_vcg`

Loop-free, call-free code: `hoare_vcg` derives the whole body backward
and leaves one verification condition, which `hoare_simp` evaluates;
the compound guard becomes a proposition on its operands. -/

/-- `r := 1` when `lo ≤ x ≤ hi`, else `r := 0` (globals). -/
def rangeProg : Program where
  ints := ["x", "lo", "hi", "r"]
  arrays := []
  procs := [("main", proc [] []
    (IF (G "lo" <=? G "x" &&? !?(G "x" >? G "hi")) (G "r" ::= 1) (G "r" ::= 0)))]
  main := "main"

def rangeSpec : Spec where
  pre := fun _ => True
  post := fun σ₀ e => (e.state.gv "r" = 1 ↔ σ₀.gv "lo" ≤ σ₀.gv "x" ∧ σ₀.gv "x" ≤ σ₀.gv "hi")

theorem rangeProg_provable : ProgramProvable rangeSpec rangeProg := by
  refine programProvable_of_main ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  hoare_vcg
  rintro σ rfl
  hoare_simp [rangeSpec]
  omega

/-! ## A loop over an array, with its entry state and frame: `while_framed`

The invariant `AddInv σe σ` speaks of the state `σe` the loop starts in;
it says nothing of `s`, `n` or `b`, which the loop does not write:
`while_framed` hands them over as `Agree` (`Agree.loc`, `Agree.gvar`,
`Agree.arr`).  Reads are in the normal form `l[k]?.getD 0`, and
`hoare_simp_omega` discharges their bounds. -/

/-- `main` adds `s = 7` to every cell of `a`; `b` is left alone. -/
def addAllBody : Cmd :=
  "s" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n")
    (A "a" (V "i") ::= A "a" (V "i") + V "s" ;;
     "i" ::= V "i" + 1)

def addAllProg : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("b", G "n")]
  procs := [("main", proc [] ["s", "i"] addAllBody)]
  main := "main"

def addAllSpec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ₀ e =>
    (e.state.arr "a").length = (σ₀.arr "a").length ∧
    (∀ k : Nat, k < (σ₀.arr "a").length →
      (e.state.arr "a").getD k 0 = (σ₀.arr "a").getD k 0 + 7) ∧
    e.state.arr "b" = σ₀.arr "b"

/-- The loop invariant, relative to the loop-entry state `σe`: the cells
    below `i` are increased, the others are as at loop entry. -/
def AddInv (σe σ : State) : Prop :=
  0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σe.glob.vars "n" ∧
  (σ.glob.arrs "a").length = (σe.glob.arrs "a").length ∧
  ∀ k : Nat, k < (σe.glob.arrs "a").length →
    (σ.glob.arrs "a")[k]?.getD 0 =
      (σe.glob.arrs "a")[k]?.getD 0 + if (k : Int) < σ.loc "i" then 7 else 0

theorem addAll_provable : ProgramProvable addAllSpec addAllProg := by
  refine programProvable_of_main ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hla : (contents "a").length = (gv "n").toNat := by
    simpa [addAllProg, findSize, evalExpr] using hlen "a"
  simp only [addAllSpec, State.gv] at hpre
  -- the two assignments before the loop (regrouped with `seq_assoc'`)
  refine seq_assoc' (.seq (R := fun σ => σ.glob = ⟨gv, contents⟩ ∧ σ.loc "s" = 7 ∧
    σ.loc "i" = 0) ?_ ?_)
  · hoare_vcg
    rintro σ rfl
    hoare_simp
  refine while_framed AddInv ?_ ?_ ?_
  · -- the invariant at loop entry
    rintro σ ⟨hg, -, hi⟩
    refine ⟨by omega, by simp only [hg]; omega, rfl, fun k hk => ?_⟩
    hoare_simp_omega [hi]
  · -- the guard, and the exit
    rintro σe σ ⟨hge, -, -⟩ ⟨hi0, hin, hlen', hcells⟩ hag
    have hn : σ.glob.vars "n" = gv "n" := by rw [hag.gvar rfl, hge]
    have hb : σ.glob.arrs "b" = contents "b" := by rw [hag.arr rfl, hge]
    simp only [hge] at hin hlen' hcells
    hoare_simp [hn, hb, addAllSpec]
    refine fun hni => ⟨hlen', fun k hk => ?_⟩
    rw [hcells k hk]
    hoare_simp_omega
  · -- the body
    rintro σe ⟨hge, hs, -⟩
    hoare_vcg
    rintro σ ⟨⟨⟨hi0, hin, hlen', hcells⟩, hag⟩, hguard⟩
    have hn : σ.glob.vars "n" = gv "n" := by rw [hag.gvar rfl, hge]
    have hs' : σ.loc "s" = 7 := by rw [hag.loc (by decide), hs]
    simp only [hge] at hin hlen' hcells
    hoare_simp [hn] at hguard
    hoare_simp_omega [hn, hs', AddInv, hge]
    refine ⟨hi0, by omega, by omega, by omega, hlen', fun k hk => ?_⟩
    rw [hcells k hk]
    by_cases hki : (σ.loc "i").toNat = k
    · subst hki
      hoare_simp_omega [hcells _ hk]
    · hoare_simp [hki]
      split <;> split <;> omega

/-! ## Calls in straight-line code, by `hoare_vcg`

`hoare_vcg` goes through `x := p(…)` and `p(…)` with the contract of
`p` (`lcall_returning_bw`, `call_returning_bw`, `call_void_bw`), so a
caller's body leaves one verification condition. -/

/-- `max2(a, b)`: the larger argument. -/
def max2Proc : Proc :=
  proc ["a", "b"] [] (IF (V "a" <? V "b") (RETURN (V "b")) (RETURN (V "a")))

/-- `out := max(x, y, z)`, through two calls of `max2`. -/
def max3Prog : Program where
  ints := ["x", "y", "z", "out"]
  arrays := []
  procs := [("max2", max2Proc),
            ("main", proc [] ["t"]
              ("t" ::= CALL "max2" [G "x", G "y"] ;;
               "t" ::= CALL "max2" [V "t", G "z"] ;;
               G "out" ::= V "t"))]
  main := "main"

def max3Spec : Spec where
  pre := fun _ => True
  post := fun σ₀ e => e.state.gv "out" = max (max (σ₀.gv "x") (σ₀.gv "y")) (σ₀.gv "z")

/-- The contract of `max2`: two arguments; it returns their maximum and
    changes no global. -/
def max2Spec : Contract :=
  .returning (fun (_, args) => args.length = 2)
    (fun (γ, args) v γ' => v = max (args[0]?.getD 0) (args[1]?.getD 0) ∧ γ' = γ)

def max3Specs : List (PName × Contract) := [("max2", max2Spec)]

theorem max3_provable : ProgramProvable max3Spec max3Prog := by
  refine programProvable_of_specs (specs := max3Specs) (fun q s hs => ?_)
    ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  · -- the body of `max2`
    simp only [max3Specs, specOf] at hs
    split at hs
    · next hq =>
      cases hs; subst hq
      refine ⟨max2Proc, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, vs = [a, b] := by
        match vs, hlen with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      hoare_vcg
      rintro σ rfl
      hoare_simp [max2Proc, max2Spec]
      omega
    · cases hs
  · -- `main`, through the contract of `max2`
    hoare_vcg
    rintro σ rfl
    hoare_simp [max3Spec, max2Spec, max3Prog, max2Proc, Program.table, tableOf, findProc]

/-! ## A bit-vector guard

The bit-vector operators evaluate to `Int` formulas on residues
(`LHL.Lib.Data`): the guard `x <u 256` at width 32 is `x % 2^32 < 256`,
which `hoare_simp_omega` reduces to `x < 256` from the precondition. -/

/-- `r := (x + 1) mod 2^8` when `x < 256` as a 32-bit word, else `r := 0`. -/
def bvProg : Program where
  ints := ["x", "r"]
  arrays := []
  procs := [("main", proc [] []
    (IF (BV.ult 32 (G "x") (BV.lit 32 256))
      (G "r" ::= BV.add 8 (G "x") (BV.lit 8 1))
      (G "r" ::= 0)))]
  main := "main"

def bvSpec : Spec where
  pre := fun σ => 0 ≤ σ.gv "x" ∧ σ.gv "x" < 2 ^ 32
  post := fun σ₀ e => e.state.gv "r" = if σ₀.gv "x" < 256 then (σ₀.gv "x" + 1) % 256 else 0

theorem bvProg_provable : ProgramProvable bvSpec bvProg := by
  refine programProvable_of_main ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  simp only [bvSpec, State.gv] at hpre
  hoare_vcg
  rintro σ rfl
  hoare_simp_omega [bvSpec, Int.emod_eq_of_lt]
  split <;> omega

/-! ## Framed contracts: what a callee leaves alone

`incr`'s contract is `Contract.framed ["c"] [] c`: besides `c`'s
postcondition, every other global and every array is unchanged.
`hoare_vcg` calls it through `call_void_framed_bw`, so `main` keeps `k`
and `a` across both calls without a word about them in the contract. -/

/-- `incr()`: `c := c + 1`. -/
def incrProc : Proc := proc [] [] (G "c" ::= G "c" + 1)

/-- `main` calls `incr` twice. -/
def twiceProg : Program where
  ints := ["c", "k"]
  arrays := [("a", 4)]
  procs := [("incr", incrProc), ("main", proc [] [] (CALL "incr" [] ;; CALL "incr" []))]
  main := "main"

def twiceSpec : Spec where
  pre := fun _ => True
  post := fun σ₀ e => e.state.gv "c" = σ₀.gv "c" + 2 ∧ e.state.gv "k" = σ₀.gv "k" ∧
    e.state.arr "a" = σ₀.arr "a"

/-- `incr` adds one to `c` and writes no other global. -/
def incrSpec : Contract :=
  (Contract.void (fun _ => True) (fun (γ, _) γ' => γ'.vars "c" = γ.vars "c" + 1)).framed ["c"] []

def twiceSpecs : List (PName × Contract) := [("incr", incrSpec)]

theorem twice_provable : ProgramProvable twiceSpec twiceProg := by
  refine programProvable_of_specs (specs := twiceSpecs) (fun q s hs => ?_)
    ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  · simp only [twiceSpecs, specOf] at hs
    split at hs
    · next hq =>
      cases hs; subst hq
      refine ⟨incrProc, rfl, fun ⟨γ, vs⟩ _ _ => ?_⟩
      hoare_vcg
      rintro σ rfl
      hoare_simp [incrSpec]
      intro g hg
      hoare_simp [hg]
    · cases hs
  · hoare_vcg
    rintro σ rfl
    hoare_simp [twiceSpec, incrSpec, twiceProg, incrProc, Program.table, tableOf, findProc]
    intro γ₁ hc₁ hv₁ ha₁ γ₂ hc₂ hv₂ ha₂
    exact ⟨by omega, by rw [hv₂ _ (by decide), hv₁ _ (by decide)], by rw [ha₂, ha₁]⟩

/-! ## Small derivations: `hoare_bw` with `while_bw`, `while_unfold` -/

/-- A countdown, by its invariant: `while_bw I`, then `hoare_bw` for the
    body (its precondition is computed backward). -/
theorem countdown_derivable (F : ProcTable) (Γ : Contracts) :
    HoareP F Γ (fun σ => 0 ≤ σ.loc "i") (WHILE (V "i" >? 0) ("i" ::= V "i" - 1))
      (OkPost fun σ => σ.loc "i" = 0) := by
  apply while_bw (fun σ => 0 ≤ σ.loc "i")
  · hoare_bw
  · intro σ h
    hoare_simp
    omega

/-- A loop that runs exactly once, by unrolling it: `while_unfold`
    twice, the guard settled each time (`ite_of_true`, `ite_of_false`). -/
theorem once_derivable (F : ProcTable) (Γ : Contracts) :
    HoareP F Γ (fun σ => σ.loc "i" = 0) (WHILE (V "i" <? 1) ("i" ::= V "i" + 1))
      (OkPost fun σ => σ.loc "i" = 1) := by
  apply while_unfold
  refine ite_of_true (fun σ h => by hoare_simp [h]) (seq_ok (R := fun σ => σ.loc "i" = 1) ?_ ?_)
  · hoare_vcg
    intro σ h
    hoare_simp [h]
  · apply while_unfold
    refine ite_of_false (fun σ h => by hoare_simp [h]) ?_
    hoare_vcg
    intro σ h
    hoare_simp [h]

/-! ## Refutations, through the interpreter (as in every arm)

A refutation is an execution: `not_holds_of_runRefutes` turns a run of
the reference interpreter, checked by `decide` in the kernel, into
`¬ Holds`.  Building the faulting `BigStep` derivation by hand is the
opsem arm's way and is not available here (`arms/*.json`). -/

/-- The all-zero entry state with no arrays. -/
def zeroEntry : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩

/-- `x = 50` (the havoc oracle) gives `y = 100`: the assertion fails. -/
theorem svBug_not_holds : ¬ Holds safetySpec svBug :=
  Interp.not_holds_of_runRefutes (n := 10) (hs := [50]) (σ₀ := zeroEntry)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h)
    (by decide)

/-- `n = 1`, `a = [-1]`: the buggy twin answers `0`, not an element of `a`. -/
def maxBadEntry : State :=
  ⟨⟨fun _ => 1, upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩

theorem arrayMaxBuggy_not_holds : ¬ Holds arrayMaxSpec arrayMaxBuggy := by
  have hentry : IsEntryState arrayMaxBuggy maxBadEntry := by
    refine ⟨_, _, rfl, fun ga => ?_⟩
    by_cases h : ga = "a"
    · subst h; rfl
    · simp [arrayMaxBuggy, arrayMax, findSize, upd, h, Ne.symm h]
  refine Interp.not_holds_of_runRefutes (n := 10) (hs := [])
    (bad := fun e => decide (e.state.loc "m" ≠ -1))
    rfl hentry (by simp [arrayMaxSpec, maxBadEntry]) (fun e hb hpost => ?_) (by decide)
  obtain ⟨-, hmem, -⟩ := hpost
  simp [maxBadEntry, upd, State.arr, State.lv] at hmem hb
  exact hb hmem

/-- `d = 0`: the division faults. -/
theorem divProg_not_holds : ¬ Holds safetySpec divProg :=
  Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := zeroEntry)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h)
    (by decide)

/-- `f` returns no value to `x := f()`: the call faults. -/
theorem noValProg_not_holds : ¬ Holds safetySpec noValProg :=
  Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := zeroEntry)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h)
    (by decide)

end LHL.Hoare.Examples
