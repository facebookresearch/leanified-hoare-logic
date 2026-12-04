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
  Reference proofs of the wp arm: example programs of
  `LHL/Examples/Programs.lean`, proved through `WpD` (untrusted; nothing
  is trusted beyond `LHL.Core`).  The file imports only the arm's scope
  (`LHL.WP.WPHelpers`) and the programs; its proofs end in the arm's
  task statement `ProgramProvable` (or a `ProcWp` derivation), and no
  proof term of its own mentions `BigStep`, `Safe` or `ExactContracts`
  (`arms/wp.json`, checked by `LHL/Tests/WPScope.lean`).

  * `fact_procWp`, `factMain_provable`: recursion, through a contract
    table (no induction on `n`: the recursive call uses the contract);
  * `arrayMax_provable`: a loop over an input array, by invariant;
  * `write32_procWp`: stores into a byte array with bit-vector
    arithmetic, by a `void` contract;
  * `counter_provable`: void calls through a contract;
  * `bytesMain_provable`: a caller using only the contracts of `write32`
    and `read32`, both derived;
  * `svBug_not_holds`, `arrayMaxBuggy_not_holds`, `divProg_not_holds`,
    `noValProg_not_holds`: refutations through the interpreter;
  * the helpers on small commands: `wp_if`, `wp_steps`,
    `wp_steps [h, …]`, `wp_step [h, …]`, `wp_value`, `wp_guard`,
    `wp_eval_omega`, `wp_vc` (and inversion through the `WpD.*_iff`
    lemmas), `wp_while`, `wp_while_framed`, `WpD.while_unfold`,
    `wp_call` (also on `Contract.framed` contracts), short-circuit
    guards over arrays, updates on distinct
    names.

  The `Holds` corollaries, and a table mixing in a contract proved
  semantically, are in `LHL/Examples/WPMixed.lean`, outside the arm.
-/

import LHL.WP.WPHelpers
import LHL.Examples.Programs

namespace LHL.WP.Examples

open LHL.Examples

attribute [local simp] factProc write32 read32

/-! ## Evaluation helpers (local to the references: the arm has no
    lemma library about the example programs) -/

/-- The values `write32` stores: byte `0` of `v`, and the bytes it
    shifts down (the bit-vector values are the shared `LHL.Lib` ones, in
    the method's simp set). -/
theorem eval_byte0 (σ : State) :
    evalExpr (BV.cast 8 (V "v")) σ = .ok (byteOf (σ.loc "v") 0) := by
  wp_eval [byteOf, Int.ediv_one]

theorem eval_byte (σ : State) (s : Nat) (hs : s < 32) (h0 : 0 ≤ σ.loc "v")
    (h1 : σ.loc "v" < 2 ^ 32) :
    evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ =
      .ok ((σ.loc "v" / 2 ^ s) % 256) := by
  have e1 : σ.loc "v" % 4294967296 = σ.loc "v" := Int.emod_eq_of_lt h0 (by omega)
  have e2 : ((s : Int) % 4294967296).toNat = s := by omega
  wp_eval [e1, e2]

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

def factSpecs : List (PName × Contract) := [("fact", factSpec)]

/-- `fact`'s body derives its contract under the table; the recursive
    call uses the contract itself. -/
theorem fact_procWp : ∀ p s, specOf factSpecs p = some s →
    ProcWp (specContracts factProg.table factSpecs) s factProg.table p := by
  intro p s hs
  simp only [factSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨factProc, rfl, ?_⟩
    rintro ⟨γ, vs⟩ - ⟨n, rfl, hn⟩
    by_cases h0 : n ≤ 0
    · refine .ite_true (by wp_eval [factProc]; omega) (.retv rfl ?_)
      have : n = 0 := by omega
      subst this
      simp [factSpec, factorial, calleeEntry, returning_post_ret_some]
    · refine .ite_false (by wp_eval [factProc]; omega) (.seq_wp ?_)
      refine .lcall_returning (vs := [n - 1]) rfl (by wp_eval [factProc]) rfl rfl ⟨n - 1, rfl, by omega⟩ ?_
      rintro v γ' ⟨m, hm, rfl, rfl⟩
      simp only [List.cons.injEq, and_true] at hm
      subst hm
      refine .retv rfl ?_
      refine ⟨n, rfl, ?_, rfl⟩
      simp [calleeEntry, assignParams, upd]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
      simp [factorial]
  · cases hs

theorem factMain_provable : ProgramProvable factMainSpec factProg := by
  refine programProvable_of_specs fact_procWp ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  refine .seq_wp (.lcall_returning (vs := [σ₀.gv "k"]) rfl rfl rfl rfl ⟨_, rfl, hpre⟩ ?_)
  rintro v γ' ⟨n, hn, rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at hn
  subst hn
  refine .gassign rfl ?_
  wp_eval [factMainSpec, State.gv]

/-! ## A loop over an array: `arrayMax` -/

/-- The loop invariant of `arrayMax`: globals unchanged, `1 ≤ i ≤ n`,
    `m` bounds `a[0..i)` and is one of its elements. -/
def maxInv (γ₀ : GlobalState) (a : List Int) (n : Int) (σ : State) : Prop :=
  σ.glob = γ₀ ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  (∀ k (hk : k < a.length), (k : Int) < σ.loc "i" → a[k] ≤ σ.loc "m") ∧
  ∃ k, ∃ hk : k < a.length, a[k] = σ.loc "m"

/-- A call-free program: the empty table. -/
theorem arrayMax_provable : ProgramProvable arrayMaxSpec arrayMax := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  have hla : (σ₀.glob.arrs "a").length = (σ₀.glob.vars "n").toNat :=
    Lib.entry_length hentry rfl rfl
  simp only [arrayMaxSpec, State.gv] at hpre
  generalize ha : σ₀.glob.arrs "a" = a at hla
  generalize hn : σ₀.glob.vars "n" = n at hla hpre
  have ha0 : 0 < a.length := by omega
  refine .lassign_seq (v := a[0]) (by simp [evalExpr, ha, ha0]) ?_
  refine .lassign_seq rfl ?_
  refine .whileInv (maxInv σ₀.glob a n) ?_ ?_
  · refine ⟨rfl, by wp_eval, by wp_eval; omega, ?_, ⟨0, ha0, by wp_eval⟩⟩
    intro k hk hki
    have : k = 0 := by simp [State.updLocal, upd] at hki; omega
    subst this
    simp [State.updLocal, upd]
  intro σ ⟨hg, hi1, hin, hle, hex⟩
  have hgn : σ.glob.vars "n" = n := by rw [hg]; exact hn
  have hga : σ.glob.arrs "a" = a := by rw [hg]; exact ha
  refine ⟨decide (σ.loc "i" < n), by simp [evalBExpr, evalExpr, IntCmpOp.apply, hgn],
    fun hlt => ?_, fun hge => ?_⟩
  · -- one iteration
    simp only [decide_eq_true_eq] at hlt
    have hiN : (σ.loc "i").toNat < a.length := by omega
    have hread : evalExpr (A "a" (V "i")) σ = .ok a[(σ.loc "i").toNat] := by
      simp [evalExpr, hga, hiN]; omega
    refine .ite_seq (bv := decide (a[(σ.loc "i").toNat] > σ.loc "m"))
      (by simp only [evalBExpr, hread]; simp [evalExpr, IntCmpOp.apply]) ?_
    by_cases hgt : a[(σ.loc "i").toNat] > σ.loc "m"
    · simp only [hgt, decide_true, ite_true]
      refine .lassign_seq hread (.lassign rfl ?_)
      simp only [onOk_ok]
      refine ⟨hg, by wp_eval; omega, by wp_eval; omega, ?_, ⟨_, hiN, by wp_eval⟩⟩
      intro k hk hki
      simp [State.updLocal, upd] at hki ⊢
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact Int.le_of_lt (Int.lt_of_le_of_lt (hle k hk hki') hgt)
      · have : k = (σ.loc "i").toNat := by omega
        subst this; exact Int.le_refl _
    · simp only [hgt, decide_false, Bool.false_eq_true, ite_false]
      refine .skip_seq (.lassign rfl ?_)
      simp only [onOk_ok]
      obtain ⟨k₀, hk₀, hk₀m⟩ := hex
      refine ⟨hg, by wp_eval; omega, by wp_eval; omega, ?_,
        ⟨k₀, hk₀, by simp [State.updLocal, upd, hk₀m]⟩⟩
      intro k hk hki
      simp [State.updLocal, upd] at hki ⊢
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact hle k hk hki'
      · have : k = (σ.loc "i").toNat := by omega
        subst this; omega
  · -- the loop exits: `i = n`
    simp only [decide_eq_false_iff_not, Int.not_lt] at hge
    obtain ⟨k₀, hk₀, hk₀m⟩ := hex
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (by simpa [State.arr, ha] using hv)
      exact hle k hk (by omega)
    · simp only [Exit.state, State.lv, State.arr, ha]
      rw [← hk₀m]; exact List.getElem_mem hk₀
    · simp [Exit.state, State.arr, hg]

/-! ## Stores into a byte array: `write32` -/

/-- `write32`'s body derives its contract (under any table: it makes no
    call). -/
theorem write32_procWp (specs : List (PName × Contract)) :
    ProcWp (specContracts bytesProg.table specs) write32Spec bytesProg.table "write32" := by
  refine ⟨write32, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨p, v, rfl, hp0, hplen, hv0, hv1⟩
  simp only [GlobalState.arr] at hplen
  have hb : ∀ s : Nat, s < 32 → ∀ σ : State, σ.loc "v" = v →
      evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ = .ok ((v / 2 ^ s) % 256) := by
    intro s hs σ hσ
    rw [eval_byte σ s hs (by omega) (by omega), hσ]
  have hb0 : ∀ σ : State, σ.loc "v" = v →
      evalExpr (BV.cast 8 (V "v")) σ = .ok (byteOf v 0) := by
    intro σ hσ; rw [eval_byte0, hσ]
  simp only [write32]
  refine .store_seq (i := p) rfl (hb0 _ rfl) hp0
    (by simpa [calleeEntry] using (by omega : p.toNat < (γ.arrs "mem").length)) ?_
  refine .store_seq (i := p + 1) rfl (hb 8 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_
  refine .store_seq (i := p + 2) rfl (hb 16 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_
  refine .store (i := p + 3) rfl (hb 24 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_
  simp only [write32Spec, void_post_ok]
  refine ⟨p, v, rfl, ?_⟩
  simp only [State.updArr, calleeEntry, write32Mem, byteOf, GlobalState.arr]
  congr 1
  funext a
  by_cases ha : a = "mem" <;> simp [upd, ha]

/-! ## Void calls through a contract: `counterProg` -/

/-- `incr` adds one to `g` and changes nothing else. -/
def incrSpec : Contract :=
  .void (fun _ => True)
    (fun (γ, _) γ' => γ' = { γ with vars := upd γ.vars "g" (γ.vars "g" + 1) })

def counterSpecs : List (PName × Contract) := [("incr", incrSpec)]

theorem counter_procWp : ∀ p s, specOf counterSpecs p = some s →
    ProcWp (specContracts counterProg.table counterSpecs) s counterProg.table p := by
  intro p s hs
  simp only [counterSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨incr, rfl, fun _ _ _ => .gassign rfl ?_⟩
    simp only [incrSpec, void_post_ok]
    wp_eval
  · cases hs

theorem counter_provable : ProgramProvable counterSpec counterProg := by
  refine programProvable_of_specs counter_procWp ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  wp_steps
  refine .seq_wp (.call_void rfl rfl rfl rfl trivial fun γ₁ h₁ => ?_)
  refine .seq_wp (.call_void rfl rfl rfl rfl trivial fun γ₂ h₂ => ?_)
  subst h₁ h₂
  wp_steps
  wp_eval [counterSpec, State.gv]

/-! ## A caller over a mixed table: `bytesProg` -/

/-- The value `read32` composes from four cells, little-endian. -/
def read32Val (b0 b1 b2 b3 : Int) : Int :=
  BV.val ((BV.ofVal 32 b0 ||| BV.ofVal 32 b1 <<< 8) |||
    (BV.ofVal 32 b2 <<< 16 ||| BV.ofVal 32 b3 <<< 24))

/-- Cell `p + k` of `mem` (`0` out of bounds). -/
def memCell (γ : GlobalState) (p : Int) (k : Nat) : Int :=
  ((γ.arrs "mem")[(p + k).toNat]?).getD 0

/-- The contract of `read32`: with four cells in bounds, it returns the
    value they compose and changes no global. -/
def read32Spec : Contract :=
  .returning (fun (γ, args) => ∃ p, args = [p] ∧ 0 ≤ p ∧ p + 4 ≤ (γ.arr "mem").length)
    (fun (γ, args) v γ' => ∃ p, args = [p] ∧ γ' = γ ∧
      v = read32Val (memCell γ p 0) (memCell γ p 1) (memCell γ p 2) (memCell γ p 3))

def bytesSpecs : List (PName × Contract) :=
  [("write32", write32Spec), ("read32", read32Spec)]

/-- `read32`'s body derives its contract (under any table: it makes no
    call). -/
theorem read32_procWp (specs : List (PName × Contract)) :
    ProcWp (specContracts bytesProg.table specs) read32Spec bytesProg.table "read32" := by
  refine ⟨read32, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨p, rfl, hp, hl⟩
  simp only [GlobalState.arr] at hl
  have hc : ∀ k : Nat, k < 4 → ∃ c, (γ.arrs "mem")[(p + k).toNat]? = some c :=
    fun k hk => ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c0, e0⟩ := hc 0 (by omega)
  obtain ⟨c1, e1⟩ := hc 1 (by omega)
  obtain ⟨c2, e2⟩ := hc 2 (by omega)
  obtain ⟨c3, e3⟩ := hc 3 (by omega)
  simp at e0 e1 e2 e3
  have h1 : 0 ≤ p + 1 := by omega
  have h2 : 0 ≤ p + 2 := by omega
  have h3 : 0 ≤ p + 3 := by omega
  refine .retv (v := read32Val c0 c1 c2 c3) ?_ ⟨p, rfl, rfl, ?_⟩
  · simp [evalExpr, calleeEntry, assignParams, upd, IntBinOp.apply, e0, e1, e2, e3, hp,
      h1, h2, h3, BvBinOp.apply, Lib.ofVal_val, read32Val]
    rfl
  · simp [memCell, e0, e1, e2, e3]

/-- Both contracts of `bytesProg` are derived. -/
theorem bytes_procWp : ∀ p s, specOf bytesSpecs p = some s →
    ProcWp (specContracts bytesProg.table bytesSpecs) s bytesProg.table p := by
  intro p s hs
  simp only [bytesSpecs, specOf] at hs
  split at hs
  · next hp => cases hs; subst hp; exact write32_procWp _
  split at hs
  · next hp => cases hs; subst hp; exact read32_procWp _
  · cases hs

/-- `main` of `bytesProg` derives its specification from the two
    contracts only. -/
theorem bytesMain_programWp :
    ProgramWp (specContracts bytesProg.table bytesSpecs) bytesSpec bytesProg := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hml : (contents "mem").length = (gv "size").toNat := by
    simpa [bytesProg, findSize, evalExpr] using hlen "mem"
  simp only [bytesSpec, State.gv] at hpre
  obtain ⟨hp0, hps⟩ := hpre
  refine .seq_wp (.call_void (vs := [gv "buf", 0x12345678]) rfl rfl rfl rfl
    ⟨_, _, rfl, hp0, by simp [GlobalState.arr]; omega, by decide, by decide⟩ ?_)
  rintro γ' ⟨p', v, hargs, hγ'⟩
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  have hv : γ'.vars = gv := by rw [hγ']
  have ha : γ'.arrs "mem" = write32Mem (contents "mem") (gv "buf") 0x12345678 := by
    rw [hγ']; simp [upd, GlobalState.arr]
  have hmem : gv "buf" + 4 ≤ (contents "mem").length := by omega
  refine .seq_wp (.lcall_returning (vs := [gv "buf"]) rfl (by simp [evalArgs, evalExpr, hv])
    rfl rfl ⟨gv "buf", rfl, hp0, by simp [GlobalState.arr, ha, write32Mem]; omega⟩ ?_)
  rintro r γ'' ⟨p', hp', hγ'', rfl⟩
  simp only [List.cons.injEq, and_true] at hp'
  subst hp' hγ''
  have hr : ∀ k : Nat, k < 4 → ∀ γ : GlobalState,
      γ.arrs "mem" = write32Mem (contents "mem") (gv "buf") 0x12345678 →
      memCell γ (gv "buf") k = byteOf 0x12345678 k := by
    intro k hk γ hγ
    simp [memCell, hγ, write32Mem_get _ _ _ hp0 hmem k hk]
  rw [hr 0 (by decide) _ ha, hr 1 (by decide) _ ha, hr 2 (by decide) _ ha,
    hr 3 (by decide) _ ha]
  exact .assert (by simp [evalBExpr, evalExpr, upd]; rfl) trivial

theorem bytesMain_provable : ProgramProvable bytesSpec bytesProg :=
  programProvable_of_specs bytes_procWp bytesMain_programWp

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

/-! ## The helpers on small commands

Regression examples for the tactics and the evaluation lemmas. -/

section Tactics

variable {F : ProcTable} {Γ : Contracts}

/-- `wp_step` does not choose a branch whose guard it cannot compute;
    `wp_if` cases on the guard, with the guard as a proposition. -/
example (σ : State) :
    WpD F Γ (WHEN (V "x" <? 5) ("y" ::= 1) ;; "z" ::= 2)
      (fun e => e.state.lv "x" < 5 → e.state.lv "y" = 1) σ := by
  fail_if_success wp_step
  wp_if hx
  · wp_steps
    wp_eval
  · wp_steps
    wp_eval
    omega

/-- A guard that computes: `wp_steps` takes the branch. -/
example (σ : State) :
    WpD F Γ ("x" ::= 3 ;; WHEN (V "x" <? 5) ("y" ::= 1) ;; "z" ::= V "y" + V "x")
      (fun e => e.state.lv "z" = 4) σ := by
  wp_steps
  wp_eval

/-- A short-circuit guard reading an array: the read is constrained only
    where the left operand is true, and its bounds come from the
    precondition; the specification's accessors (`σ.arr`, `σ.gv`,
    `σ.lv`) and the rules' fields end in one form. -/
example (σ : State) (hlen : (σ.arr "a").length = (σ.gv "n").toNat) (h0 : 0 ≤ σ.lv "i") :
    WpD F Γ (IF (V "i" <? G "n" &&? A "a" (V "i") >? 0) ("y" ::= 1) ("y" ::= 2))
      (fun e => e.state.lv "y" = 1 → 0 < (σ.arr "a").getD (σ.lv "i").toNat 0) σ := by
  wp_if h
  · wp_steps
    wp_eval [h.2.2]
  · wp_steps
    wp_eval
  · wp_eval at hlen h0
    omega

/-- Array reads, divisions and guards whose value the hypotheses settle:
    `wp_steps [h, …]` (hypotheses first put in the rules' form, so that
    `omega` sees one atom per variable). -/
example (σ : State) (hlen : (σ.arr "a").length = 4) (hi : σ.lv "i" = 2) (hd : 0 < σ.lv "d") :
    WpD F Γ ("t" ::= A "a" (V "i") / V "d" ;; ASSERT (V "i" <? 3) ;; "a"⟦V "i" + 1⟧ ::= V "t")
      (fun e => (e.state.arr "a").length = 4) σ := by
  wp_eval at hlen hi hd
  wp_steps [hlen, hi]
  wp_eval [hlen]

/-- `wp_vc` (`simp only [wp_calc, wp_simp_set]`): loop-free code becomes
    one verification condition, a branch per guard value. -/
example (σ : State) (h : 0 < σ.lv "x") :
    WpD F Γ ("y" ::= V "x" + 1 ;; IF (V "y" >? 1) ("z" ::= V "y") ("z" ::= 0) ;;
        ASSERT (V "z" >? 1))
      (fun e => e.state.lv "z" = σ.lv "x" + 1) σ := by
  wp_vc
  wp_eval at h
  omega

/-- `wp_vc` on an array read and a division: what is left is their side
    conditions (the bounds, a nonzero divisor). -/
example (σ : State) (hlen : (σ.arr "a").length = 3) (hd : 0 < σ.lv "d") :
    WpD F Γ ("t" ::= A "a" 1 ;; "q" ::= V "t" / V "d")
      (fun e => e.state.lv "q" = (σ.arr "a").getD 1 0 / σ.lv "d") σ := by
  wp_vc
  wp_eval at hlen hd
  omega

/-- The same lemmas invert a derivation (`wp_vc at h`, or `.mp` of one
    `WpD.*_iff`). -/
example (σ : State) (Q : Exit → Prop)
    (h : WpD F Γ ("x" ::= 1 ;; ASSERT (V "x" >? V "y")) Q σ) : σ.loc "y" < 1 := by
  wp_vc at h
  exact h.1

example (σ : State) (Q : Exit → Prop) (h : WpD F Γ (ASSERT (V "y" <? 1)) Q σ) :
    evalBExpr (V "y" <? 1) σ = .ok true :=
  (WpD.assert_iff.1 h).1

/-- `wp_while I` on a loop heading a sequence: goals `init`, `guard`,
    `body`, `exit`. -/
example (σ : State) (hn : 0 ≤ σ.lv "n") :
    WpD F Γ ("i" ::= 0 ;; WHILE (V "i" <? V "n") ("i" ::= V "i" + 1) ;; "r" ::= V "i")
      (fun e => e.state.lv "r" = σ.lv "n") σ := by
  wp_step
  wp_while (fun τ => τ.loc "n" = σ.loc "n" ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ τ.loc "n")
  case init => wp_eval at hn ⊢; omega
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    intro τ hI hb
    wp_vc at hb ⊢
    omega
  case exit =>
    intro τ hI hb
    wp_vc at hb ⊢
    omega

/-- `wp_while_framed I`: the invariant leaves out `n`, which the body
    never writes; `Agree.loc` gives it back from the loop's entry state. -/
example (σ : State) (hn : 0 ≤ σ.lv "n") :
    WpD F Γ ("i" ::= 0 ;; WHILE (V "i" <? V "n") ("i" ::= V "i" + 1) ;; "r" ::= V "i")
      (fun e => e.state.lv "r" = σ.lv "n") σ := by
  wp_step
  wp_while_framed (fun τ => 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ.loc "n")
  case init => wp_eval at hn ⊢; omega
  case guard => intro τ _ _; exact ⟨_, rfl⟩
  case body =>
    intro τ hI hA hb
    have hn' := hA.loc "n" rfl
    wp_vc [hn'] at hb ⊢
    omega
  case exit =>
    intro τ hI hA hb
    have hn' := hA.loc "n" rfl
    wp_vc [hn'] at hb ⊢
    omega

/-- `WpD.while_unfold`: a loop that runs once, by unrolling it twice. -/
example (σ : State) (h : σ.lv "x" = 0) :
    WpD F Γ (WHILE (V "x" <? 1) ("x" ::= 1)) (fun e => e.state.lv "x" = 1) σ := by
  refine WpD.while_unfold ?_
  wp_eval at h
  wp_vc [h]
  refine WpD.while_unfold ?_
  wp_vc

/-- `wp_call` on `x := p(args)` heading a sequence (`returning`
    contract): the precondition and the continuation are left. -/
example : ProgramProvable factMainSpec factProg := by
  refine programProvable_of_specs fact_procWp ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  wp_call
  case pre => exact ⟨_, rfl, hpre⟩
  case post =>
    rintro v γ' ⟨n, hn, rfl, rfl⟩
    simp only [List.cons.injEq, and_true] at hn
    subst hn
    wp_vc [factMainSpec, State.gv]

/-- `wp_call` on void calls (`void` contract); a precondition `True`
    closes by itself. -/
example : ProgramProvable counterSpec counterProg := by
  refine programProvable_of_specs counter_procWp ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  wp_steps
  wp_call
  case post =>
    intro γ₁ h₁
    wp_call
    case post =>
      intro γ₂ h₂
      subst h₁ h₂
      wp_vc [counterSpec, State.gv]

/-- `incr` with a frame: only `g` may change. -/
def incrFramed : Contract :=
  Contract.framed ["g"] []
    ⟨fun _ => True, fun (γ, _) e => e.state.glob.vars "g" = γ.vars "g" + 1⟩

def counterFramedSpecs : List (PName × Contract) := [("incr", incrFramed)]

theorem counterFramed_procWp : ∀ p s, specOf counterFramedSpecs p = some s →
    ProcWp (specContracts counterProg.table counterFramedSpecs) s counterProg.table p := by
  intro p s hs
  simp only [counterFramedSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨incr, rfl, fun _ _ _ => .gassign rfl ?_⟩
    refine Contract.framed_post_of ?_ (fun g hg => ?_) (fun a _ => rfl)
    · wp_eval
    · simp only [List.mem_singleton] at hg
      wp_eval [hg]
  · cases hs

/-- `wp_call` on a framed contract (`WpD.call_framed`): the continuation
    receives the frame, here that `h` keeps its havocked value across both
    calls. -/
example : ProgramProvable counterSpec counterProg := by
  refine programProvable_of_specs counterFramed_procWp ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine WpD.havocG_seq fun h0 => ?_
  wp_steps
  wp_call
  case post =>
    intro e₁ h₁ hv₁ _
    wp_call
    case post =>
      intro e₂ h₂ hv₂ _
      have hh : e₂.state.glob.vars "h" = h0 := by
        rw [hv₂ "h" (by decide), hv₁ "h" (by decide)]; wp_eval
      wp_steps
      wp_eval [counterSpec, State.gv] at h₁ h₂ ⊢
      omega

/-- `incr` as a framed `void` contract. -/
def incrVoidFramed : Contract :=
  Contract.framed ["g"] []
    (.void (fun _ => True) (fun (γ, _) γ' => γ'.vars "g" = γ.vars "g" + 1))

def counterVoidFramedSpecs : List (PName × Contract) := [("incr", incrVoidFramed)]

theorem counterVoidFramed_procWp : ∀ p s, specOf counterVoidFramedSpecs p = some s →
    ProcWp (specContracts counterProg.table counterVoidFramedSpecs) s counterProg.table p := by
  intro p s hs
  simp only [counterVoidFramedSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨incr, rfl, fun _ _ _ => .gassign rfl ?_⟩
    refine Contract.framed_post_of ?_ (fun g hg => ?_) (fun a _ => rfl)
    · simp only [void_post_ok]; wp_eval
    · simp only [List.mem_singleton] at hg
      wp_eval [hg]
  · cases hs

/-- `wp_call` on a framed `void` contract (`WpD.call_void_framed`): the
    continuation is stated over the final globals `γ'`, with the frame. -/
example : ProgramProvable counterSpec counterProg := by
  refine programProvable_of_specs counterVoidFramed_procWp ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine WpD.havocG_seq fun h0 => ?_
  wp_steps
  wp_call
  case post =>
    intro γ₁ h₁ hv₁ _
    wp_call
    case post =>
      intro γ₂ h₂ hv₂ _
      have hh : γ₂.vars "h" = h0 := by
        rw [hv₂ "h" (by decide), hv₁ "h" (by decide)]; wp_eval
      wp_steps
      wp_eval [counterSpec, State.gv] at h₁ h₂ ⊢
      omega

/-- `wp_value [h, …]`: an evaluation premise whose value the hypotheses
    settle (here an array read's bounds). -/
example (σ : State) (hlen : (σ.glob.arrs "a").length = 4) (hi : σ.loc "i" = 2) :
    evalExpr (A "a" (V "i")) σ = .ok ((σ.glob.arrs "a").getD 2 0) := by
  wp_value [hlen, hi]

/-- `wp_guard [h, …]`: a guard, short circuit included. -/
example (σ : State) (hi : σ.loc "i" = 2) (hd : 0 < σ.loc "d") :
    evalBExpr (V "i" <? 3 &&? V "d" >? 0) σ = .ok true := by
  wp_guard [hi]

/-- `wp_eval_omega`: an `if` on a divisor decided by `omega` from the
    context. -/
example (σ : State) (hd : 0 < σ.loc "d") :
    evalExpr (V "x" / V "d") σ = .ok (σ.loc "x" / σ.loc "d") := by
  wp_eval_omega

/-- `wp_step [h, …]` on a store whose index and bounds the hypotheses
    settle. -/
example (σ : State) (hlen : (σ.glob.arrs "a").length = 4) (hi : σ.loc "i" = 2) :
    WpD F Γ ("a"⟦V "i"⟧ ::= 7) (fun e => (e.state.glob.arrs "a").getD 2 0 = 7) σ := by
  wp_step [hlen, hi]
  wp_eval [hlen]

/-- Updates on distinct names resolve (`Var`s are compared by name). -/
example (σ : State) (v : Int) :
    ((σ.updLocal "lo" v).updLocal "t" 3).lv "lo" = v ∧
      ((σ.updGVar "g" v).updArr "a" []).gv "g" = v := by
  wp_simp

end Tactics

end LHL.WP.Examples
