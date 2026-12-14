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
  From a wp derivation under the fixed contract table to `ProcHolds`
  (untrusted; outside every arm scope: no task template imports it).

  The per-procedure tasks fix the table `specContracts F T`.  A wp
  derivation of one body only calls the procedures that body names, so
  only their contracts are used: we restrict the table to the direct
  callees of the body (`calleeTable`; every other entry becomes
  `Contract.unusable`, precondition `False`), and a derivation survives
  the restriction (`WpD.restrict`).  The restricted table is discharged
  (`LHL.WP.Discharged`) once each direct callee with a contract in `T`
  meets it (`ProcHolds`); a direct callee without a contract has
  `Contract.unusable` already, so no derivation calls it.  Soundness under
  a discharged table (`LHL.WP.sound_discharged`) then gives `Safe`.

  * `callees c`: the procedures `c` calls directly, in order (with
    repetitions).
  * `WpD.restrict`: a derivation only depends on the contracts of the
    procedures its command calls.
  * `procHolds_of_procWp_callees`: the per-procedure statement,
    `ProcWp (specContracts F T) s F p` and `ProcHolds` of the direct
    callees with a contract give `ProcHolds s F p`.
  * `holds_of_programWp_callees`: the same for a driver's `main`,
    giving `Holds s P`.

  The callee hypothesis is
  `∀ proc, F p = some proc → ∀ q ∈ callees proc.body, ∀ cq, specOf T q = some cq → ProcHolds cq F q`:
  the opsem template's hypotheses (one `ProcHolds c_q F "q"` per direct
  callee with a contract) instantiate it by computing `F p` and
  `callees proc.body` and, for each callee `q`, `specOf T q`
  (`LHL/Tests/Relative.lean` does it for lwip `ip4addr_aton`).
-/

import LHL.WP.WPSoundAndComplete

namespace LHL.Relative

open LHL LHL.WP

/-- The procedures a command calls directly, in order. -/
def callees : Cmd → List PName
  | .call p _ => [p]
  | .lcall _ p _ => [p]
  | .seq c₁ c₂ => callees c₁ ++ callees c₂
  | .ite _ c₁ c₂ => callees c₁ ++ callees c₂
  | .whileDo _ c => callees c
  | _ => []

variable {F : ProcTable}

/-- A derivation uses only the contracts of the procedures its command
    calls: any table that agrees on them derives it too. -/
theorem WpD.restrict {Γ Γ' : Contracts} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ c Q σ) : (∀ q ∈ callees c, Γ' q = Γ q) → WpD F Γ' c Q σ := by
  induction h with
  | skip h => exact fun _ => .skip h
  | lassign he h => exact fun _ => .lassign he h
  | gassign he h => exact fun _ => .gassign he h
  | store hi hv h0 hlt h => exact fun _ => .store hi hv h0 hlt h
  | havocL h => exact fun _ => .havocL h
  | havocG h => exact fun _ => .havocG h
  | assert hb h => exact fun _ => .assert hb h
  | assume_true hb h => exact fun _ => .assume_true hb h
  | assume_false hb => exact fun _ => .assume_false hb
  | ret h => exact fun _ => .ret h
  | retv he h => exact fun _ => .retv he h
  | seq M _ _ ih₁ ih₂ =>
      intro hΓ
      exact .seq M (ih₁ fun q hq => hΓ q (List.mem_append_left _ hq))
        fun τ hτ => ih₂ τ hτ fun q hq => hΓ q (List.mem_append_right _ hq)
  | ite_true hb _ ih =>
      intro hΓ
      exact .ite_true hb (ih fun q hq => hΓ q (List.mem_append_left _ hq))
  | ite_false hb _ ih =>
      intro hΓ
      exact .ite_false hb (ih fun q hq => hΓ q (List.mem_append_right _ hq))
  | whileDo I hI hg _ hexit ih =>
      intro hΓ
      exact .whileDo I hI hg (fun τ hτ hb => ih τ hτ hb hΓ) hexit
  | @call Q σ p args vs proc ha hp hpre hpost =>
      intro hΓ
      have he : Γ' p = Γ p := hΓ p (by simp [callees])
      exact .call ha hp (he ▸ hpre) (he ▸ hpost)
  | @lcall Q σ x p args vs proc ha hp hpre hpost =>
      intro hΓ
      have he : Γ' p = Γ p := hΓ p (by simp [callees])
      exact .lcall ha hp (he ▸ hpre) (he ▸ hpost)

/-- `specContracts F T` restricted to the direct callees of `c`; every
    other procedure gets `Contract.unusable`. -/
def calleeTable (F : ProcTable) (T : List (PName × Contract)) (c : Cmd) : Contracts :=
  fun q => if q ∈ callees c then specContracts F T q else Contract.unusable

theorem calleeTable_agrees (F : ProcTable) (T : List (PName × Contract)) (c : Cmd) :
    ∀ q ∈ callees c, calleeTable F T c q = specContracts F T q :=
  fun q hq => by simp [calleeTable, hq]

/-- The restricted table is discharged once every direct callee of `c`
    with a contract in `T` meets it. -/
theorem calleeTable_discharged {T : List (PName × Contract)} {c : Cmd}
    (hcallees : ∀ q ∈ callees c, ∀ cq, specOf T q = some cq → ProcHolds cq F q) :
    Discharged F (calleeTable F T c) := by
  intro q proc i hq hpre
  by_cases hm : q ∈ callees c
  · simp only [calleeTable, hm, ite_true] at hpre ⊢
    exact .inr (specContracts_holds hq hpre fun s hs => hcallees q hm s hs)
  · simp only [calleeTable, hm, ite_false, Contract.unusable] at hpre

/-- A body derived under `specContracts F T` is safe once its direct
    callees with a contract meet them. -/
theorem safe_of_wpD_callees {T : List (PName × Contract)} {c : Cmd} {Q : Exit → Prop}
    {σ : State} (h : WpD F (specContracts F T) c Q σ)
    (hcallees : ∀ q ∈ callees c, ∀ cq, specOf T q = some cq → ProcHolds cq F q) :
    Safe F c σ Q :=
  sound_discharged (calleeTable_discharged hcallees)
    (WpD.restrict h (calleeTable_agrees F T c))

/-- **wp → opsem, per procedure.**  The wp statement of `p` under the
    fixed table `specContracts F T`, and `ProcHolds` of every direct
    callee of `p`'s body that has a contract in `T` (the opsem template's
    hypotheses), give the opsem statement `ProcHolds s F p`. -/
theorem procHolds_of_procWp_callees {T : List (PName × Contract)} {s : Contract} {p : PName}
    (h : ProcWp (specContracts F T) s F p)
    (hcallees : ∀ proc, F p = some proc →
      ∀ q ∈ callees proc.body, ∀ cq, specOf T q = some cq → ProcHolds cq F q) :
    ProcHolds s F p := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun i hlen hpre =>
    safe_of_wpD_callees (hd i hlen hpre) (hcallees proc hp)⟩

/-- **wp → opsem, for `main`.**  The wp statement of a driver under the
    fixed table `specContracts P.table T`, and `ProcHolds` of every direct
    callee of `main` with a contract in `T`, give `Holds s P`. -/
theorem holds_of_programWp_callees {T : List (PName × Contract)} {s : Spec} {P : Program}
    (h : ProgramWp (specContracts P.table T) s P)
    (hcallees : ∀ proc, P.table P.main = some proc →
      ∀ q ∈ callees proc.body, ∀ cq, specOf T q = some cq → ProcHolds cq P.table q) :
    Holds s P := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun σ₀ hentry hpre =>
    safe_of_wpD_callees (hd σ₀ hentry hpre) (hcallees proc hp)⟩

end LHL.Relative
