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
  VC size on a chain of `n` conditionals (`LHL.Vcgen.Examples.chain`), a
  measurement, not part of the library.  `#vc_size` runs a tactic on a
  goal that is never closed nor added to the environment, and logs the
  number of goals left, their tree size (sharing expanded) and their DAG
  size (distinct subterms).
  Run with `lake env lean LHL/Tests/VcSize.lean`.

  * reference `vc`, unfolded: exponential (it copies the continuation
    into both branches);
  * `vcj`, unfolded, and after `vc_gen`: linear;
  * `vc_intros` without cuts takes every join apart: `2^n` goals;
  * `vc_intros` with a cut at each conditional: linear (`4n - 4` goals).
-/
import Lean
import LHL.Examples.Vcgen
import LHL.Vcgen.VcgenSoundAndComplete

open Lean Meta Elab Tactic LHL LHL.Vcgen LHL.Vcgen.Examples LHL.Examples

/-- Tree size, sharing expanded, memoised on pointers. -/
partial def treeSize (e : Lean.Expr) : StateM (Std.HashMap UInt64 Nat) Nat := do
  let key := e.hash
  if let some n := (← get).get? key then return n
  let n ← match e with
    | .app f a => return 1 + (← treeSize f) + (← treeSize a)
    | .lam _ t b _ | .forallE _ t b _ => return 1 + (← treeSize t) + (← treeSize b)
    | .letE _ t v b _ => return 1 + (← treeSize t) + (← treeSize v) + (← treeSize b)
    | .mdata _ b => treeSize b
    | .proj _ _ b => return 1 + (← treeSize b)
    | _ => return 1
  modify (·.insert key n)
  return n

/-- Distinct subterms. -/
partial def dagSize (e : Lean.Expr) : StateM (Std.HashSet UInt64) Unit := do
  if (← get).contains e.hash then return
  modify (·.insert e.hash)
  match e with
  | .app f a => dagSize f; dagSize a
  | .lam _ t b _ | .forallE _ t b _ => dagSize t; dagSize b
  | .letE _ t v b _ => dagSize t; dagSize v; dagSize b
  | .mdata _ b | .proj _ _ b => dagSize b
  | _ => pure ()

/-- `#vc_size "label" P by tac`: run `tac` on a goal `P` (left open,
    never added to the environment) and log the size of what remains. -/
elab "#vc_size " s:str t:term " by " tac:tacticSeq : command =>
  Lean.Elab.Command.liftTermElabM do
    let ty ← Lean.Elab.Term.elabTerm t (some (mkSort .zero))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let g ← mkFreshExprMVar ty
    let gs ← Lean.Elab.Tactic.run g.mvarId! (Lean.Elab.Tactic.evalTactic tac)
    let mut tree := 0
    let mut dag : Std.HashSet UInt64 := {}
    for g' in gs do
      let t ← instantiateMVars (← g'.getType)
      tree := tree + ((treeSize t).run {}).1
      dag := ((dagSize t).run dag).2
    logInfo m!"{s.getString}: {gs.length} goal(s), tree {tree}, dag {dag.size}"

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

#vc_size "n = 2, reference vc, unfolded"
    ∀ σ₀ : LHL.State, vc (chain 2).table (ExactContracts (chain 2).table) [] [] σ₀
      (annot (chainBody 2) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vc, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 2, vcj, unfolded"
    ∀ σ₀ : LHL.State, vcj (chain 2).table (ExactContracts (chain 2).table) [] [] σ₀ (fun _ => True)
      Ix.zero (annot (chainBody 2) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vcj, rel, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 2, vc_gen" MainVC (chain 2) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]

#vc_size "n = 2, vc_gen; vc_intros" MainVC (chain 2) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]
  vc_intros

#vc_size "n = 2, cuts, vc_gen; vc_intros" MainVC (chain 2) [] safetySpec [] (chainCuts 0 2) by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros

#vc_size "n = 4, reference vc, unfolded"
    ∀ σ₀ : LHL.State, vc (chain 4).table (ExactContracts (chain 4).table) [] [] σ₀
      (annot (chainBody 4) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vc, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 4, vcj, unfolded"
    ∀ σ₀ : LHL.State, vcj (chain 4).table (ExactContracts (chain 4).table) [] [] σ₀ (fun _ => True)
      Ix.zero (annot (chainBody 4) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vcj, rel, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 4, vc_gen" MainVC (chain 4) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]

#vc_size "n = 4, vc_gen; vc_intros" MainVC (chain 4) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]
  vc_intros

#vc_size "n = 4, cuts, vc_gen; vc_intros" MainVC (chain 4) [] safetySpec [] (chainCuts 0 4) by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros

#vc_size "n = 6, reference vc, unfolded"
    ∀ σ₀ : LHL.State, vc (chain 6).table (ExactContracts (chain 6).table) [] [] σ₀
      (annot (chainBody 6) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vc, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 6, vcj, unfolded"
    ∀ σ₀ : LHL.State, vcj (chain 6).table (ExactContracts (chain 6).table) [] [] σ₀ (fun _ => True)
      Ix.zero (annot (chainBody 6) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vcj, rel, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 6, vc_gen" MainVC (chain 6) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]

#vc_size "n = 6, vc_gen; vc_intros" MainVC (chain 6) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]
  vc_intros

#vc_size "n = 6, cuts, vc_gen; vc_intros" MainVC (chain 6) [] safetySpec [] (chainCuts 0 6) by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros

#vc_size "n = 8, vcj, unfolded"
    ∀ σ₀ : LHL.State, vcj (chain 8).table (ExactContracts (chain 8).table) [] [] σ₀ (fun _ => True)
      Ix.zero (annot (chainBody 8) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vcj, rel, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 8, vc_gen" MainVC (chain 8) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]

-- Without cuts `vc_intros` splits every join: 4^(n/2) goals (64 at n = 6,
-- 256 at n = 8, beyond the default heartbeat limit), hence the cuts below.

#vc_size "n = 8, cuts, vc_gen; vc_intros" MainVC (chain 8) [] safetySpec [] (chainCuts 0 8) by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros

#vc_size "n = 10, vcj, unfolded"
    ∀ σ₀ : LHL.State, vcj (chain 10).table (ExactContracts (chain 10).table) [] [] σ₀ (fun _ => True)
      Ix.zero (annot (chainBody 10) []) (fun _ => True) σ₀ by
  simp (config := { maxSteps := 50000000 }) only [chainBody, block, chainIfs,
    List.cons_append, List.nil_append, annot, annotAux, List.headD, List.tail,
    vcj, rel, okThen_ok, okThen_error, okThen_lit, okThen_lvar, okThen_gvar,
    okThen_intBinop, okThen_add, okThen_intCmp, Expr.ofNat_def, Expr.add_def]

#vc_size "n = 10, vc_gen" MainVC (chain 10) [] safetySpec [] by
  vc_gen [chain, chainBody, chainIfs, block, safetySpec]

#vc_size "n = 10, cuts, vc_gen; vc_intros" MainVC (chain 10) [] safetySpec [] (chainCuts 0 10) by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros

