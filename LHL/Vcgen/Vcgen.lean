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
  The vcgen proof method: annotations, the verification-condition
  generator, and the task predicate `ProgramProvable` (untrusted; nothing
  beyond `LHL.Core` is assumed).

  A proof in this method is "annotate, generate, discharge":

  * the prover gives a loop invariant at every loop, optionally a cut at
    a conditional, and a contract (with its own invariants and cuts) for
    each procedure that is called (`ACmd`, `annot`, `ProcAnn`, `Annots`);
  * the generator `vcj` turns the annotated body into one Lean
    proposition, its verification conditions (VCs);
  * the prover proves that proposition, by any Lean means
    (`LHL/Vcgen/VcgenHelpers.lean` gives tactics).

  `ProgramProvable S P` says that annotations exist whose VCs hold: the
  bodies of the annotated procedures meet their contracts (`ProcsVC`) and
  `main`'s body meets `S` from every entry state (`MainVC`).  The
  annotations are overlays (lists by procedure name, invariants and cuts
  in pre-order), so the annotated program erases to `P` by construction
  (`annot_erase`).  That this is the same as `Holds S P` is the
  metatheory (`programProvable_iff_holds`, `VcgenSoundAndComplete.lean`).

  Sections:
  1. Annotations.
  2. Markers: labels the generator puts on obligations and hypotheses so
     that the tactics name goals (`while1.inductive`) and hypotheses
     (`inv1`, `guard1`, `cond2`, `cut2`, `wframe1_x`, `callpost1`) after
     the program position they come from.
  3. Frames: the slots of the state (locals, global scalars, arrays,
     all the globals at once) a loop or a cut does not write, which keep
     their value from the state where it starts; conjoined to every loop
     invariant and every cut.
  4. The generator `vcj` and the relation `rel` its joins use.
  5. Whole programs: `ProcVC`, `ProcsVC`, `MainVC`, `ProgramVC`,
     `AdaptVC`, `ProgramProvable`.
-/

import Lean.Meta.Tactic.Simp.RegisterCommand
import LHL.Logic.Tables

/-- The vcgen method's simp set, used by the `vc_*` tactics through
    `vc_simp` (`LHL/Vcgen/VcgenHelpers.lean` fills it; Lean's default
    simp set is left alone). -/
register_simp_attr vc_simp_set

namespace LHL.Vcgen

open LHL

/-! ## 1. Annotations -/

/-- A loop invariant: `inv σ₀ σ`, with `σ₀` the entry state of the
    enclosing procedure body and `σ` the state at the loop head.
    Mentioning `σ₀` lets an invariant relate the current arrays to the
    initial ones (and is needed for relative completeness: contracts
    relate a call's exit to its entry). -/
abbrev Inv := State → State → Prop

/-- Commands with a loop invariant at every loop and an optional cut at
    every conditional.  The constructors are those of `Cmd`, in the same
    order.  A cut `some φ` at a conditional replaces its join by `φ`
    (checked at the end of each branch, assumed after: the conditional's
    analogue of a loop invariant); `none` joins the two branches exactly. -/
inductive ACmd where
  | skip
  | lassign (x : Var) (e : Expr)
  | gassign (gx : GVar) (e : Expr)
  | store (ga : GAVar) (idx val : Expr)
  | havocL (x : Var)
  | havocG (gx : GVar)
  | assert (b : BExpr)
  | assume (b : BExpr)
  | ret
  | retv (e : Expr)
  | call (p : PName) (args : List Expr)
  | lcall (x : Var) (p : PName) (args : List Expr)
  | seq (c₁ c₂ : ACmd)
  | ite (b : BExpr) (c₁ c₂ : ACmd) (cut : Option Inv)
  | whileDo (inv : Inv) (b : BExpr) (c : ACmd)

/-- Forget the annotations. -/
def ACmd.erase : ACmd → Cmd
  | .skip => .skip
  | .lassign x e => .lassign x e
  | .gassign gx e => .gassign gx e
  | .store ga idx val => .store ga idx val
  | .havocL x => .havocL x
  | .havocG gx => .havocG gx
  | .assert b => .assert b
  | .assume b => .assume b
  | .ret => .ret
  | .retv e => .retv e
  | .call p args => .call p args
  | .lcall x p args => .lcall x p args
  | .seq c₁ c₂ => .seq c₁.erase c₂.erase
  | .ite b c₁ c₂ _ => .ite b c₁.erase c₂.erase
  | .whileDo _ b c => .whileDo b c.erase

/-- The invariants of an annotated command, in pre-order: a loop's own
    invariant, then those of its body. -/
def ACmd.invs : ACmd → List Inv
  | .seq c₁ c₂ => c₁.invs ++ c₂.invs
  | .ite _ c₁ c₂ _ => c₁.invs ++ c₂.invs
  | .whileDo inv _ c => inv :: c.invs
  | _ => []

/-- The cuts of an annotated command, in pre-order: a conditional's own
    cut, then those of its branches. -/
def ACmd.cuts : ACmd → List (Option Inv)
  | .seq c₁ c₂ => c₁.cuts ++ c₂.cuts
  | .ite _ c₁ c₂ j => j :: (c₁.cuts ++ c₂.cuts)
  | .whileDo _ _ c => c.cuts
  | _ => []

/-- No conditional carries a cut. -/
def ACmd.CutFree : ACmd → Prop
  | .seq c₁ c₂ => c₁.CutFree ∧ c₂.CutFree
  | .ite _ c₁ c₂ j => j = none ∧ c₁.CutFree ∧ c₂.CutFree
  | .whileDo _ _ c => c.CutFree
  | _ => True

/-- Attach invariants to the loops and cuts to the conditionals of `c`,
    each list in pre-order; returns the annotated command and the unused
    entries.  A loop left without an invariant gets `True` (its
    conditions can only get harder), a conditional left without a cut
    gets `none`: annotating never changes the program (`annot_erase`). -/
def annotAux : Cmd → List Inv → List (Option Inv) → ACmd × List Inv × List (Option Inv)
  | .skip, is, js => (.skip, is, js)
  | .lassign x e, is, js => (.lassign x e, is, js)
  | .gassign gx e, is, js => (.gassign gx e, is, js)
  | .store ga idx val, is, js => (.store ga idx val, is, js)
  | .havocL x, is, js => (.havocL x, is, js)
  | .havocG gx, is, js => (.havocG gx, is, js)
  | .assert b, is, js => (.assert b, is, js)
  | .assume b, is, js => (.assume b, is, js)
  | .ret, is, js => (.ret, is, js)
  | .retv e, is, js => (.retv e, is, js)
  | .call p args, is, js => (.call p args, is, js)
  | .lcall x p args, is, js => (.lcall x p args, is, js)
  | .seq c₁ c₂, is, js =>
      let r₁ := annotAux c₁ is js
      let r₂ := annotAux c₂ r₁.2.1 r₁.2.2
      (.seq r₁.1 r₂.1, r₂.2)
  | .ite b c₁ c₂, is, js =>
      let r₁ := annotAux c₁ is js.tail
      let r₂ := annotAux c₂ r₁.2.1 r₁.2.2
      (.ite b r₁.1 r₂.1 (js.headD none), r₂.2)
  | .whileDo b c, is, js =>
      let r := annotAux c is.tail js
      (.whileDo (is.headD fun _ _ => True) b r.1, r.2)

/-- `c` with the invariants `invs` at its loops and the cuts `cuts` at
    its conditionals, each in pre-order. -/
def annot (c : Cmd) (invs : List Inv) (cuts : List (Option Inv) := []) : ACmd :=
  (annotAux c invs cuts).1

theorem annotAux_erase : ∀ (c : Cmd) (is : List Inv) (js : List (Option Inv)),
    (annotAux c is js).1.erase = c
  | .skip, _, _ | .lassign .., _, _ | .gassign .., _, _ | .store .., _, _ | .havocL _, _, _
  | .havocG _, _, _ | .assert _, _, _ | .assume _, _, _ | .ret, _, _ | .retv _, _, _
  | .call .., _, _ | .lcall .., _, _ => rfl
  | .seq c₁ c₂, is, js => by
      simp only [annotAux, ACmd.erase, annotAux_erase c₁, annotAux_erase c₂]
  | .ite _ c₁ c₂, is, js => by
      simp only [annotAux, ACmd.erase, annotAux_erase c₁, annotAux_erase c₂]
  | .whileDo _ c, is, js => by
      simp only [annotAux, ACmd.erase, annotAux_erase c]

/-- Annotating never changes the program. -/
theorem annot_erase (c : Cmd) (invs : List Inv) (cuts : List (Option Inv)) :
    (annot c invs cuts).erase = c :=
  annotAux_erase c invs cuts

theorem ACmd.annotAux_invs : ∀ (ac : ACmd) (ri : List Inv) (rj : List (Option Inv)),
    annotAux ac.erase (ac.invs ++ ri) (ac.cuts ++ rj) = (ac, ri, rj)
  | .skip, _, _ | .lassign .., _, _ | .gassign .., _, _ | .store .., _, _ | .havocL _, _, _
  | .havocG _, _, _ | .assert _, _, _ | .assume _, _, _ | .ret, _, _ | .retv _, _, _
  | .call .., _, _ | .lcall .., _, _ => rfl
  | .seq c₁ c₂, ri, rj => by
      simp only [ACmd.erase, ACmd.invs, ACmd.cuts, annotAux, List.append_assoc,
        ACmd.annotAux_invs c₁, ACmd.annotAux_invs c₂]
  | .ite _ c₁ c₂ _, ri, rj => by
      simp only [ACmd.erase, ACmd.invs, ACmd.cuts, annotAux, List.append_assoc,
        List.cons_append, List.tail_cons, List.headD_cons,
        ACmd.annotAux_invs c₁, ACmd.annotAux_invs c₂]
  | .whileDo _ _ c, ri, rj => by
      simp only [ACmd.erase, ACmd.invs, ACmd.cuts, annotAux, List.cons_append, List.tail_cons,
        List.headD_cons, ACmd.annotAux_invs c]

/-- Every annotated command is its erasure annotated with its own
    invariants and cuts: the list form loses nothing. -/
theorem ACmd.annot_invs (ac : ACmd) : annot ac.erase ac.invs ac.cuts = ac := by
  have h := ACmd.annotAux_invs ac [] []
  rw [List.append_nil, List.append_nil] at h
  simp only [annot, h]

/-! ### Procedure annotations -/

/-- What the prover supplies for one procedure: its contract, the
    invariants of its body's loops and the cuts of its conditionals
    (each in pre-order).  With `arity` (the default) the contract comes
    with the arity check, as in the shared tables (`Contract.withArity`,
    `LHL/Logic/Tables.lean`): a call must pass as many arguments as the
    procedure declares parameters, and the body may assume it, so the
    contract need not say it.  `arity := false` drops both: a call with
    another number of arguments is then checked against the contract
    like any other (the semantics binds a missing parameter to 0 and
    ignores an extra argument). -/
structure ProcAnn where
  spec : Contract
  invs : List Inv := []
  cuts : List (Option Inv) := []
  arity : Bool := true

/-- Annotations: procedure names with their annotations (the first entry
    for a name wins).  An unlisted procedure cannot be called. -/
abbrev Annots := List (PName × ProcAnn)

/-- The first annotation given for `p`. -/
def findAnn : Annots → PName → Option ProcAnn
  | [], _ => none
  | (p', a) :: t, p => if p' = p then some a else findAnn t p

/-- The contract calls of `p` are checked against under the annotation
    `a`: `a.spec`, with the arity check when `a.arity`. -/
def ProcAnn.contract (F : ProcTable) (p : PName) (a : ProcAnn) : Contract :=
  if a.arity then a.spec.withArity F p else a.spec

theorem ProcAnn.contract_pre {F : ProcTable} {p : PName} {a : ProcAnn} {i : InitialState} :
    (a.contract F p).pre i ↔
      (a.arity = true → ∀ proc, F p = some proc → i.2.length = proc.params.length) ∧
        a.spec.pre i := by
  unfold ProcAnn.contract
  cases a.arity <;> simp [Contract.withArity]

theorem ProcAnn.contract_post {F : ProcTable} {p : PName} {a : ProcAnn} :
    (a.contract F p).post = a.spec.post := by
  unfold ProcAnn.contract
  cases a.arity <;> rfl

/-- The annotations of a contract table: each listed procedure with its
    contract and no invariant.  The clib per-procedure tasks check calls
    against `annContracts F (tableAnnots T)` and let the proof supply the
    invariants of the one procedure it proves. -/
def tableAnnots (T : List (PName × Contract)) : Annots :=
  T.map fun x => (x.1, { spec := x.2 })

/-- The contract table the generator checks calls against: a listed
    procedure gets the contract of its annotation (`ProcAnn.contract`),
    an unlisted one `Contract.unusable` (precondition `False`), so a body
    calling it has an unprovable condition at the call. -/
def annContracts (F : ProcTable) (A : Annots) : Contracts := fun p =>
  match findAnn A p with
  | some a => a.contract F p
  | none => Contract.unusable

theorem findAnn_mem {A : Annots} {p : PName} {a : ProcAnn} (h : findAnn A p = some a) :
    (p, a) ∈ A := by
  induction A with
  | nil => simp [findAnn] at h
  | cons hd tl ih =>
      obtain ⟨p', a'⟩ := hd
      simp only [findAnn] at h
      split at h
      · rename_i heq
        cases h
        subst heq
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-! ## 2. Markers

Each marker is its argument (`Lbl t P` is `P`, …): they change no
condition, only the names the tactics give.

* `Lbl t P`: the obligation `P` is named `t` (appended to its region).
* `At kind k P`: the conditions `P` of the `k`-th command of its kind
  (`assign`, `store`, `assert`, `assume`, `ret`, `call`, `if`, `while`,
  counted in pre-order from 1 in each body); obligations inside are named
  `kindk.…` (`assign3.in_bounds`, `while1.entry`).
* `Rest P`: the end of the innermost region (the rest of the body).
* `Hyp kind k P`: a hypothesis named `kindk` (`inv1`, `guard1`, `cond2`,
  `cut2`, `wframe1` (loop 1's frame), `frame2` (cut 2's frame),
  `callpost1`, `assume1`).
* `Join k b P`: the test of conditional `k` in a join (`P` is the test
  being true for `b = true`); the hypothesis is named `condk` and the
  goals of that case are qualified `ifk_then` / `ifk_else`.
* `InProc name P`: the conditions of procedure `name`'s body, named
  `name.…`. -/

def Lbl (_tag : String) (P : Prop) : Prop := P
def At (_kind : String) (_k : Nat) (P : Prop) : Prop := P
def Rest (P : Prop) : Prop := P
def Hyp (_kind : String) (_k : Nat) (P : Prop) : Prop := P
def Join (_k : Nat) (_branch : Bool) (P : Prop) : Prop := P
def InProc (_name : String) (P : Prop) : Prop := P

/-- Positions: how many commands of each kind precede, in pre-order. -/
structure Ix where
  asgn : Nat
  store : Nat
  asrt : Nat
  asm : Nat
  ret : Nat
  call : Nat
  cond : Nat
  loop : Nat

def Ix.zero : Ix := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def Ix.add (a b : Ix) : Ix :=
  ⟨a.asgn + b.asgn, a.store + b.store, a.asrt + b.asrt, a.asm + b.asm, a.ret + b.ret,
    a.call + b.call, a.cond + b.cond, a.loop + b.loop⟩

/-- The commands of each kind in an annotated command. -/
def ACmd.ix : ACmd → Ix
  | .lassign .. | .gassign .. => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | .store .. => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | .assert _ => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | .assume _ => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | .ret | .retv _ => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | .call .. | .lcall .. => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | .seq c₁ c₂ => c₁.ix.add c₂.ix
  | .ite _ c₁ c₂ _ => (Ix.add ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ c₁.ix).add c₂.ix
  | .whileDo _ _ c => Ix.add ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ c.ix
  | _ => Ix.zero

/-! ## 3. Frames

A frame is a list of slots known to hold, in the current state, the
value they held in an earlier state.  The generator conjoins one to every
loop invariant and to every cut: the slots of the body (`entryFrame`:
all the globals, the parameters, the locals) that the loop body, or
either branch of the conditional, does not write (`frameAfter`), each
keeping its value from the state where the loop or the conditional
starts.  So a loop havocs only the slots it writes, as in Boogie, Why3
or Dafny: a variable set before the loop and not written in it is known
in the body and after the loop without being restated in the invariant,
and an invariant or a cut states only what changes.

A loop's frame is assumed with its invariant (in the body, after the
loop) and asked after each iteration (it holds on entry by itself); a
cut's frame is asked at the end of each branch and assumed after.  The
tactics close these obligations, which hold because nothing wrote the
slot.  A call keeps the caller's locals only (a contract does not say
which globals the callee writes, unless it is framed: `Contract.framed`,
`LHL/Logic/Tables.lean`). -/

/-- A piece of the state: a local, a global scalar, a global array, or
    all the globals at once. -/
inductive Slot where
  | loc (x : Var)
  | gvar (gx : GVar)
  | arr (ga : GAVar)
  | glob
  deriving DecidableEq

/-- `s` holds in `σ` the value it holds in `σ₀`. -/
def Slot.Same : Slot → State → State → Prop
  | .loc x, σ₀, σ => σ.loc x = σ₀.loc x
  | .gvar gx, σ₀, σ => σ.glob.vars gx = σ₀.glob.vars gx
  | .arr ga, σ₀, σ => σ.glob.arrs ga = σ₀.glob.arrs ga
  | .glob, σ₀, σ => σ.glob = σ₀.glob

/-- Every slot of `S` holds in `σ` its value in `σ₀`. -/
def Frame : List Slot → State → State → Prop
  | [], _, _ => True
  | s :: S, σ₀, σ => s.Same σ₀ σ ∧ Frame S σ₀ σ

def Slot.isGlob : Slot → Bool
  | .glob => true
  | _ => false

def Slot.isGlobal : Slot → Bool
  | .loc _ => false
  | _ => true

def hasGlob : List Slot → Bool
  | [] => false
  | s :: S => s.isGlob || hasGlob S

/-- The slots an annotated command may write. -/
def ACmd.writes : ACmd → Slot → Bool
  | .lassign x _, s | .havocL x, s => decide (s = .loc x)
  | .gassign gx _, s | .havocG gx, s => decide (s = .gvar gx) || s.isGlob
  | .store ga _ _, s => decide (s = .arr ga) || s.isGlob
  | .call _ _, s => s.isGlobal
  | .lcall x _ _, s => s.isGlobal || decide (s = .loc x)
  | .seq c₁ c₂, s | .ite _ c₁ c₂ _, s => c₁.writes s || c₂.writes s
  | .whileDo _ _ c, s => c.writes s
  | _, _ => false

/-- The slots of `S` that `c` does not write.  When `c` writes a global
    and `S` has all the globals at once, they are replaced by the global
    slots `U` first.  The frame of a loop `c` (or a conditional `c`) in a
    body with slots `V` is `frameAfter U c V`. -/
def frameAfter (U : List Slot) (c : ACmd) (S : List Slot) : List Slot :=
  (if hasGlob S && c.writes .glob then S ++ U else S).filter fun s => !c.writes s

/-- The slots of a body: all the globals, the parameters and the
    locals. -/
def entryFrame (proc : Proc) : List Slot := .glob :: (proc.params ++ proc.locals).map .loc

/-- The global slots of a program, one per declared global and array. -/
def globalSlots (prog : Program) : List Slot :=
  prog.ints.map .gvar ++ prog.arrays.map fun a => .arr a.1

/-! ## 4. The generator -/

/-- `r` is a value (not a fault), and `k` holds of it. -/
def OkThen {α : Type} (r : Except Fault α) (k : α → Prop) : Prop :=
  match r with
  | .ok v => k v
  | .error _ => False

/-- The `n`-th call, of `p` from the initial state `i` (the caller's
    globals, the argument values): `p` is defined, its contract's
    precondition holds of `i`, and `k` holds of every exit its
    postcondition admits. -/
def callVC (F : ProcTable) (Γ : Contracts) (p : PName) (i : InitialState) (n : Nat)
    (k : Exit → Prop) : Prop :=
  Lbl "callee" ((F p).isSome = true) ∧ Lbl "pre" ((Γ p).pre i) ∧
    ∀ e, Hyp "callpost" n ((Γ p).post i e) → k e

/-- The value an exit returns, required by `x := call p(…)`. -/
def retThen (e : Exit) (k : Int → Prop) : Prop :=
  match e.retVal with
  | some v => k v
  | none => False

/-- The exits the `n`-th call's contract admits, through `k`. -/
def callPost (Γ : Contracts) (p : PName) (i : InitialState) (n : Nat) (k : Exit → Prop) : Prop :=
  ∃ e, Hyp "callpost" n ((Γ p).post i e) ∧ k e

/-- `rel F Γ U V σ₀ k c σ σ'`: falling off the end of `c` (at position
    `k`) from `σ` may reach `σ'`, as the conditions see it: calls through
    their contract's postcondition, loops through their invariant, frame
    and exit test.  The joins of `vcj` continue from every state it
    admits. -/
def rel (F : ProcTable) (Γ : Contracts) (U V : List Slot) (σ₀ : State) :
    Ix → ACmd → State → State → Prop
  | _, .skip, σ, σ' => σ' = σ
  | _, .lassign x e, σ, σ' => OkThen (evalExpr e σ) fun v => σ' = σ.updLocal x v
  | _, .gassign gx e, σ, σ' => OkThen (evalExpr e σ) fun v => σ' = σ.updGVar gx v
  | _, .store ga idx val, σ, σ' =>
      OkThen (evalExpr idx σ) fun i => OkThen (evalExpr val σ) fun v =>
        σ' = σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)
  | _, .havocL x, σ, σ' => ∃ v, σ' = σ.updLocal x v
  | _, .havocG gx, σ, σ' => ∃ v, σ' = σ.updGVar gx v
  | _, .assert _, σ, σ' => σ' = σ
  | k, .assume b, σ, σ' =>
      OkThen (evalBExpr b σ) fun bv => Hyp "assume" (k.asm + 1) (bv = true) ∧ σ' = σ
  | _, .ret, _, _ => False
  | _, .retv _, _, _ => False
  | k, .call p args, σ, σ' =>
      OkThen (evalArgs args σ) fun vs =>
        callPost Γ p (σ.glob, vs) (k.call + 1) fun e => σ' = { glob := e.state.glob, loc := σ.loc }
  | k, .lcall x p args, σ, σ' =>
      OkThen (evalArgs args σ) fun vs =>
        callPost Γ p (σ.glob, vs) (k.call + 1) fun e =>
          ∃ v, e.retVal = some v ∧ σ' = { glob := e.state.glob, loc := upd σ.loc x v }
  | k, .seq c₁ c₂, σ, σ' =>
      ∃ σm, rel F Γ U V σ₀ k c₁ σ σm ∧ rel F Γ U V σ₀ (k.add c₁.ix) c₂ σm σ'
  | k, .ite b c₁ c₂ _, σ, σ' =>
      OkThen (evalBExpr b σ) fun bv =>
        (Join (k.cond + 1) true (bv = true) ∧
          rel F Γ U V σ₀ { k with cond := k.cond + 1 } c₁ σ σ') ∨
        (Join (k.cond + 1) false (bv = false) ∧
          rel F Γ U V σ₀ (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂ σ σ')
  | k, .whileDo inv b c, σ, σ' =>
      Hyp "inv" (k.loop + 1) (inv σ₀ σ') ∧ Hyp "wframe" (k.loop + 1) (Frame (frameAfter U c V) σ σ') ∧
        Hyp "guard" (k.loop + 1) (OkThen (evalBExpr b σ') fun bv => bv = false)

/-- **The verification conditions** of the annotated command `c` from
    the state `σ`: `K` must hold after falling off the end, `R` after a
    return.  `F` is the procedure table, `Γ` the contracts calls are
    checked against, `U` the global slots, `V` the slots of the body
    (frames are drawn from them), `σ₀` the body's entry state (passed to
    the invariants and cuts) and `k` the position of `c`.

    Continuation style (Flanagan and Saxe's nested form): the rest of
    the body is `K`, so each fact is stated once on its path.

    * An expression contributes "it evaluates without fault, and the
      rest holds of its value" (`OkThen`); a store, that the index is in
      bounds; an `assert`, that its test is true; an `assume`, its test
      as a hypothesis.
    * A loop contributes its invariant at entry, then, for every state
      satisfying it and the loop's frame (the slots the loop body does
      not write keep their value from the loop's entry), the body's
      conditions back to the invariant and the frame when the test is
      true, the rest when it is false.
    * A call contributes the callee's contract (`callVC`); `x := call`
      also requires the exit to carry a value.
    * A conditional without a cut checks each branch with the
      continuation `True`, then continues from every state its join
      relation `rel` admits (`K` occurs once); with a cut `φ`, it checks
      `φ` and the frame (the slots neither branch writes keep their
      value from the conditional's entry) at the end of each branch and
      continues from every state satisfying them. -/
def vcj (F : ProcTable) (Γ : Contracts) (U V : List Slot) (σ₀ : State) (R : Exit → Prop) :
    Ix → ACmd → (State → Prop) → State → Prop
  | _, .skip, K, σ => K σ
  | k, .lassign x e, K, σ =>
      At "assign" (k.asgn + 1) (OkThen (evalExpr e σ) fun v => Rest (K (σ.updLocal x v)))
  | k, .gassign gx e, K, σ =>
      At "assign" (k.asgn + 1) (OkThen (evalExpr e σ) fun v => Rest (K (σ.updGVar gx v)))
  | k, .store ga idx val, K, σ =>
      At "store" (k.store + 1) (OkThen (evalExpr idx σ) fun i => OkThen (evalExpr val σ) fun v =>
        Lbl "bounds" (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) ∧
        Rest (K (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))))
  | _, .havocL x, K, σ => ∀ v, K (σ.updLocal x v)
  | _, .havocG gx, K, σ => ∀ v, K (σ.updGVar gx v)
  | k, .assert b, K, σ =>
      At "assert" (k.asrt + 1) (OkThen (evalBExpr b σ) fun bv => bv = true ∧ Rest (K σ))
  | k, .assume b, K, σ =>
      At "assume" (k.asm + 1)
        (OkThen (evalBExpr b σ) fun bv => Hyp "assume" (k.asm + 1) (bv = true) → Rest (K σ))
  | k, .ret, _, σ => At "ret" (k.ret + 1) (R (.ret none σ))
  | k, .retv e, _, σ => At "ret" (k.ret + 1) (OkThen (evalExpr e σ) fun v => R (.ret (some v) σ))
  | k, .call p args, K, σ =>
      At "call" (k.call + 1) (OkThen (evalArgs args σ) fun vs =>
        callVC F Γ p (σ.glob, vs) (k.call + 1) fun e =>
          Rest (K { glob := e.state.glob, loc := σ.loc }))
  | k, .lcall x p args, K, σ =>
      At "call" (k.call + 1) (OkThen (evalArgs args σ) fun vs =>
        callVC F Γ p (σ.glob, vs) (k.call + 1) fun e =>
          retThen e fun v => Rest (K { glob := e.state.glob, loc := upd σ.loc x v }))
  | k, .seq c₁ c₂, K, σ =>
      vcj F Γ U V σ₀ R k c₁ (fun σ' => vcj F Γ U V σ₀ R (k.add c₁.ix) c₂ K σ') σ
  | k, .ite b c₁ c₂ none, K, σ =>
      At "if" (k.cond + 1) (OkThen (evalBExpr b σ) fun bv =>
        (Hyp "cond" (k.cond + 1) (bv = true) →
          Rest (vcj F Γ U V σ₀ R { k with cond := k.cond + 1 } c₁ (fun _ => True) σ)) ∧
        (Hyp "cond" (k.cond + 1) (bv = false) →
          Rest (vcj F Γ U V σ₀ R (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂
            (fun _ => True) σ))) ∧
      ∀ σ', rel F Γ U V σ₀ k (.ite b c₁ c₂ none) σ σ' → K σ'
  | k, .ite b c₁ c₂ (some φ), K, σ =>
      At "if" (k.cond + 1) (OkThen (evalBExpr b σ) fun bv =>
        (Hyp "cond" (k.cond + 1) (bv = true) →
          Rest (vcj F Γ U V σ₀ R { k with cond := k.cond + 1 } c₁ (fun σ' =>
            At "if" (k.cond + 1) (Lbl "cut" (Lbl "then" (φ σ₀ σ')) ∧
              Lbl "frame" (Lbl "then" (Frame (frameAfter U (.ite b c₁ c₂ (some φ)) V) σ σ'))))
            σ)) ∧
        (Hyp "cond" (k.cond + 1) (bv = false) →
          Rest (vcj F Γ U V σ₀ R (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂ (fun σ' =>
            At "if" (k.cond + 1) (Lbl "cut" (Lbl "else" (φ σ₀ σ')) ∧
              Lbl "frame" (Lbl "else" (Frame (frameAfter U (.ite b c₁ c₂ (some φ)) V) σ σ'))))
            σ))) ∧
      ∀ σ', Hyp "cut" (k.cond + 1) (φ σ₀ σ') →
        Hyp "frame" (k.cond + 1) (Frame (frameAfter U (.ite b c₁ c₂ (some φ)) V) σ σ') → K σ'
  | k, .whileDo inv b c, K, σ =>
      At "while" (k.loop + 1) (Lbl "entry" (inv σ₀ σ) ∧
        ∀ σ', Hyp "inv" (k.loop + 1) (inv σ₀ σ') →
          Hyp "wframe" (k.loop + 1) (Frame (frameAfter U c V) σ σ') →
          OkThen (evalBExpr b σ') fun bv =>
            (Hyp "guard" (k.loop + 1) (bv = true) →
              Rest (vcj F Γ U V σ₀ R { k with loop := k.loop + 1 } c (fun σ'' =>
                At "while" (k.loop + 1) (Lbl "inductive" (inv σ₀ σ'') ∧
                  Lbl "inductive" (Lbl "frame" (Frame (frameAfter U c V) σ σ'')))) σ')) ∧
            (Hyp "guard" (k.loop + 1) (bv = false) → Rest (K σ')))

/-! ## 5. Whole programs -/

/-- The conditions of `p`'s body under its annotation `a`: from every
    initial state its contract admits (with as many arguments as `p` has
    parameters, under `a.arity`), the body's conditions against the
    contract's postcondition, calls checked against `annContracts F A`. -/
def ProcVC (F : ProcTable) (U : List Slot) (A : Annots) (p : PName) (a : ProcAnn) : Prop :=
  ∀ proc, F p = some proc → ∀ i : InitialState, a.spec.pre i →
    (a.arity = true → i.2.length = proc.params.length) →
    InProc p.name (vcj F (annContracts F A) U (entryFrame proc) (calleeEntry i.1 proc i.2)
      (a.spec.post i) Ix.zero (annot proc.body a.invs a.cuts)
      (fun σ => Lbl "post" (a.spec.post i (.ok σ))) (calleeEntry i.1 proc i.2))

/-- Every listed procedure of `prog` meets its contract's conditions (an
    entry shadowed by an earlier one for the same name is not checked). -/
def ProcsVC (prog : Program) (A : Annots) : Prop :=
  ∀ x ∈ A, findAnn A x.1 = some x.2 → ProcVC prog.table (globalSlots prog) A x.1 x.2

/-- `main`'s body, with the invariants `invs` and the cuts `cuts`, meets
    `s` from every entry state `s` admits (calls checked against
    `annContracts`). -/
def MainVC (prog : Program) (A : Annots) (s : Spec) (invs : List Inv)
    (cuts : List (Option Inv) := []) : Prop :=
  ∃ proc, prog.table prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      vcj prog.table (annContracts prog.table A) (globalSlots prog) (entryFrame proc) σ₀
        (s.post σ₀) Ix.zero (annot proc.body invs cuts) (fun σ => Lbl "post" (s.post σ₀ (.ok σ))) σ₀

/-- **A proof of `P` in the vcgen method**: annotations (contracts,
    loop invariants and cuts by procedure name; invariants and cuts for
    `main`'s body) whose conditions hold. -/
inductive ProgramProvable (S : Spec) (P : Program) : Prop where
  | intro (A : Annots) (invs : List Inv) (cuts : List (Option Inv))
      (procs : ProcsVC P A) (main : MainVC P A S invs cuts)

/-- The conditions of a program against `s` through `main`'s contract:
    every listed procedure meets its contract, `main` exists, and on
    every entry state `s` admits, `main`'s contract (called with no
    argument) gives `s`. -/
def ProgramVC (prog : Program) (A : Annots) (s : Spec) : Prop :=
  ProcsVC prog A ∧ (prog.table prog.main).isSome = true ∧
  ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
    (annContracts prog.table A prog.main).pre (σ₀.glob, []) ∧
    ∀ e, (annContracts prog.table A prog.main).post (σ₀.glob, []) e → s.post σ₀ e

/-- `s` follows from `p`'s entry in `annContracts F A` (consequence and
    adaptation): for calls with the declared number of arguments, `s.pre`
    gives the contract's precondition and its postcondition gives
    `s.post`. -/
def AdaptVC (F : ProcTable) (A : Annots) (p : PName) (s : Contract) : Prop :=
  ∃ proc, F p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
      (annContracts F A p).pre i ∧ ∀ e, (annContracts F A p).post i e → s.post i e

end LHL.Vcgen
