# Rely-guarantee for LHLConc

`LHLConc/RG/` is a rely-guarantee logic (Jones, "Tentative steps toward a
development method for interfering programs", TOPLAS 5(4), 1983) for the
concurrent language of [`LANGUAGE.md`](LANGUAGE.md). The triple is
*defined* on the interleaving semantics (`CStep`), not axiomatised; each
rule is a theorem proved once against `CStep`; a proof of a program ends
with `Triple.cholds`, which gives the trusted statement `CHolds spec
program`. Nothing here is trusted, and every theorem uses the standard
axioms only.

Ported from Leanified's `LeanifiedHL/Lang/Conc/RG/` (`Triple.lean`,
`Rules.lean`, `Par.lean`, `Assn.lean`, `Call.lean`, `Tactic.lean`) and its
design `docs/concurrency/rg-design.md` §0. The design is Leanified's; the
departures are listed at the end, the main one being the rule for
recursive procedures, which Leanified does not have.

| Module | Contents |
|---|---|
| `RG/Assn.lean` | assertions `GAssn`, actions `Act` and their lattice (`⊔ ⊓ ⊥ ⊤`, scoped notation), vocabulary, `Stable` and its algebra |
| `RG/Triple.lean` | `Guar`, `StepSafe`, the step-indexed `SafeN`, contract tables (`BodySpec`, `RGTable`, `ValidN`, `Valid`), `Triple`, consequence, `Valid.validN`, `Triple.cholds` |
| `RG/Rules.lean` | sequencing, tests, loops, every basic command (calls aside), `atomic`, `await`, `frame` |
| `RG/Par.lean` | `Triple.par`, `Triple.par_bool` |
| `RG/Call.lean` | the frame lemma, `Triple.call`/`lcall` by contract (recursion), `Triple.call_body`/`lcall_body` |
| `RG/Arrays.lean` | ranges of cells a thread owns: `Act.keepCells`, `Act.onlyCells`, cells after a store |
| `RG/Tactic.lean` | `rg_seq`, `rg_step`, `rg_if`, `rg_while`, `rg_simp`, `rg_stable`, `rg_eval` |
| `RG/Tests.lean` | disjoint threads; two threads under a lock, with a ghost |
| `RG/TestRec.lean` | a recursive procedure run by two threads on disjoint ranges |

## 1. Assertions, actions, views

A thread runs on a release `State` `⟨glob, loc⟩`: `glob` (global scalars
and arrays) is shared, `loc` is the thread's own. That split is in the
release's `Core`, so the logic follows it:

- an **assertion** `GAssn Gh := Gh → State → Prop` reads a ghost value and
  the thread's view (shared state and own locals);
- an **action** `Act Gh := Gh → GlobalState → Gh → GlobalState → Prop`
  relates ghost and shared state before and after a step. A relation
  cannot read anyone's locals, by its type.
- an **environment step** from my view `σ` is an `Rl` action on
  `(g, σ.glob)` to `(g', γ')`, after which I see `σ.withGlob γ'` (new
  shared state, my locals). `Stable Rl A`: `A` survives every such step.

The **ghost** is one value for the whole program (auxiliary state the
proof keeps, never observed): own steps choose its next value (`∃ g'`), the
environment's moves are the rely's. Take `Gh := Unit` when none is needed.

Vocabulary (`RG/Assn.lean`): `Act.preserves I`, `Act.ends I`,
`Act.ghostSame f`, `Act.varSame gx`, `Act.arrSame a`, `Act.others Gs i`;
stability lemmas `Stable.and`, `.and_of`, `.or`, `.exists`, `.forall`,
`.loc` (an assertion on locals is stable under anything), `.imp_loc`,
`.of_ghostSame`, `.of_ends`, `.of_preserves`, `.of_inv` (the invariant
folded), `.of_others` (stability per pair of threads), `.mono`, `.bot`,
`.const`.

## 2. The triple

```lean
def Guar Gu g σ g' σ' := (g' = g ∧ σ'.glob = σ.glob) ∨ Gu g σ.glob g' σ'.glob

def StepSafe Gu S g σ : StepRes → Prop
  | .next r' σ' => ∃ g', Guar Gu g σ g' σ' ∧ S r' g' σ'
  | .fault _ => False

def SafeN F Rl Gu Q R : Nat → Rt → Gh → State → Prop
  | 0, _, _, _ => True
  | n + 1, r, g, σ =>
      (r = .src (.basic .skip) → Q g σ) ∧ (∀ mv, r = .ret mv → R mv g σ) ∧
      (∀ res, CStep F r σ res → StepSafe Gu (SafeN F Rl Gu Q R n) g σ res) ∧
      (r ≠ .src (.basic .skip) → ∀ g' γ', Rl g σ.glob g' γ' →
        SafeN F Rl Gu Q R n r g' (σ.withGlob γ'))

def Triple F Γ Rl Gu P C Q R :=
  Stable Rl P ∧ ∀ n, ValidN F Γ n → ∀ g σ, P g σ → SafeN F Rl Gu Q R (n + 1) (.src C) g σ
```

`Triple F Γ Rl Gu P C Q R` (`F` the procedure table, `Γ` a contract table,
§4): from a ghost and view in `P`, alongside an environment whose steps
`Rl` allows, `C` never faults, each of its steps respects `Gu` with a
ghost the proof chooses, a fall-through ends in `Q`, a return with value
`mv` ends in `R mv` and stays there while the environment acts. Blocking
and divergence owe nothing (partial correctness, as `CHolds`).

As in Leanified: `P` is stable by definition; a fall-through post is
checked when reached and not kept, since what runs next asks for it as its
own stable precondition (and a `par` node or call frame waiting on a
finished thread asks for its stability), so every assertion of a
derivation is checked for stability once; a return post is kept. `Guar`'s
first disjunct makes steps that keep the shared state and the ghost free:
writes to locals, guards, call entry and exit, fork and join.

Return posts are indexed by the returned value (`R : Option Int → GAssn
Gh`): the release's `ret`/`retv` and the value an `x := call p(…)` stores.
`none` is `ret`, and also falling off a procedure's end in a contract.

## 3. Rules (`RG/Rules.lean`, `RG/Par.lean`)

Every rule's premises are quantified over the ghost and view; `σ'` is the
view after the step. "Stable" is `Stable Rl P` of the precondition. A
basic command's rule concludes on its leaf, e.g.
`Triple F Γ Rl Gu P (.basic (.lassign x e)) Q R`; `CMD ("x" ::= e)`, the
embedding `Cmd.toC` of the sequential assignment, is that same leaf, and
`CMD (c₁ ;; c₂)` is `.seq` of the two embeddings, so sequential code takes
`seq`, `ite` and `whileDo`.

| rule | premises |
|---|---|
| `skip` | stable; `P → Q` |
| `lassign x e` | stable; `P → ∃ v, evalExpr e σ = .ok v ∧ ∃ g', Guar Gu g σ g' σ' ∧ Q g' σ'` |
| `gassign`, `store` (index in bounds), `havocL`, `havocG` (for every value) | likewise |
| `assert b` | stable; `P → evalBExpr b σ = .ok true ∧ Q g σ` |
| `assume b` | stable; `P → ∃ bv, … ∧ (bv = true → Q g σ)` |
| `assert_ghost`, `assume_ghost` | as `assert`, `assume`, `Q` reached by a ghost move, `∃ g', Guar Gu g σ g' σ ∧ Q g' σ` |
| `ret`, `retv e` | stable; `R none` (each `R (some v)`) stable; `P →` it |
| `seq` | `{P} C₁ {M ∣ R}`, `{M} C₂ {Q ∣ R}` |
| `ite` | stable; `P → ∃ bv, eval = .ok bv ∧ (bv → P₁) ∧ (¬bv → P₂)`; the branches from `P₁`, `P₂` |
| `whileDo` | `I` stable; `I → ∃ bv, … ∧ (bv → P₁) ∧ (¬bv → Q)`; `{P₁} C {I ∣ R}` |
| `ite_ghost`, `whileDo_ghost` | as `ite`, `whileDo`, each branch reached by a ghost move at the test, `∃ g', Guar Gu g σ g' σ ∧ P₁ g' σ` |
| `atomic c` | stable; `c.mayRet → ∀ mv, Stable Rl (R mv)`; `P → AtomicPost F Gu c Q R g σ` |
| `await b c` | as `atomic`, under `b` evaluating to `true` |
| `par` | below |
| `call`, `lcall`, `call_body`, `lcall_body` | §4 |
| `conseq`, `pre`, `post`, `rely`, `guar`, `exists_pre`, `false_pre`, `table` | `RG/Triple.lean` |
| `frame` | `Fr : Gh → GlobalState → Prop` with `Rl ≤ Act.preserves Fr`, `Gu ≤ Act.preserves Fr`, conjoined to `P`, `Q`, `R` |

A test reads its guard in one step and the branch starts after it, so
branches get named preconditions rather than `P ∧ b`.

**Atomic blocks.** `⟨c⟩` and `⟨await b then c⟩` run their body by
`BigStep` in one step, so their premise is Core's sequential safety:

```lean
def ExitPost Gu Q R g σ : Exit → Prop
  | .ok τ => ∃ g', Guar Gu g σ g' τ ∧ Q g' τ
  | .ret mv τ => ∃ g', Guar Gu g σ g' τ ∧ R mv g' τ
def AtomicPost F Gu c Q R g σ := LHL.Safe F c σ (ExitPost Gu Q R g σ)

theorem Triple.atomic (hP : Stable Rl P) (hR : c.mayRet = true → ∀ mv, Stable Rl (R mv))
    (h : ∀ g σ, P g σ → AtomicPost F Gu c Q R g σ) : Triple F Γ Rl Gu P (.atomic c) Q R
```

Any of the release's sequential logics proves it: by WP,
`LHL.WP.sound (LHL.WP.exact_valid F) d` turns a derivation
`d : WpD F (ExactContracts F) c (ExitPost Gu Q R g σ) σ` into it. For
small bodies, `AtomicPost.skip`, `.lassign`, `.gassign`, `.store`, `.seq`,
`.ite`, `.mono`.

**Parallel composition.**

```lean
theorem Triple.par
    (h₁ : Triple F Γ R₁ G₁ P₁ C₁ Q₁ (fun _ => Q₁)) (h₂ : Triple F Γ R₂ G₂ P₂ C₂ Q₂ (fun _ => Q₂))
    (hQ₁ : Stable R₁ Q₁) (hQ₂ : Stable R₂ Q₂)
    (hR₁ : Rl ⊔ G₂ ≤ R₁) (hR₂ : Rl ⊔ G₁ ≤ R₂) (hG : G₁ ⊔ G₂ ≤ Gu)
    (hP : Stable Rl P) (hPP : ∀ g σ, P g σ → P₁ g σ ∧ P₂ g σ)
    (hjoin : ∀ g σ ℓ, Q₁ g σ → Q₂ g { glob := σ.glob, loc := ℓ } → Q g σ) :
    Triple F Γ Rl Gu P (.par C₁ C₂) Q R
```

Both branches start from the parent's view (each with a copy of its
locals); a branch's return ends the branch, so its return post is its
post; a finished branch waits in its stable post; the parent continues
with the left branch's locals, and reads the right one's post on a view
with the same shared state. `Triple.par_bool` is the two-thread case
indexed by `Bool`, one thread proof for both when the code is the same.

## 4. Procedures and recursion (`RG/Call.lean`)

A call is a step to `frame dst ℓ (src proc.body.toC)` on the callee's
entry view `calleeEntry σ.glob proc vs`; the body runs statement by
statement in the calling thread; `frameDone`/`frameRet` put the caller's
locals `ℓ` back. Entry and exit change neither the shared state nor the
ghost (free under `Guar`), and the caller's locals are saved by the
semantics, so no assertion carries them across a call.

**Contract tables.**

```lean
structure BodySpec (Gh : Type) where
  rely : Act Gh
  guar : Act Gh
  pre : GAssn Gh                  -- on the callee's entry view
  post : Option Int → GAssn Gh    -- none: fallen off the end or `ret`; some v: `retv`

abbrev RGTable (Gh : Type) := PName → BodySpec Gh → Prop

def ValidN F Γ n := ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    ∀ g σ, S.pre g σ → SafeN F S.rely S.guar (S.post none) S.post n (.src proc.body.toC) g σ

def Valid F Γ := ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    Triple F Γ S.rely S.guar S.pre proc.body.toC (S.post none) S.post
```

A table gives each procedure a *family* of specifications, so a
specification may depend on the arguments, on logical variables (the
contents of a segment before it is sorted), on the caller's rely and
guarantee: `Γ p S := p = "quicksort" ∧ ∃ lo hi A, S = qsSpec lo hi A`.

**Why recursion is sound.** A triple assumes the table for `n` steps and
owes `n + 1`. Entering a call is a step, so the call is safe for `n + 1`
steps as soon as the body is safe for `n`, which the assumption gives.
`Valid.validN : Valid F Γ → ∀ n, ValidN F Γ n` closes the circle by
induction on `n`: at `0` there is nothing to prove; at `n + 1` each body's
triple, given `ValidN F Γ n`, gives its `SafeN (n + 1)`. Bodies are proved
assuming every contract of the table, themselves included: the release's
sequential `Valid F Γ` (`LHL/WP/WP.lean`), with the induction on the step
index in place of the induction on `BigStep` (Leanified's rg-design §0.6
sketches this, not built there).

**The rule.**

```lean
def RetPost Q dst ℓ mv g γ : Prop :=          -- the caller's post at the return
  match dst, mv with
  | none, _ => Q g { glob := γ, loc := ℓ }
  | some x, some v => Q g { glob := γ, loc := upd ℓ x v }
  | some _, none => False                     -- `noReturnValue`

def CallOK Rl Gu Q dst proc vs S g σ : Prop :=
  S.pre g (calleeEntry σ.glob proc vs) ∧ Rl ≤ S.rely ∧ S.guar ≤ Gu ∧
    ∃ Fr : Gh → GlobalState → Prop, Fr g σ.glob ∧ Rl ≤ Act.preserves Fr ∧
      S.guar ≤ Act.preserves Fr ∧
      ∀ mv g' τ, S.post mv g' τ → Fr g' τ.glob → RetPost Q dst σ.loc mv g' τ.glob

theorem Triple.call {p : PName} {args : List Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧ Γ p S ∧
      CallOK Rl Gu Q none proc vs S g σ) :
    Triple F Γ Rl Gu P (.basic (.call p args)) Q R
```

`Triple.lcall` is the same for `x := call p(args)` with `CallOK … (some
x) …`. `Fr` is a frame: facts about the ghost and the shared state that
the caller's rely and the body's guarantee keep (the cell just written,
the pivot neither thread touches). `CallOK.intro` (no frame) and
`CallOK.framed` build it. `Triple.call_body`, `lcall_body` take the body's
triple at the call site instead of the table (Leanified's `Triple.call`),
for calls that need no recursion.

`RG/TestRec.lean` uses it: `fill(lo, hi)` (`if lo < hi then a[lo] := 1;
fill(lo + 1, hi)`) with one specification per range, under the rely "no
other step changes `a`'s length or a cell of `[lo, hi)`" and the guarantee
"no length and no cell outside `[lo, hi)` changes"; the inner call reads
the specification of `[lo + 1, hi)` from the table, the cell written is
the frame; `main` runs `fill(0, 5) ∥ fill(5, 10)` and `prog_correct :
CHolds spec prog`.

## 5. The closed-system theorem

```lean
theorem Triple.cholds {s : CSpec} {P : CProgram} {Γ : RGTable Gh} (hΓ : Valid P.table Γ)
    (Pm : State → GAssn Gh)
    (hinit : ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → ∃ g, Pm σ₀ g σ₀)
    (hmain : ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
      Triple P.table Γ Rl Gu (Pm σ₀) P.main (fun _ => s.post σ₀) (fun _ _ => s.post σ₀)) :
    CHolds s P
```

Any rely and guarantee (a whole program has no environment; `⊥`, `⊤` are
the usual choice). The proof (`csafe_of_safeN`) follows a `Reach`
derivation, one `SafeN` index per step. A program without calls uses
`RGTable.empty` and `Valid.empty`. `hinit` and `hmain` get the entry-state
facts (array lengths), which Leanified's version left to each proof.

## 6. Tactics (`RG/Tactic.lean`)

Leanified's `RG/Tactic.lean` (3,243 lines) automates whole derivations.
Its collector and quicksort proofs apply the rules by hand, `rg_seq` the
one tactic they use; so this file keeps what makes the rules usable:

- `rg_seq [M₁, …, Mₖ]`: split a right-nested sequence (`;;;`, or `;;`
  under `CMD`, which `Cmd.toC` makes a `;;;`) of `k + 1` statements at the
  middle assertions.
- `rg_step`: apply the rule of the statement in the goal; its premises
  are left in order, stability first.
- `rg_if P₁ P₂`, `rg_while P₁`: a test, a loop, the branch (body)
  preconditions named; a loop's invariant is the goal's precondition.
- `rg_simp [lemmas] at loc`: `simp` with views, state updates, `upd`,
  `calleeEntry`, `assignParams` and the notation's `σ.lv`/`σ.gv`/`σ.arr`
  unfolded.
- `rg_stable`: `Stable.bot`, `Stable.const`, an assumption, or the rely
  step introduced and `rg_simp at *`.
- `rg_eval`: an evaluation by `rfl`, else by `rg_simp` with Core's
  evaluation. Array reads in bounds: `LHL.Lib.evalExpr_aread_of_lt`.

For a derivation: assertions as definitions; one stability lemma per
assertion (`Stable.and_of`, `Stable.of_inv`), stated once; each statement
`refine Triple.lassign hst fun g σ hp => ⟨_, rfl, g, .updLocal, ?_⟩` or
`rg_step`; Leanified's patterns (`rg-design.md` §0.8) apply.

## 7. Departures from Leanified

- **Relations read the shared state only.** Leanified's states mix shared
  and private names in one store, so its relations read views through
  `merge` and a convention keeps them off locals; here the type does it
  (`Act` over `GlobalState`), and `merge`, `SharedOnly`, `LocalOnly`,
  `frame_local` have no counterpart: an assertion on locals is stable
  under anything (`Stable.loc`), and a call cannot disturb its caller's
  locals.
- **Return posts carry the value** (`R : Option Int → GAssn Gh`), for the
  release's `retv` and `x := call p(…)`.
- **Contract tables and recursion** (§4): new. Leanified's call rule takes
  the body's triple at the call site and excludes recursion; here
  `Triple.call_body` is that rule and `Triple.call` the recursive one. The
  table parameter `Γ` and the index `ValidN F Γ n` in the triple's
  definition are the price; a derivation without calls never mentions
  them (`RGTable.empty`).
- **No abort, no `exit`**: the release's semantics has neither (a step
  goes on or faults), so `StepSafe` has two cases and there is no exit
  postcondition.
- **Atomic bodies by Core's `Safe`** (`AtomicPost`), which the release's
  WP and Hoare logics deliver, in place of Leanified's `wpRP`.
- **One rule per construct**: a sequential command is `c.toC`
  (`LANGUAGE.md`, C1), its `;`, `if` and `while` the concurrent ones, so
  `seq`, `ite`, `whileDo` (and the `_ghost` forms) cover sequential code
  too; Leanified's twin rules on sequential leaves (`com_seq`, `com_if`,
  `com_while`, `com_if_ghost`, `com_while_ghost`) have no counterpart.
- **Left out**: trees of threads (`PTree`, `parTree`), the lock
  rule (`LOCK m` is an `await`), `CCom` procedures, `Stable.of_others_add`
  and the rotation machinery, and most of the tactic library. Neither
  program needs them.

## 8. Arrays (`RG/Arrays.lean`)

Threads working on disjoint parts of one array rely on the others leaving
their range alone and guarantee they leave the rest alone:
`Act.keepCells a lo hi` (length and cells of the closed `[lo, hi]` stay)
and `Act.onlyCells a lo hi` (length and cells outside it stay), over
`cellOf γ a k := (γ.arrs a)[k.toNat]?.getD 0`, the release's normal form.
Disjoint ranges: `onlyCells_le_keepCells`; a recursive call's nested
range: `keepCells_mono`, `onlyCells_mono`; a store into the range:
`Guar.store_onlyCells`, its cells by `cellOf_set_self`, `cellOf_set_ne`.
`RG/TestRec.lean` uses them.
