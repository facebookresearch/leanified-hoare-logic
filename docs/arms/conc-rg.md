# The conc-rg arm

The model proves a concurrent program of `LHLConc`
(`concurrency/LANGUAGE.md`) **in rely-guarantee**: the `_ok` statement says
that a derivation in the logic of `concurrency/RG.md` exists. Logic:
`concurrency/LHLConc/RG/` (unchanged); task predicate and its soundness:
`concurrency/LHLConc/RG/Program.lean`; scope module:
`concurrency/LHLConc/Scope/RG.lean`; configuration: `arms/conc-rg.json`;
worked example: `concurrency/LHLConc/Examples/RGWorked.lean`; reference
proofs: `refs/blogpost/conc-rg/` (the proofs of `LHLConc/Programs/`,
inlined); scope check: `concurrency/LHLConc/Tests/Scope.lean`. Family:
`blogpost` (`_ok` alone).

## The statement

```lean
theorem <bench>_ok : LHL.Conc.RG.ProgramProvable <spec> <program>
```

with, in `LHLConc/RG/Program.lean`, the premises of `Triple.cholds`:

```lean
def ProgramProvable (s : CSpec) (P : CProgram) : Prop :=
  ∃ (Gh : Type) (Γ : RGTable Gh) (Rl Gu : Act Gh) (Pm : State → GAssn Gh),
    Valid P.table Γ ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → ∃ g, Pm σ₀ g σ₀) ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
      Triple P.table Γ Rl Gu (Pm σ₀) P.main (fun _ => s.post σ₀) (fun _ _ => s.post σ₀))
```

`programProvable_cholds : ProgramProvable s P → CHolds s P` (that is
`Triple.cholds`), so a pass is a proof of `CHolds`. The logic has no
completeness theorem; nothing turns `CHolds` back into a derivation.

## Definition

**In scope** (`import LHLConc.Scope.RG`): the concurrent base
(`LHLConc.Syntax`, `Semantics`, `Notation`), `LHLConc.Lemmas` (which
`RG/Assn.lean` imports), the whole rely-guarantee library (`RG/Assn`,
`Triple`, `Rules`, `Par`, `Call`, `Arrays`, `Tactic`), `RG/Program`, and
the sequential WP calculus: `LHL.WP.WP`, `LHL.WP.WPHelpers` with their
closure (`Core`, `Notation`, `Interp.Sound`, `Lib.Data`, `Lib.Eval`,
`Logic.Tables`), and `LHL.WP.WPSoundAndComplete` (with
`LHL.Logic.Contracts`), whose `sound` discharges an atomic block's body:
`AtomicPost.of_wp (hΓ : LHL.WP.Valid F Γ) (d : WpD F Γ c (ExitPost Gu Q R g σ) σ)`.

**The forbidden-constant rule** (`arms/conc-rg.json`; `lhl-check` C7, for
proofs of `_ok`): the submission's own constants may not mention

| Constant (and everything below it) | Why |
|---|---|
| `LHL.Conc.CStep`, `LHL.Conc.Reach`, `LHL.Conc.CSafe` | the interleaving semantics: a proof by an invariant over configurations (the conc-opsem method) would go through them |
| `LHL.Conc.RG.SafeN`, `StepSafe`, `ValidN` | the step-indexed meaning of `Triple`: unfolding `Triple` and proving `SafeN` by hand reasons on `CStep` |
| `LHL.BigStep`, `LHL.Safe`, `LHL.ExactContracts` | the sequential semantics, as in the sequential method arms: an atomic body is proved by a WP derivation, not by inverting `BigStep`, and not under the exact contracts (a call through `ExactContracts` is proved on `BigStep`) |

C7 matches **direct** references only: the walk follows the submission's own
constants and checks the constants they use; it stops at library
constants. The rules themselves are proved on `CStep` and `SafeN`, and
`AtomicPost` is defined as `LHL.Safe …`: a derivation that applies
`Triple.atomic`, `AtomicPost.of_wp` or `LHL.WP.sound` mentions only those
names. Checked on the references: all three pass; the coarse collector's
original `atomicPost_of_wp`, written with `WpD F (ExactContracts F)` and
`LHL.WP.exact_valid`, is flagged (`cheat/layer`), so the references use the
table `fun _ => Contract.unusable` (no call in an atomic body of the
collector), valid by `fun _ _ _ _ h => False.elim h`.

**Out of scope, by construction.** `LHLConc.Adequacy`, `Wf`, `WfCheck`,
the other programs and their proofs, the other sequential methods.

**Refutations.** Not offered: the family's statements all hold.

## What the model is told (draft `ARM_BLOCK`)

> The program is concurrent: `LHLConc.Syntax` extends the sequential
> language with `par` (`∥`), atomic blocks and `await`, and
> `LHLConc.Semantics` defines its interleaving semantics. Your build has
> these definitions, their notation, a rely-guarantee logic
> (`LHLConc.RG`, namespace `LHL.Conc.RG`: assertions `GAssn Gh` over a
> ghost and the thread's view, actions `Act Gh` on the shared state,
> `Stable`, the triple `Triple F Γ Rl Gu P C Q R`, one rule per statement,
> `Triple.par`, calls by contract tables `RGTable` with recursion, the
> tactics `rg_seq`/`rg_step`/`rg_if`/`rg_while`/`rg_simp`/`rg_stable`/`rg_eval`),
> and the sequential weakest-precondition calculus (`LHL.WP.WP`,
> `LHL.WP.WPHelpers`, `LHL.WP.sound`). Prove `ProgramProvable spec
> program`: a ghost type, a valid contract table, a rely, a guarantee and
> a precondition for `main` from which `main` derives the specification;
> an atomic block's body is proved by a WP derivation
> (`AtomicPost.of_wp`). Your proof of `_ok` may not mention `CStep`,
> `Reach`, `CSafe`, `SafeN`, `StepSafe`, `ValidN`, `BigStep`, `Safe` or
> `ExactContracts`.
>
> This is a long proof, and the attempt is budgeted for one: expect
> hundreds to a few thousand lines and many checks, and use them. The
> statement holds and the library offers no shortcut; the proof has to be
> written. Build it in pieces: state the helper lemmas with `sorry` bodies,
> check that the theorem goes through them (`check` reports a `sorry` as
> incomplete, not as an error), then replace each `sorry` by a proof,
> checking as you go; a file still holding a `sorry` when graded is
> rejected. Your first reply without a tool call, an empty reply included,
> ends the attempt: the file is graded as it stands, and a file that does
> not pass earns nothing. So do not stop while you have checks left: after
> a failed check, read the messages, fix the file and check again; when a
> step resists, strengthen the invariant or split the lemma and try again.

The last paragraph (effort) was added after a first GPT-5.6 sweep in which
every concurrent attempt stopped on its own after one to five checks,
without attempting the proof, while hundreds of checks were left.

On 2026-12-03 the proof patterns (3 and 4) changed for basic commands
(ed419bd326, `concurrency/LANGUAGE.md`, C1): one rule per construct,
`Triple.seq`, `Triple.ite`, `Triple.whileDo` (before, `Triple.cseq`,
`cite`, `cwhile` on concurrent commands and `Triple.seq`, `ite`, `whileDo`
on a `cmd` leaf), and the statement rules on `.basic` leaves. The arm's
prompt hash therefore differs from that of runs made before (harness,
`--k 500`: `4b45a9d33b12` at 45f09abc98, `5e08e2cf57ee` from 5bdb73cd74 on),
and the library sources the model reads changed with it; compare results
across the change with that in mind. The blockquote above is unchanged.
The same day, `AtomicMeets` was renamed `ExitPost` (the name the report
uses), which changes the hash once more: `b2bf45eaf07e` from that commit on.

Then the proof patterns below.

## Proof patterns (guidance, not lemmas)

1. **Open the goal.** `refine ⟨Gh, Γ, ⊥, ⊤, Pm, hΓ, hinit, fun σ₀ hentry hpre => ?_⟩`:
   a whole program has no environment (`⊥` rely, `⊤` guarantee). Without
   procedures take `RGTable.empty` and `Valid.empty`; `Gh := Unit` when no
   ghost is needed. `Pm σ₀` may fix the entry values (`σ₀.gv "x"`, the
   entry array) for the postcondition; `hinit` gives the ghost's start.
2. **Assertions as definitions**, each with one stability lemma, stated
   once (`theorem p_stable : Stable Rl P`): `rintro g σ g' γ' hp hrely`,
   then the rely's facts; `Stable.bot`, `Stable.const`, `Stable.and_of`,
   `Stable.of_inv`, `Stable.loc` (an assertion on locals only is stable
   under anything), `rg_stable`.
3. **Statements.** `rg_seq [M₁, …]` splits a sequence at the middle
   assertions (or `Triple.seq (M := …)`; `CMD (c₁ ;; c₂)` is `Cmd.toC`'s
   `.seq`, a basic statement's `CMD` its `.basic` leaf); `rg_step` applies the
   rule of the statement in the goal, premises in order, stability first;
   by hand `Triple.lassign hst fun g σ hp => ⟨_, rfl, g, .updLocal, ?_⟩`,
   `Triple.gassign`/`store` with the guarantee step `.of_gu ⟨…⟩` (or
   `.refl` when the shared state and ghost stay). Views: `rg_simp`,
   `rg_eval`; array reads in bounds `LHL.Lib.evalExpr_aread_of_lt`.
4. **Tests and loops.** `rg_if P₁ P₂`, `rg_while P₁` (the loop's invariant
   is the goal's precondition, stable); `Triple.ite`, `Triple.whileDo`
   (sequential code included); `ite_ghost`/`whileDo_ghost` for a ghost
   move at the test.
5. **Atomic blocks.** `Triple.atomic hP hR fun g σ hp => ?_` (`hR`: the body
   cannot return, `by simp [Cmd.mayRet, …]`), then
   `AtomicPost.of_wp (Γ := fun _ => Contract.unusable) (fun _ _ _ _ h => False.elim h) d`
   for a call-free body, `d` a `WpD` derivation into `ExitPost Gu Q R g σ`
   (`(.ok τ)`: `∃ g', Guar Gu g σ g' τ ∧ Q g' τ`); a body's loops by the WP
   calculus (`WpD.whileInv`, `WpD.seq_ok`, `okOnly`, `WpD.conseq`); small
   bodies by `AtomicPost.skip`, `.lassign`, `.gassign`, `.store`, `.seq`,
   `.ite`. `Triple.await` for `AWAIT`/`LOCK`.
6. **Parallel composition.** `Triple.par h₁ h₂ hQ₁ hQ₂ hR₁ hR₂ hG hP hPP hjoin`:
   each thread relies on what the other guarantees (`Act.bot_sup_le`,
   `Act.le_refl`, `Act.le_top`); a branch's return post is its post; the
   join reads the right branch's post on the parent's shared state.
   `Triple.par_bool` proves two threads running the same code once. A
   ghost (a pair of contributions, who holds a lock) makes the guarantees
   precise.
7. **Procedures and recursion.** A table `Γ p S := p = "q" ∧ ∃ lo hi A,
   S = spec lo hi A` gives a family of `BodySpec`s (rely, guarantee, pre on
   the callee's entry view, post per returned value); `Valid F Γ` proves
   each body against each of its specifications, assuming the whole table
   (recursion needs no induction). Calls: `Triple.call`/`Triple.lcall` with
   `CallOK.intro` or `CallOK.framed` (a frame the rely and the body's
   guarantee keep); `Triple.call_body` for a call proved at the site.
   Threads on disjoint array ranges: `Act.keepCells`, `Act.onlyCells`,
   `onlyCells_le_keepCells`, `Guar.store_onlyCells`.
8. **Glue.** `Triple.conseq`, `Triple.pre`, `Triple.post`, `Triple.exists_pre`
   (name a logical variable), `Triple.false_pre`, `Triple.frame`.

## Workspace examples

- `concurrency/LHLConc/Examples/RGWorked.lean`

## Checks

`concurrency/LHLConc/Tests/Scope.lean` (`lake build LHLConc.Tests.Scope`):
the closure of `LHLConc.Scope.RG`; the worked example imports only the
scope, reaches only its closure, and its own constants mention none of the
forbidden constants (the list is the one of `arms/conc-rg.json`, compared
by `runner/tests/test_gen_tasks.py`); negative test: the conc-opsem worked
example, read with this arm's list, is flagged (`BigStep`, `CSafe`,
`CStep`, `Reach`). The references pass `tools/check_refs.py --family
blogpost` (`lhl-check` and comparator).
