# The opsem arm

The model proves `Holds`/`ProcHolds` **from the definitions** of the trusted
core, with no lemma library about the semantics. It does get the shared data
lemmas (`LHL.Lib.Data`), which are about lists, integers, `upd` and the
values of the operators, never about `evalExpr`, `BigStep` or `Safe`. Reference proofs:
`LHL/Opsem/Examples*.lean`; worked example given to the agent:
`LHL/Opsem/Worked.lean` (section "Workspace examples"); scope check:
`LHL/Tests/OpsemScope.lean`.

## Definition

**In scope** (`import LHL.Opsem.Scope`; `arms/opsem.json`, with no forbidden
constants). The import closure is exactly these modules (plus `Init`):

| Module | What it gives | Theorems |
|---|---|---|
| `LHL.Core` (trusted) | syntax, `evalExpr`, `BigStep` and its 39 constructors, `Safe`, `IsEntryState`, `Holds`, `ProcHolds`, `Contract.returning/void` | none written in the source; only what the compiler generates (`injEq`, `sizeOf_spec`, ...) |
| `LHL.Notation` | `"x" ::= e`, `WHILE`, `CALL`, `BV.*`, `σ.lv`, ... | 7 `rfl` lemmas that unfold the arithmetic notation (`Expr.add_def`, ...) |
| `LHL.Interp.Sound` | the reference interpreter `run`, `runRefutes`, the refutation lemmas | 12: `run_sound`, `run?_sound`, `not_holds_of_{bigStep,run}_{error,post}`, `not_holds_of_runRefutes`, and the five `not_procHolds_of_*` twins |
| `LHL.Lib.Data` | pure data lemmas, shared by every arm (`docs/METHODS.md`, "Shared library"): `List Int` arrays in the normal form `l[i]?.getD 0` (`getD_set*`, `sum_set`, `sum_take_succ`, `swap_perm`, ...), `Int` index arithmetic (`toNat_add_one`, ...), `upd` (`upd_same`, `upd_other`, ...), the `Int` value of every integer and bit-vector operator, comparison and cast (`bvBinop_add`, `bvCmp_slt`, `val_ofVal`, ...) | 109, none mentioning the semantics (`evalExpr`, `evalBExpr`, `evalArgs`, `BigStep`, `Safe`, `IsEntryState`, `Holds`, `ProcHolds`, `calleeEntry`, `assignParams`; checked) |
| the task's program module | the program and its spec (it imports only `Core` + `Notation`, like `LHL.Examples.Programs`) | none |

**Out of scope, by construction.** Nothing is excluded by name: what the arm
must not see sits in modules outside the closure.

- `LHL.Interp.Complete`: `run_complete`, `bigStep_iff_run`. These consume a
  derivation, and `simp [run]` then executes it symbolically, which hands
  over inversion for every command at once. `uses_completeness` in the test
  file proves a `Holds` that way, with no inversion at all.
- `LHL.Interp.Fast` and `LHL.Interp.Program`: the fast interpreter, its
  equivalence with `run` (`fevalExpr_eq`, `frun_toRes`, `frun_complete`),
  the evaluation lemma `evalExpr_readsNoArray`, concrete entry states, and
  the `not_*_of_exec*` lemmas. The fast interpreter computes only in compiled
  code (`native_decide` is banned), so the arm loses nothing there.
- `LHL.Lib.Eval`: the evaluation equations, the short-circuit lemmas, the
  call and entry-state lemmas. They are a lemma library about evaluation,
  which is what this arm proves by hand.
- `LHL.Wf`, `LHL.WfCheck`, `LHL.Examples.SafeRules`, the logic layers.

Helper lemmas are written between the task markers.

**Why the arm keeps `LHL.Interp.Sound`.** In `Holds`, `BigStep` and
`IsEntryState` occur only as hypotheses (`Safe F c σ Q := ∀ o, BigStep F c σ o
→ ...`). Every theorem of `LHL.Interp.Sound` concludes `BigStep …`,
`¬ Holds …` or `¬ ProcHolds …` (the test checks this), so it builds
executions. A proof of `Holds` never has to build one: it inverts the ones it
is given. So these lemmas can only refute. Without them a refutation is a
derivation built by hand from the constructors. That is fine for a short run
(`divProg_not_holds`, 5 lines); for a bug that shows after many iterations,
common in SV-COMP, it summarises the loop by induction instead of running it.

**Refutations** (not in the prompt, decision 12). `not_holds_of_runRefutes (n := fuel) (hs := havocs)
(σ₀ := entry) (bad := ...) rfl hentry hpre hbad (by decide)`: the kernel
runs `run`. `ProcHolds` works the same way with
`not_procHolds_of_runRefutes`. The entry state is proved by hand:
`⟨_, _, rfl, fun _ => rfl⟩` when there are no arrays, a case split on the
array name otherwise (`arrayMaxBuggy_not_holds`). `isEntryState_entryState`
is out of scope because it rests on `evalExpr_readsNoArray`.

## What the model is told (draft `ARM_BLOCK`)

> Your build has the language (`LHL.Core`: `evalExpr`, `BigStep`, `Safe`,
> `Holds`, `ProcHolds`), its notation, an interpreter, and data lemmas about
> lists, integers, `upd` and the operators' values (`LHL.Lib.Data`,
> namespace `LHL.Lib`). No lemma about the semantics is provided: prove the theorem from these definitions, and put
> every helper lemma you need between the markers. If you need to execute a program, the
> interpreter `run` (`LHL.Interp.Sound`) is available.

No proof patterns follow (`docs/PROTOCOL.md` §7): opsem is the baseline
without help. It names no proof rule and suggests no proof shape.

## Proof patterns (none, decision 13)

## Workspace examples

The agent's workspace also holds this file (`runner/lhlrun/prompts.py`,
`arm_examples`): a loop-free program (a conditional and a sequence) proved
from the definitions alone, so that it suggests no proof shape for loops
(decision 13). It uses no lemma beyond
the scope, and its program is not a benchmark task.

- `LHL/Opsem/Worked.lean`

## Cost of having no lemma library (measured)

Each `LHL/Opsem/Examples*.lean` proves the same theorems as
`LHL/Examples/Proofs.lean`, which uses `LHL/Examples/SafeRules.lean` (one
`safe_*` rule per command). sloc counts non-blank, non-comment lines, without
imports or namespaces. Time is `lake env lean` elaboration, best of 3, with
the import time (0.38 s) subtracted.

| Example | with SafeRules: proof | + rules used | opsem (no rules) | opsem / proof | opsem / (proof + rules) | time with rules | time opsem |
|---|---|---|---|---|---|---|---|
| straight-line: `svSafe`, `counter`, `vacuous` | 18 | 10 rules, 68 | 77 | 4.3× | 0.9× | 0.28 s | 0.41 s |
| loop: `arrayMax` | 62 | 7, 74 | 126 | 2.0× | 0.9× | 0.47 s | 0.46 s |
| recursion: `fact` (`ProcHolds`) + `main` | 35 | 8, 66 | 101 | 2.9× | 1.0× | 0.35 s | 0.39 s |
| `ProcHolds`: `clamp` + `main` by contract | 33 | 8, 66 | 76 | 2.3× | 0.8× | 0.49 s | 0.31 s |
| arrays + bit-vectors: `write32`, `bytesProg` | 105 | 9, 87 | 176 | 1.7× | 0.9× | 0.53 s | 0.68 s |
| refutations: `svBug`, `arrayMaxBuggy` (interpreter), `divProg`, `noValProg` (by hand) | 44 | 0 | 29 | 0.7× | 0.7× | 0.29 s | 0.07 s |

A proof without the library is 1.7–4.3× longer than the same proof with it,
and about as long as the proof plus the rules it uses. The model rewrites the
inversions it needs, specialised to the program. Elaboration time is under a
second either way. Building all six files with `lake` takes 1.8 s.
Refutations get shorter with the interpreter, since `decide` replaces the
hand-built derivation.

## Checks

`LHL/Tests/OpsemScope.lean` (`lake build LHL.Tests.OpsemScope`, 6 s) checks
modules, not names. Every check is a `#guard_msgs`:

- the import closure of `LHL.Opsem.Scope` is `Core`, `Notation`,
  `Interp.Sound`, `Lib.Data`, `Opsem.Scope` (and `Init`); the closure of `LHL.Examples.Programs` is `Core`,
  `Notation`, `Examples.Programs`;
- the theorems written in the source of those modules: none in `Core`,
  `Opsem.Scope` or `Programs`; the 7 `Expr.*_def` in `Notation`; the 12 refutation
  theorems in `Interp.Sound`; in `Lib.Data`, 109 theorems, none of whose
  statement or proof mentions the semantics;
- polarity: all 12 theorems of `Interp.Sound` conclude `BigStep`, `¬ Holds`
  or `¬ ProcHolds`;
- a layer check on the 16 reference theorems. It follows every constant
  their proof terms reach, through the helpers in their own file. Every `LHL`
  constant it meets outside the file comes from a closure module (equation
  lemmas count as their definition's module). Each reference file's imports
  also stay inside the closure;
- negative tests: a proof through `SafeRules.safe_skip` and one through
  `bigStep_iff_run` are both flagged.
