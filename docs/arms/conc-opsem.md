# The conc-opsem arm

The model proves `LHL.Conc.CHolds spec program` for a concurrent program
of `LHLConc` (`concurrency/LANGUAGE.md`) **from the definitions** of the
trusted concurrent base, with no lemma library about the semantics: the
concurrent counterpart of the opsem arm, and like it the baseline without
help (`docs/PROTOCOL.md` §10, decision 13). Scope module:
`concurrency/LHLConc/Scope/Opsem.lean`; configuration: `arms/conc-opsem.json`
(no forbidden constants); worked example given to the agent:
`concurrency/LHLConc/Examples/Worked.lean`; scope check:
`concurrency/LHLConc/Tests/Scope.lean`. Family: `blogpost` (`_ok` alone).

## Definition

**In scope** (`import LHLConc.Scope.Opsem`). The import closure is exactly
these modules (plus `Init`):

| Module | What it gives | Theorems |
|---|---|---|
| `LHLConc.Syntax` (trusted) | `BCmd` (basic commands), `CCmd` (`basic` leaves, `seq`/`ite`/`whileDo`, `par`, `atomic`, `await`), the embedding `Cmd.toC` of sequential code, `CProgram`, `CSpec` | none |
| `LHLConc.Semantics` (trusted) | runtime terms `Rt`, the step relation `CStep`, `Reach`, `CSafe`, `CProgram.IsEntryState`, `CHolds` | none |
| `LHLConc.Notation` | `CMD` (`Cmd.toC`), `;;;`, `∥`, `CIF`, `CWHEN`, `CWHILE`, `ATOMIC`, `AWAIT`, `LOCK`, `UNLOCK` | none |
| the opsem scope `LHL.Opsem.Scope` | `LHL.Core` (`evalExpr`, `BigStep`, which runs an atomic block), `LHL.Notation`, `LHL.Interp.Sound`, `LHL.Lib.Data` | as in `docs/arms/opsem.md` |
| the task's program module (`LHLConc/Bench/*.lean`) | the program and its spec; definitions only | none |

**Out of scope, by construction.** `LHLConc.Lemmas` (multi-step closure,
inversions such as `CStep.par_inv`, `CSafe.of_invariant`),
`LHLConc.Adequacy`, the rely-guarantee library `LHLConc.RG`, `LHL.Lib.Eval`
and every method of the sequential library. Helper lemmas are written
between the task markers.

## What the model is told (draft `ARM_BLOCK`)

> The program is concurrent: `LHLConc.Syntax` extends the sequential
> language with `par` (`∥`), atomic blocks and `await`, and
> `LHLConc.Semantics` defines its interleaving semantics (`CStep`, one
> step of one thread; `Reach`, the outcomes of complete executions;
> `CSafe`; `CHolds`). Your build has these definitions, their notation
> (`LHLConc.Notation`), the sequential language (`LHL.Core`: `evalExpr`,
> `BigStep`, which runs an atomic block in one step), its notation, an
> interpreter, and data lemmas about lists, integers, `upd` and the
> operators' values (`LHL.Lib.Data`, namespace `LHL.Lib`). No lemma about
> the semantics is provided: prove the theorem from these definitions,
> and put every helper lemma you need between the markers.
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

## Proof patterns (none, decision 13)

## Workspace examples

The agent's workspace also holds this file (`runner/lhlrun/prompts.py`,
`arm_examples`): a loop-free program (two atomic increments in parallel)
proved from the definitions alone. It imports only the scope, and its
program is not a benchmark task.

- `concurrency/LHLConc/Examples/Worked.lean`

## Checks

`concurrency/LHLConc/Tests/Scope.lean` (`lake build LHLConc.Tests.Scope`):
the closure of `LHLConc.Scope.Opsem` (above), no theorem written in its
concurrent modules, and the worked example importing only the scope and
reaching only its closure.
