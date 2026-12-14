# LHLConc: concurrent programs over LHL

A separate Lean library, `LHLConc` (`lakefile.toml`, `srcDir =
"concurrency"`), for shared-memory concurrent programs over the release's
sequential language. It imports `LHL.*` and changes nothing in it; it is
not imported by `LHL.lean` and not a default target, so `lake build LHL` is
unaffected. Build it with `lake build LHLConc`.

Ported from Leanified's concurrency layer (`LeanifiedHL/Lang/Conc.lean` and
`Conc/*`, design in its `docs/concurrency/design.md`): the design and the
reasoning, not the text, since the sequential languages differ.

The language and its semantics: [`LANGUAGE.md`](LANGUAGE.md).

## Map

| Module | Trusted | Contents |
|---|---|---|
| `LHLConc/Syntax.lean` | yes | `BCmd` (the basic commands: `LHL.Cmd`'s constructors but `seq`/`ite`/`whileDo`), `CCmd` (`basic` leaves, `seq`/`ite`/`whileDo`, `par`, `atomic`, `await`), the embedding `Cmd.toC`, `CProgram`, `CSpec` |
| `LHLConc/Semantics.lean` | yes | runtime terms `Rt`, the step relation `CStep` (interleaving, per-thread call frames), `Reach`, `CSafe`, `CProgram.IsEntryState`, `CHolds` |
| `LHLConc/Lemmas.lean` | no | `Steps` (multi-step closure) and its lifting through sequence, frame and both `par` branches; inversions (`CStep.seq_inv`, `frame_inv`, `par_inv`, `StepRes.*_eq_*`); `Reach.iff_steps`; `CSafe.of_invariant` |
| `LHLConc/Refute.lean` | no | refuting `CHolds` by one complete execution (`not_cholds_of_fault`, `not_cholds_of_post`), from the kernel-reducible entry state `mkCEntry` (`LHL.Interp.entryOf`, `isEntryState_mkCEntry`) |
| `LHLConc/Adequacy.lean` | no | `bigStep_iff_ends` (on every `Cmd` `c`, the steps of `c.toC` reach exactly `BigStep`'s outcomes) and `csafe_cmd_iff` |
| `LHLConc/Notation.lean` | no | `CMD` and the `Cmd → CCmd` coercion (both `Cmd.toC`), `;;;`, `∥`, `CIF`, `CWHEN`, `CWHILE`, `ATOMIC`, `AWAIT`, `LOCK`, `UNLOCK`, `cblock` |
| `LHLConc/Wf.lean`, `LHLConc/WfCheck.lean` | no | `WfCProgram` (relational, over the release's `WfCmd`/`WfProc`) and `checkCProgram`, proved to decide it: `by decide` |
| `LHLConc/Examples/` | no | smoke tests of the definitions (below) |
| `LHLConc/RG.lean`, `LHLConc/RG/` | no | the rely-guarantee logic: the triple on the semantics, its rules as theorems, recursive procedures by contract tables, the closed-system theorem `Triple.cholds`; smoke tests `RG/Tests.lean`, `RG/TestRec.lean` ([`RG.md`](RG.md)) |
| `LHLConc/Bench/ParallelQuickSort.lean`, `Bench/OnTheFlyGC.lean` | no | the benchmark vocabulary of the tasks: the programs and specifications of the quicksort and of `gcCoarse`/`gcFine`, definitions only (no theorem, as a task's program module must be) |
| `LHLConc/Scope/Opsem.lean`, `Scope/RG.lean` | no | the scope modules of the arms `conc-opsem` and `conc-rg` (below) |
| `LHLConc/RG/Program.lean` | no | `ProgramProvable` (a rely-guarantee derivation exists: the premises of `Triple.cholds`), `programProvable_cholds`, `AtomicPost.of_wp` |
| `LHLConc/Examples/Worked.lean`, `RGWorked.lean` | no | the arms' worked examples (two atomic increments), from each scope alone |
| `LHLConc/Tests/Scope.lean` | no | the arms' closures, their worked examples, the conc-rg forbidden constants |
| `LHLConc/Tests/Migration.lean` | no | the former syntax with a `cmd` leaf (any sequential `Cmd`) and its semantics, copied from release commit 45f09abc98, and the translation `cmd c ↦ c.toC`, a lockstep bisimulation: `CHolds` and `ProgramProvable` of each old benchmark program equal those of the current one (`Bench.*_cholds_iff`, `Bench.*_provable_iff`) |
| `LHLConc/Tests/Refute.lean` | no | the refutation helpers of `LHL/Interp/Entry.lean` and `Refute.lean` on small programs, and their axioms |
| `LHLConc/Programs/ParallelQuickSort.lean` | no | facts about the recursive parallel quicksort (its definitions are in `Bench/`) |
| `LHLConc/Programs/ParallelQuickSortRG.lean`, `ParallelQuickSortRG/` | no | its rely-guarantee proof, `parallelQuickSort_holds : CHolds spec program` ([`ParallelQuickSort.md`](LHLConc/Programs/ParallelQuickSort.md)) |
| `LHLConc/Programs/OnTheFlyGC.lean` | no | Dijkstra et al.'s on-the-fly garbage collector: the two unsafe variants and the well-formedness theorems (`gcCoarse`, `gcFine` and the specification are in `Bench/`) |
| `LHLConc/Programs/OnTheFlyGC/` | no | the collector's rely-guarantee safety proofs: `CoarseRG.gcCoarse_holds`, `FineRG.gcFine_holds` ([`OnTheFlyGC.md`](LHLConc/Programs/OnTheFlyGC.md)) |

The trusted base for concurrent programs is `Syntax.lean` and
`Semantics.lean`, definitions only, on top of `LHL/Core.lean`. Every
theorem uses the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`); no `sorry`, `native_decide` or new `axiom`.

## Scope

What the language has, and why:

- **Basic commands are the leaves**, one step each, interleaved with the
  other threads; expressions evaluate in one step. Sequential code is
  `c.toC` (`;`, `if`, `while` are the concurrent ones), so it has one
  representation and one set of rules (`LANGUAGE.md`, C1).
- **Calls** to the program's sequential procedures (`procs`, release
  `Proc`s), themselves basic commands, run the body `proc.body.toC`
  statement by statement under a frame in the
  calling thread's term, with the release's call discipline (fresh callee
  locals, `ret`/`retv`, the value stored by `x := call p(…)`,
  `noReturnValue`). Two threads can run one procedure at once, and
  procedures may be recursive: the recursive parallel quicksort needs both.
  Call entry and exit are steps of their own, so a step-indexed argument
  (the rely-guarantee rule for recursive procedures, contracts assumed
  while their bodies are proved) counts them.
- **`par`, atomic blocks, `await`**: both programs fork in `main`; the
  collector and mutator use atomic blocks (with loops inside: `reachCode`);
  `await` gives locks (`LOCK`).
- **Shared state** is the release's globals and arrays, **thread-local
  state** its locals: `par` gives each branch a copy of the parent's
  locals; at the join the parent goes on with the left branch's.

What was omitted from Leanified's layer, and why:

- **`CCom` procedures** (procedures that may synchronise, `CCom.call`,
  `cprocs`): neither program calls one. The quicksort's procedures are
  sequential; the collector's reachability computation is inline code in
  atomic blocks.
- **`exit`** (end the whole program from any thread): unused.
- **`stop`/abort as an outcome**: the release has `assume false` for it.
  A false `assume` (and an atomic block with no terminating execution)
  waits rather than aborting (`LANGUAGE.md`, C3–C4); this has more
  executions, so `CHolds` here implies the aborting reading.
- **The executable model and the counterexample search** (`Exec*`,
  `Cex*`), control points (`Control*`), semaphores: out of scope.
  Refutations are explicit `Reach` derivations.

## Smoke tests (`LHLConc/Examples/`)

| Module | Statement | Result |
|---|---|---|
| `AtomicCounter.lean` | `⟨x := x + 1⟩ ∥ ⟨x := x + 1⟩` adds two | proved (`atomicInc_holds`), invariant over configurations |
| `LockedCounter.lean` | `lock m; t := x; x := t + 1; unlock m`, twice in parallel, adds two | proved (`lockedInc_holds`): mutual exclusion and the pending read, over both threads' eleven control points |
| `RacyCounter.lean` | the same without the lock | refuted (`racyInc_not_holds`): an explicit interleaving loses an update |
| `Calls.lean` | two threads in the recursive `count` at once | `interleaved_run`: one thread's frame stays pending while the other's two nested frames come and go; each result lands in its own thread's `r` |

## Programs (`LHLConc/Programs/`)

Each program file holds the program, its specification and its
well-formedness; proofs, by the rely-guarantee library, sit in modules
of their own.

- **Parallel quicksort, recursive** (Leanified
  `Conc/Examples/Classics/ParallelQuickSort/ParallelQuickSort.lean`):
  `partition(lo, hi)` returns the pivot's place (`retv`), `quicksort(lo, hi)`
  calls it and itself twice; `main` partitions, then runs
  `quicksort(0, p - 1) ∥ quicksort(p + 1, n - 1)`. Two procedures rather
  than the release's one-procedure `quickSortRec` shape, so that the
  partition's contract is proved once and used by `main` and by
  `quicksort`, and the recursive body is three calls under a guard. The
  specification is `quickSortRec`'s (`post_iff_quickSortRec`).
  Proved in rely-guarantee (`ParallelQuickSortRG.lean`,
  `parallelQuickSort_holds`): one contract family per procedure, indexed
  by its range, the recursion by the table's rule; the proof is
  described in [`ParallelQuickSort.md`](LHLConc/Programs/ParallelQuickSort.md).
- **On-the-fly GC** (Leanified `Conc/Examples/Classics/OnTheFlyGC/Common.lean`,
  after Dijkstra, Lamport, Martin, Scholten and Steffens, CACM 21(11),
  1978): `gcCoarse` (§5), `gcFine` (§6), and the unsafe `gcSW` (Stenning
  and Woodger) and `gcNoShade`; safety (no fault) from graphs with edges
  in range and no black node. No procedures. Both correct programs are
  proved safe in rely-guarantee (`OnTheFlyGC/`, proof description in
  [`OnTheFlyGC.md`](LHLConc/Programs/OnTheFlyGC.md)); the unsafe variants
  are not refuted here (no counterexample search in this port).

| Theorem | Statement | Result |
|---|---|---|
| `CoarseRG.gcCoarse_holds` | `CHolds spec gcCoarse` | proved |
| `FineRG.gcFine_holds` | `CHolds spec gcFine` | proved |

## Tasks: the blogpost family

The task family `blogpost` (`tasks/gen_tasks.py --family blogpost`,
`docs/RUNNING.md`, "A blogpost sweep") poses `parallelQuickSort`,
`gcCoarse` and `gcFine` (program modules `LHLConc/Bench/*.lean`), `_ok`
alone, in two arms of their own (`arms/conc-*.json`):

- **`conc-opsem`** (`docs/arms/conc-opsem.md`): `LHL.Conc.CHolds spec
  program` from the definitions; scope `LHLConc.Scope.Opsem`, the
  concurrent trusted base and notation over the sequential opsem scope,
  with no `Lemmas`, `Adequacy` or `RG`; no forbidden constant (the
  baseline without help, as the sequential opsem arm).
- **`conc-rg`** (`docs/arms/conc-rg.md`): `LHL.Conc.RG.ProgramProvable
  spec program`; scope `LHLConc.Scope.RG`, the rely-guarantee library
  with the WP calculus and its soundness for atomic bodies; a proof of
  `_ok` may not mention `CStep`, `Reach`, `CSafe`, `SafeN`, `StepSafe`,
  `ValidN`, `BigStep`, `Safe` or `ExactContracts`.

Their references are the proofs above, inlined into one region each
(`refs/blogpost/conc-rg/`); the family also poses the textbook's
`quickSortRec` in opsem and vcgen.
