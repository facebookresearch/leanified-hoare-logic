# The LHLConc language: concurrent programs over LHL

The trusted definitions are `LHLConc/Syntax.lean` and
`LHLConc/Semantics.lean`; this document explains them, it does not replace
them. They sit on top of the release's sequential core, `LHL/Core.lean`
(`docs/LANGUAGE.md`), which they import and do not change: expressions,
commands, states, faults, `BigStep` and the procedure call discipline are
the release's.

Source: Leanified's concurrency layer, `LeanifiedHL/Lang/Conc/Syntax.lean`
and `Conc/Semantics.lean` (design `docs/concurrency/design.md`). The design
is ported; the text is not, because the two sequential languages differ.

## Summary

```text
bc ::= skip | x := e | g := e | a[e] := e | havoc x | havoc g      -- basic commands (BCmd)
     | assert b | assume b | return | return e | call p(ē) | x := call p(ē)
c  ::= bc | c ; c | if b then c else c | while b do c                 -- sequential (LHL's Cmd)
C  ::= bc                    -- a basic command, one step (CCmd.basic)
     | C ; C | if b then C else C | while b do C
     | C ∥ C                 -- two threads
     | ⟨c⟩                   -- atomic block (an LHL `Cmd`)
     | ⟨await b then c⟩      -- blocks while b is false
c.toC : CCmd                 -- the embedding of a sequential command
prog ::= ⟨ints, arrays, procs, locals, main : C⟩
CSpec ::= ⟨pre : State → Prop, post : State → State → Prop⟩

r ::= src C | seq r C | ret mv | frame dst ℓ r | par ℓ₁ r₁ ℓ₂ r₂      (runtime terms, Rt)
CStep F r σ res        res ::= next r' σ' | fault k
Reach F r σ o          o ::= ok σ' | error k
CSafe F r σ Q := ∀ o, Reach F r σ o → ∃ σ', o = ok σ' ∧ Q σ'
CHolds s P := ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → CSafe P.table (src P.main) σ₀ (s.post σ₀)
```

## C1. Commands: basic commands, concurrent control

`BCmd`, the basic commands, are the constructors of `LHL.Cmd` other than
`seq`, `ite` and `whileDo`, under the same names and with the same
arguments (`skip`, `lassign`, `gassign`, `store`, `havocL`, `havocG`,
`assert`, `assume`, `ret`, `retv`, `call`, `lcall`; `BCmd.toCmd` maps each
to its `Cmd`). `CCmd` has them as leaves (`basic bc`), its own sequence,
conditional and loop, and adds parallel composition, atomic blocks and
`await`. The compound commands are `CCmd`'s because a lock is taken inside
a loop, and a `Cmd` cannot hold an `await` or a `∥`; the bodies of atomic
blocks and `await` are sequential `Cmd`s, run by `BigStep` (C4).

A sequential command is a concurrent one through the embedding
`Cmd.toC : Cmd → CCmd`, which maps `seq`, `ite`, `whileDo` to `CCmd`'s and
every other constructor to the `basic` leaf of the same name; `CMD c` and
the coercion `Cmd → CCmd` of `LHLConc/Notation.lean` are `c.toC`. So a
sequential program has one representation (`x := 1; y := 2` is
`seq (basic (x := 1)) (basic (y := 2))`), and every leaf is a single
statement with its step rules: a leaf without one, which would wait
forever and make every specification of it hold vacuously, cannot be
written. A procedure body is a
`Cmd`, run as `proc.body.toC`, so a procedure contains no `∥` and no
`await`; it may contain calls, including recursive ones.

Leanified's `CCom` has three more constructs, left out here because neither
program of this library uses them: procedures whose bodies are concurrent
commands (`CCom.call`, the `cprocs` table), `exit` (end the whole program),
and C's `abort()` as a separate outcome (`stop`; the release has
`assume false` for it, C3). Adding `CCom` procedures would need a second
frame kind in `Rt`; adding `exit` a third `StepRes` (Leanified's
`StepRes.exit`).

## C2. State: shared globals, thread-local locals

A thread runs on a release `State` `⟨glob, loc⟩`. `glob` (global scalars
and arrays) is shared by all threads; `loc` (locals) is the thread's own.
The release's syntax says which store each name targets (`lvar`/`gvar`,
`L1` in `docs/LANGUAGE.md`), so no list of shared names is needed (Leanified
merges a thread store with the shared state through a list `G` of shared
integers; that disappears).

- `main` starts on an entry state (C6) with every local `0`.
  `CProgram.locals` declares the names it uses (for well-formedness only).
- `C₁ ∥ C₂`: each branch starts with a copy of the parent's current
  locals. While the branches run, the `par` node keeps each one's locals
  (`Rt.par ℓ₁ r₁ ℓ₂ r₂`); a branch's step is computed on the view
  `⟨glob, ℓᵢ⟩`; its new `glob` becomes the parent's and its new locals stay
  in the node (`StepRes.inPar`).
- **Join**: when both branches have finished, the parent goes on with the
  shared state and the **left** branch's locals, the left branch being the
  parent's own continuation; the right branch's locals are dropped.
  Leanified does the same. A rely-guarantee `par` rule then reads: the
  parent's post is the left branch's post, plus what the right branch's
  post says about the shared state.
- A procedure called from a thread runs on `calleeEntry glob proc args`
  (the shared state, fresh locals with the parameters bound), as in
  `BigStep`. The caller's locals wait in a `frame` node of the calling
  thread's term; so two threads can run one procedure at the same time,
  each on its own frames, and a procedure may call itself.

## C3. Steps

`CStep F r σ res`: the thread term `r`, whose view is `σ`, takes one step
to `res`, with `F` the program's procedure table. A step is:

- one basic command (of the thread, or of a procedure body it runs), as
  `BigStep` runs it: an assignment, a store, a `havoc` (any value), an
  `assert`, an `assume`, a `ret`/`retv`, a call entry;
- one guard of an `if`/`while` (`ite_*`, `while_*`; `while b do C`
  with `b` true becomes `seq (src C) (whileDo b C)`), one unfolding of a
  sequence (`seq`: `seq C₁ C₂` becomes `seq (src C₁) C₂`);
- a fork (`par`) or a join (`parDone`);
- a whole atomic block, by `BigStep` (C4);
- a call exit: `frameDone` (the callee fell off its end) or `frameRet`
  (it returned), through `returnTo`.

An expression evaluates in one step, however many shared locations it
reads: the granularity of a program is the granularity of its statements.
The ported programs read one shared location per statement, as
Leanified's translator splits them.

A step ends in a new term and view (`next`), or in a fault (`fault k`, a
release `Fault`), which ends the whole program whichever thread took it.

Terms with no step:

- a finished thread: `src (basic skip)` (fell off the end) or `ret mv`
  (returned);
- in the current view: `assume b` and `⟨await b then c⟩` with `b` false,
  and an atomic block or `await` body with no terminating execution (C4).

A thread with no step in the current view waits: once other threads have
changed the shared state it may have one. **So `assume b` is
`await b then skip`.** When `b` reads only the thread's locals (the usual
use: `havoc x; assume P(x)`), nobody else can change it, the thread is
stuck for good, and no execution through it ends: that is `BigStep`'s
discard. When `b` reads shared state, the thread waits for it. Leanified
has no `assume`; its `stop` (C's `abort()`) ends the program at once with
no outcome. Waiting has more executions than discarding at once (each
discarding execution's prefixes are still there, plus the ones where the
thread goes on later), so `CHolds` here implies `CHolds` with discarding.

**Returns.** `ret` steps to `ret none`, `retv e` to `ret (some v)` (or a
fault if `e` faults). A `ret mv` skips the rest of the sequence it is in
(`seqRet`) out to the enclosing `frame`, which returns `mv` to the caller
(`returnTo`, with the release's `call_ok`, `lcall_ok` and `lcall_noval`
rules: `x := call p(…)` of a callee that returned no value faults
`noReturnValue`). Outside any frame, `ret mv` ends the thread: the branch of
the innermost `par` (the value dropped), or `main`, which ends the
program.

**Calls.** `call`/`lcall` evaluate the arguments (a fault is the call's),
look the name up in `F` (`undefinedProcedure` if absent), and step to
`frame dst σ.loc (src proc.body.toC)` on `calleeEntry σ.glob proc vs`.
Entry and exit are steps of their own, so an argument by induction on the
number of steps (a step-indexed safety, as a rely-guarantee triple for
recursive procedures needs) sees each call as a step down into the body
and a step back.

## C4. Atomic blocks and `await`

`⟨c⟩` runs `c` from the current view by `BigStep F c σ o`, in one step:
`o = ok (ok σ')` steps to `skip` on `σ'`, `o = ok (ret mv σ')` to `ret mv`
(the thread returns), `o = error k` faults (`StepRes.ofBigStep`). Calls
inside an atomic block run inside that step. `⟨await b then c⟩` is the same
step, taken only when `b` evaluates to true in the current view (a fault in
`b` is a fault); while `b` is false there is no step.

**An atomic block with no terminating execution from the current view has
no step in it**, as an `await` whose guard is false: the thread waits, and
the block may run later from another view (an atomic
`while x = 0 do skip`, with `x` shared, runs once another thread sets `x`).
Leanified instead aborts the whole program (`AtomicRes.abort`, no outcome).
Every Leanified execution with an outcome never aborts, so it is an
execution here too: `CHolds` here implies the Leanified reading. Waiting
keeps `StepRes` to two cases (`next`, `fault`). When `BigStep` has both
terminating and divergent executions of `c`, the step has exactly the
terminating ones, as `Safe` ignores divergence.

`LOCK m` (`LHLConc/Notation.lean`) is `⟨await m = 0 then m := 1⟩`, on a
global `m`; `UNLOCK m` is `m := 0`.

## C5. Executions and safety

`Reach F r σ o`: some execution of `r` from `σ` ends with `o`: steps
(`Reach.step`) to a finished term, the outcome its state (`Reach.done`), or
steps to a fault (`Reach.fault`). A `par` node is finished only after its
join step. An execution that diverges, or stops with an unfinished thread
(a deadlock, a false `assume`, an atomic block with no terminating
execution), has no outcome: it owes nothing,
as a divergent or `assume`-discarded run under `BigStep` owes nothing.
`CSafe F r σ Q`: no execution faults, and every ending one ends in a state
satisfying `Q`.

The outcome is a state, not an `Exit`: a concurrent program has no return
value (a `retv` at the top of `main` ends it, the value dropped).

## C6. Programs and specifications

```lean
structure CProgram where
  ints : List GVar; arrays : List (GAVar × Expr); procs : List (PName × Proc)
  locals : List Var; main : CCmd
structure CSpec where pre : Assn; post : State → State → Prop
```

`CProgram.IsEntryState` is the release's `IsEntryState`, stated for
`CProgram`: locals `0`, global scalars arbitrary, each declared array with
arbitrary contents and the length its size expression gives (`0` if it
faults or is negative). `CHolds s P`: from every entry state the
precondition admits, no interleaving of `main` faults, and every
interleaving that ends (every thread finished) ends in a state the
postcondition relates to the entry state. It is the release's `Holds` over
every interleaving; on a sequential `main` the two agree (C7).

## C7. Checks of the definitions

- **Adequacy** (`LHLConc/Adequacy.lean`). `bigStep_iff_ends`: for every
  `Cmd`, procedure table and state, `BigStep F c σ o` holds exactly when the
  statement-by-statement execution of `src c.toC` reaches `skip` on the
  same state (`o = ok (ok σ')`), `ret mv` (`o = ok (ret mv σ')`), or a
  fault `k` (`o = error k`). Calls, frames, return values and faults are
  all inside the check. `csafe_cmd_iff`: `CSafe F (src c.toC) σ Q ↔
  Safe F c σ (fun e => Q e.state)`.
- **The former leaf** (`LHLConc/Tests/Migration.lean`). Up to release
  commit 45f09abc98, `CCmd` had a leaf `cmd c` holding any `Cmd`, with a
  second copy of the rules for `;`, `if`, `while`. Translating `cmd c` to
  `c.toC` is a lockstep bisimulation between that semantics (copied there)
  and this one, so `CHolds` and the rely-guarantee `ProgramProvable` of the
  old benchmark programs (`gcCoarse`, `gcFine`, the quicksort) are those of
  the current ones (`Bench.*_cholds_iff`, `Bench.*_provable_iff`).
- **Examples** (`LHLConc/Examples/`), each a statement about the semantics:
  two atomic increments always add two (`AtomicCounter`); two
  read-then-write increments under a lock always add two (`LockedCounter`,
  an invariant over both threads' eleven control points); the same without
  the lock loses an update (`RacyCounter`, refuted by an explicit run);
  two threads in one recursive procedure at once, one's frame pending
  while the other's nested frames come and go (`Calls`).

## C8. Well-formedness (not trusted)

`WfCProgram` (`LHLConc/Wf.lean`), as the release's `WfProgram`: global,
array, procedure and `main`-local names duplicate-free; array sizes total
expressions over the global scalars; every procedure `WfProc`; `main` in
the scope of `locals`, its basic commands (`BCmd.toCmd`) and atomic bodies
checked by the release's `WfCmd`, guards by `WfBExpr`; on an embedded
`c.toC` it is `WfCmd` of `c` (`WfCCmd.toC_iff`). `checkCProgram` decides it, proved correct
(`checkCProgram_correct`), so `by decide` proves `WfCProgram P` for a
concrete `P`. The semantics does not depend on it.
