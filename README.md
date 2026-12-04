# LHL

A small imperative language with a formal semantics in Lean 4, four proof
methods (operational semantics, Hoare logic, weakest preconditions, a
verification-condition generator), an evaluation protocol for LLM provers,
and benchmarks.

## The language

Design and rationale: `docs/LANGUAGE.md`.

| File | Trusted | Content |
|---|---|---|
| `LHL/Core.lean` | **yes** | syntax, states, evaluation, big-step semantics with faults, `Spec`/`Holds`, `Contract`/`ProcHolds`; definitions only |
| `LHL/Wf.lean` | no | relational well-formedness `WfProgram` (hygiene for benchmarks; the semantics does not depend on it) |
| `LHL/Notation.lean` | no | surface notation (`"x" ::= e`, `WHILE`, `CALL`, `BV.*`, …) |
| `LHL/WfCheck.lean` | no | `checkProgram`, proved `checkProgram p = true ↔ WfProgram p`; `WfProgram p` by `decide` |
| `LHL/Examples/` | no | 12 example programs with specs (and 5 the checker rejects); proofs and disproofs of `Holds` and `ProcHolds` on the semantics |

In one paragraph: every value is an integer; locals (`Var`), global scalars
(`GVar`) and global arrays (`GAVar`) are distinct types; the state is
`⟨glob, loc⟩` and a call runs the callee on a fresh `loc` over the caller's
`glob`. Bit-vector operations carry their width and compute through `BitVec`
(wrap-around; division by zero faults). Boolean `&&`/`||` short-circuit.
Faults (division by zero, out-of-bounds read/write, failed assertion, use of
a missing return value) are outcomes of the big-step relation; `assume false`
has no outcome. Procedures leave by `ret` or `retv e`; `x := call p(args)`
takes the value. `Holds spec prog`: `main` exists, and from every entry state
(globals and array contents arbitrary, array lengths given by their size
expressions) admitted by the precondition, no run of `main` faults and every
terminating run ends in an `Exit` the postcondition relates to the entry
state. `ProcHolds spec F p` is the same for one procedure, per call, over the
caller's globals and the argument values.

Build: `lake build` (Lean 4.35, no dependencies).

## Concurrency

`concurrency/` is a separate Lean library, `LHLConc`, outside the default
build (`lake build LHLConc`): a concurrent extension of the language
(parallel composition, atomic blocks, `await`, threads calling the
sequential procedures, recursion included) with an interleaving semantics,
a rely-guarantee logic proved sound against it (with a rule for recursive
procedures), and two programs proved safe in it: a recursive parallel
quicksort and Dijkstra et al.'s on-the-fly garbage collector (coarse and
fine). See `concurrency/README.md`.
