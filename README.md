# Leanified Hoare Logic (LHL)

LHL is a small imperative language with a formal semantics in Lean 4, four proof
methods (operational semantics, Hoare logic, weakest preconditions, a
verification-condition generator), an evaluation protocol for LLM provers,
and benchmarks.

**Technical report:** [docs/lhl-tech-report.pdf](docs/lhl-tech-report.pdf)

## The language

Design and rationale: `docs/LANGUAGE.md`.

| File | Trusted | Content |
|---|---|---|
| `LHL/Core.lean` | **yes** | syntax, states, evaluation, big-step semantics with faults, `Spec`/`Holds`, `Contract`/`ProcHolds`; definitions only |
| `LHL/Wf.lean` | no | relational well-formedness `WfProgram` (hygiene for benchmarks; the semantics does not depend on it) |
| `LHL/Notation.lean` | no | surface notation (`"x" ::= e`, `WHILE`, `CALL`, `BV.*`, …) |
| `LHL/WfCheck.lean` | no | `checkProgram`, proved `checkProgram p = true ↔ WfProgram p`; `WfProgram p` by `decide` |
| `LHL/Examples/` | no | 12 example programs with specs (and 5 the checker rejects); proofs and disproofs of `Holds` and `ProcHolds` on the semantics |

The semantics in brief:

- Every value is an integer. Locals (`Var`), global scalars (`GVar`) and
  global arrays (`GAVar`) are distinct types. The state is `⟨glob, loc⟩`, and
  a call runs the callee on a fresh `loc` over the caller's `glob`.
- Bit-vector operations carry their width and compute through `BitVec`
  (wrap-around; division by zero faults). Boolean `&&`/`||` short-circuit.
  Procedures leave by `ret` or `retv e`; `x := call p(args)` takes the value.
- Faults (division by zero, out-of-bounds read/write, failed assertion, use
  of a missing return value) are outcomes of the big-step relation.
  `assume false` has no outcome.
- `Holds spec prog` means that `main` exists and that, from every entry state
  the precondition admits, no run of `main` faults and every terminating run
  ends in an `Exit` the postcondition relates to the entry state. In an entry
  state, globals and array contents are arbitrary and array lengths are given
  by their size expressions. `ProcHolds spec F p` is the same for one
  procedure, per call, over the caller's globals and the argument values.

Build: `lake build` (Lean 4.35, no dependencies).

## Concurrency

`concurrency/` is a separate Lean library, `LHLConc`, outside the default
build (`lake build LHLConc`). It extends the language with parallel
composition, atomic blocks, `await`, and threads that call the sequential
procedures (recursion included). It has an interleaving semantics and a
rely-guarantee logic proved sound against it, with a rule for recursive
procedures. Two programs are proved safe in the logic: a recursive parallel
quicksort and Dijkstra et al.'s on-the-fly garbage collector (coarse and
fine). See `concurrency/README.md`.


## License

Leanified Hoare Logic is licensed under the Apache-2.0 License (see
`LICENSE`). Third-party benchmark attributions are in `NOTICE` and
`LICENSES/`.
