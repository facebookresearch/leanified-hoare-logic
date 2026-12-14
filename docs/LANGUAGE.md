# The LHL language

This document describes the LHL language and its design choices. The trusted
definitions are in `LHL/Core.lean`; this document explains them, it does not
replace them.

## Summary

```text
e ::= n | x | gx | ga[e] | e iop e | -e
    | bvLit w n | bvCast w e | bvSCast w e | bvop_w e | e bvop_w e
b ::= true | false | e icmp e | e bvcmp_w e | !b | b && b | b || b
c ::= skip | x := e | gx := e | ga[e] := e | havoc x | havoc gx
    | assert b | assume b | ret | retv e | call p(e,…) | x := call p(e,…)
    | c ; c | if b then c else c | while b do c
proc ::= ⟨params, locals, body⟩
prog ::= ⟨ints, arrays (name × size expr), procs, main⟩

γ ::= ⟨vars : GVar → Int, arrs : GAVar → List Int⟩     σ ::= ⟨γ, loc : Var → Int⟩
F ⊢ c, σ ⇓ o        o ::= ok (ok σ) | ok (ret (mv : Option Int) σ) | error fault
Spec     ::= ⟨pre : State → Prop, post : State → Exit → Prop⟩     Holds s prog
i ::= (γ, args) : InitialState
Contract ::= ⟨pre : InitialState → Prop, post : InitialState → Exit → Prop⟩   ProcHolds c F p
```

Every value is an `Int`. Bit-vector operations carry their width and compute
through Lean's `BitVec w`.

## L1. Typed identifiers

`Var` (local scalar), `GVar` (global scalar), `GAVar` (global array) and
`PName` (procedure) are four structures over `String`. Every reference in the
syntax says which store it targets (`lvar`/`gvar`, `lassign`/`gassign`,
`havocL`/`havocG`), so the semantics needs no scope lookup and a local can
never shadow or collide with a global.

Arrays are global only. C transcriptions put their stack in a global `mem`
array when needed.

Notation (`LHL/Notation.lean`) coerces string literals, so programs read
`"i" ::= V "i" + 1`.

## L2. State `⟨glob, loc⟩` and calls on a fresh local state

```lean
structure GlobalState where vars : GVar → Int; arrs : GAVar → List Int
structure State where glob : GlobalState; loc : Var → Int
```

A call evaluates its arguments left to right in the caller's state, runs the
callee's body from `calleeEntry γ proc vs` (the caller's globals, parameters
bound to the argument values, every other local `0`), and resumes with the
callee's final globals and the caller's own `loc`, untouched. There is no
frame renaming, so the frame rule for the caller's locals is free.

Arrays stay `List Int` in the trusted state: specifications and proofs use the
list library. Execution speed is the interpreter's business (L10).

## L3. Return values: `retv e`, `lcall x p args`, `Exit`

```lean
inductive Exit where
  | ok  (σ : State)                     -- fell off the end
  | ret (mv : Option Int) (σ : State)   -- `ret` (none) or `retv e` (some v)
```

`retv e` evaluates `e` and leaves the procedure with its value. `lcall x p args`
calls `p` and assigns the returned value to the local `x`. `call p args`
discards any value (as in C's `f(x);` on a non-void `f`).

Postconditions range over `Exit`, never over faults, so a fault can never
satisfy one; at the top level a postcondition can see whether `main` fell off
its end or returned (and with which value).

An `lcall` of a callee that exits without a value faults with
`Fault.noReturnValue`. In C, using the value of a function that fell off its
end is undefined behaviour, so faulting keeps `Holds` honest: a proved spec
implies every value-context call really returned a value.

The result of a call is assigned to a local only. Assigning a call result to a
global `g = f(x)` is written `t := call f(x); g := t` with a fresh local `t`.

## L4. One procedure language for every family

Textbook, SV-COMP, memsafe and C library code are all `Program`s of `Proc`s.
A value-returning function is a procedure that ends with `retv`, a void one
ends with `ret` or falls off. There is one `BigStep`, one `Holds`, and one
notion of contract.

## L5. Specifications in the core

```lean
abbrev Assn := State → Prop
structure Spec where pre : Assn; post : State → Exit → Prop

def Safe F c σ Q := ∀ o, BigStep F c σ o → ∃ e, o = .ok e ∧ Q e

def IsEntryState prog σ : Prop := -- locals 0, globals arbitrary,
  -- every declared array has arbitrary contents and the length its size
  -- expression evaluates to (in σ's globals); undeclared arrays are empty

def Holds s prog : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ → Safe prog.table proc.body σ₀ (s.post σ₀)
```

Partial correctness plus safety: no execution from an admitted entry state
faults, and every terminating one ends in an exit the postcondition relates to
the entry state. Global scalars and array contents are the inputs; `main`'s
locals start at `0`. `main` runs directly on the entry state, so the post sees
`main`'s final locals too.

`Holds` requires `main` to exist (`∃ proc, …`), so a program without `main`
cannot vacuously satisfy a specification. No well-formedness hypothesis is
needed for that: `WfProgram` is not part of the trusted core (L9).

Procedure contracts, for library functions and for intermediate specs:

```lean
abbrev InitialState := GlobalState × List Int   -- caller's globals, arguments

structure Contract where
  pre  : InitialState → Prop
  post : InitialState → Exit → Prop   -- … and the callee's exit

def ProcHolds (c : Contract) (F : ProcTable) (p : PName) : Prop :=
  ∃ proc, F p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → c.pre i →
      Safe F proc.body (calleeEntry i.1 proc i.2) (c.post i)
```

`ProcHolds` states exactly what the call rule needs: the callee's body run from
the entry state a call builds. Two constructors in the core cover common
shapes:

- `Contract.returning pre post` with `post i v γ'`: the callee must end by
  `retv` (any other exit falsifies the post), `v` is the value, `γ'` the final
  globals.
- `Contract.void pre post` with `post i γ'`: falls off or `ret`; a `retv`
  falsifies the post.

A contract sees the call's initial state as one value `i = (γ, args)`
(`InitialState`), so that the program logics share one contract-table type,
`PName → Contract` (`LHL/Logic/Contracts.lean`). The precondition sees the
caller's globals (a callee cannot read the caller's locals), and the post
relates final globals (the caller's locals are untouched by construction).

`ProcHolds` takes a `ProcTable` (`PName → Option Proc`), so a library without
`main` is stated against `tableOf procs`; callees' contracts are hypotheses
`ProcHolds s' F q`.

## L6. Width-indexed bit-vectors through `BitVec`

Values are integers. A bit-vector operation of width `w` reads each operand as
`BitVec.ofInt w v` (two's complement, so any integer is accepted and reduced
modulo `2^w`), computes in `BitVec w`, and returns the unsigned reading
`(r : BitVec w).toNat`, in `[0, 2^w)`:

| Constructor | Meaning |
|---|---|
| `bvLit w n` | `n mod 2^w` |
| `bvCast w e` | unsigned reading at width `w` (C conversion to `uintW_t`) |
| `bvSCast w e` | signed reading `(ofInt w v).toInt`, in `[-2^(w-1), 2^(w-1))` (C conversion to `intW_t`) |
| `bvUnop w op e` | `neg`, `not` |
| `bvBinop w op e₁ e₂` | `add sub mul and or xor shl lshr ashr udiv urem sdiv srem` |
| `bvCmp w op e₁ e₂` | `eq ne ult ule ugt uge slt sle sgt sge` |

`udiv`, `urem`, `sdiv`, `srem` fault (`divisionByZero` / `moduloByZero`) when
the divisor is `0` at width `w`. `sdiv`/`srem` model C's truncating signed `/`
and `%` (`BitVec.sdiv`/`BitVec.srem`); all ten comparisons are primitives so
evaluation order stays left to right.

Bit-vector arithmetic is wrap-around: shift amounts are the unsigned reading
of the right operand; shifting by `≥ w` gives `0` (`shl`, `lshr`) or the sign
fill (`ashr`); `sdiv` of `-2^(w-1)` by `-1` wraps to `-2^(w-1)`; add/sub/mul
are modular whatever the signedness. Faults are only division/modulo by zero
and out-of-bounds array accesses. Unbounded `Int` arithmetic (`intBinop`) never
overflows.

`intBinop .div/.mod` are Lean's Euclidean `Int` division (`-7 / 2 = -4`,
`-7 % 2 = 1`); C's truncating division is `bvBinop w .sdiv`.

## L7. Evaluation order, short-circuit, explicit faults

Expressions evaluate left to right and the first fault wins (arguments too).
`b₁ && b₂` does not evaluate `b₂` when `b₁` is false, `b₁ || b₂` does not
evaluate `b₂` when `b₁` is true, so `p < n && a[p] == x` is safe. Both
connectives are primitive.

```lean
inductive Fault | divisionByZero | moduloByZero | readOutOfBounds
                | writeOutOfBounds | assertionFailed | noReturnValue
                | undefinedProcedure
```

The kind of fault never matters for `Holds` (any fault falsifies it); it is
kept for diagnostics, refutations and differential tests.

## L8. Commands

`skip`, `lassign`, `gassign`, `store`, `havocL`, `havocG`, `assert`, `assume`,
`ret`, `retv`, `call`, `lcall`, `seq`, `ite`, `whileDo`.

- `assert b`: a fault of `b` propagates; `false` faults `assertionFailed`.
- `assume b`: a fault of `b` propagates; `false` has no derivation (the path
  is discarded).
- `store a i v`: evaluates `i` then `v`, faults `writeOutOfBounds` outside
  `[0, length)`; the length never changes.
- `havocL x`/`havocG g`: any integer (translators normalise to the C type
  afterwards when needed).
- `ret`/`retv e`: leave the current procedure; `seq` and `while` propagate the
  return; at the top level it ends `main`.

## L9. Relational well-formedness, verified checker, outside the trusted core

`WfProgram` is not trusted. The semantics is total on every program: an
undeclared local reads `0`, an undeclared global is an arbitrary entry value,
an undeclared array has length `0` (every access faults), a faulting or
negative size gives an empty array, duplicates resolve to the first
declaration, missing parameters start at `0`, `Holds` requires `main`, and a
call of an undefined name faults `undefinedProcedure`. No configuration is
left without a rule, so `Holds` means the same thing on an ill-formed program.
Well-formedness is a hygiene check for benchmarks; it lives in `LHL/Wf.lean`,
and neither `Holds`, `ProcHolds` nor `BigStep` mentions it.

`WfProgram prog` (relational, in `LHL/Wf.lean`):

- global scalar, array and procedure names are each duplicate-free; every
  procedure's parameters ++ locals are duplicate-free;
- every array size is in scope of the globals only and is a `TotalExpr`:
  literals, global scalars, `+ - *`, negation, `/ %` by a nonzero literal,
  bit-vector literals, casts and non-dividing bit-vector operations (no local
  reads, no array reads, no division by a non-literal);
- every procedure body is in scope (`WfCmd`): locals read or written are in
  the procedure's frame, globals in `ints`, arrays declared; every call names a
  declared procedure with the declared number of arguments; an `lcall` target
  is a local;
- `main` exists and has no parameters.

`LHL/WfCheck.lean` (untrusted) defines `checkProgram : Program → Bool`, proved
`checkProgram prog = true ↔ WfProgram prog`, and a `Decidable (WfProgram prog)`
instance, so `by decide` (or `decide +kernel` for large generated modules)
proves well-formedness of a concrete program without `native_decide`.
`TotalExpr.eval_ok` (a total expression never faults) lives there too.

Not checked statically (dynamic faults instead): array bounds, division by
zero, a value-returning call on a procedure that does not return a value.

## Notation (untrusted, `LHL/Notation.lean`)

`V "x"`, `G "g"`, `A "a" i`, numerals and `+ - * / %` on `Expr`,
`==? !=? <? <=? >? >=? &&? ||? !?`, `BV.add 32 e₁ e₂`, …, `"x" ::= e`,
`G "g" ::= e`, `"a"⟦i⟧ ::= e` (or `A "a" i ::= e`),
`"x" ::= CALL "f" [e]`, `CALL "f" [e]`, `RETURN e`, `RET`, `HAVOC "x"`,
`HAVOCG "g"`, `ASSERT`, `ASSUME`, `IF`, `WHEN`, `WHILE`, `;;`, `block`,
`proc params locals body`; on states `σ.lv "x"`, `σ.gv "g"`, `σ.arr "a"`.
String literals coerce to the four identifier types. Simp lemmas
(`Expr.add_def`, …) unfold the arithmetic notation back to constructors.

## L10. Fast executable semantics

`LHL/Interp.lean` provides a fuel-indexed interpreter over `Array`s with
in-place updates, proved sound and complete against `BigStep`
(`LHL/Interp/Sound.lean`, `LHL/Interp/Complete.lean`). For `havoc`, the
interpreter takes an oracle of values; for `assume false`, it reports a
blocked path.

## L11. A one-file trusted core with no theorems

`LHL/Core.lean` contains only definitions: identifiers, faults, operators and
their meaning, syntax, states, evaluation, `BigStep`, `Exit`, `Safe`,
`IsEntryState`, `Spec`, `Holds`, `InitialState`, `Contract`, `ProcHolds`.
Everything else (well-formedness, notation, checker, interpreter, logics) is
untrusted and proved against it.
