# The vcgen arm

The model proves a program by **annotating** it (loop invariants, optional
cuts at conditionals, procedure contracts), **generating** the verification
conditions, and **discharging** them. The task statement says exactly that:
annotations exist whose conditions hold. Method: `LHL/Vcgen/Vcgen.lean`;
helpers (the arm's scope): `LHL/Vcgen/VcgenHelpers.lean`; metatheory (never
in a task): `LHL/Vcgen/VcgenSoundAndComplete.lean`. Examples:
`LHL/Examples/Vcgen.lean`, `LHL/Examples/VcgenLoop.lean`. Scope check: `LHL/Tests/VcgenScope.lean`. Arm
file: `arms/vcgen.json`.

## The statement

`arms/vcgen.json` has `"ok_statement": "LHL.Vcgen.ProgramProvable {spec}
{program}"`. A task's `_ok` theorem is

```lean
theorem <bench>_ok : LHL.Vcgen.ProgramProvable <Mod>.spec <Mod>.program
```

defined in `LHL/Vcgen/Vcgen.lean`:

```lean
inductive ProgramProvable (S : Spec) (P : Program) : Prop where
  | intro (A : Annots) (invs : List Inv) (cuts : List (Option Inv))
      (procs : ProcsVC P A) (main : MainVC P A S invs cuts)
```

- `A : Annots` lists, by procedure name, a contract and the invariants and
  cuts of its body; `invs` and `cuts` annotate `main`'s body.
- `ProcsVC P A`: the conditions of every listed procedure's body against its
  contract.
- `MainVC P A S invs cuts`: the conditions of `main`'s body against `S`, from
  every entry state `S.pre` admits.
- Both are the generator `vcj` applied to the annotated body. A call is
  checked against `annContracts`: the listed contract with the arity
  check (`Contract.withArity`: as many arguments as parameters; the body
  assumes it), or `Contract.unusable` (precondition `False`) for an
  unlisted procedure. An annotation `{ spec := c, arity := false }` drops
  the check on both sides.

No `Holds`, `Safe` or `BigStep` occurs in the definition. The metatheory
proves the bridge (`LHL/Vcgen/VcgenSoundAndComplete.lean`):

```lean
theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P
```

There is no well-formedness hypothesis. Completeness takes the exact
contracts and the weakest invariants as annotations.

The `_not_ok` theorem stays `¬ Holds spec program`, as in every arm
(decision 12: any refutation, the forbidden constants do not apply).

## Definition

**In scope** (`import LHL.Vcgen.VcgenHelpers`). The import closure is
exactly these modules, plus `Init` and `Lean` (the tactics are written in
`Lean`):

| Module | What it gives |
|---|---|
| `LHL.Core` (trusted) | the language, `Safe`, `Holds`, `ProcHolds`, `Contract`, `Contract.returning/void` |
| `LHL.Notation` | surface notation, 7 `rfl` lemmas |
| `LHL.Interp.Sound` | the reference interpreter and its refutation lemmas (as in every arm, `docs/arms/opsem.md`) |
| `LHL.Lib.Data` | shared data lemmas (namespace `LHL.Lib`): arrays as `List Int` in the form `l[i]?.getD 0` (`getD_set`, `getD_set_toNat`, `length_set`, `sum_set`, `sum_take_succ`, `swap_perm`, `pairwise_iff_getD`, …), `Int` indices (`toNat_add_one`, `toNat_sub_one`, …), `upd`, and the value of every operator as an `Int` formula (`val_ofVal`, `bvBinop_*`, `bvCmp_*`, …) |
| `LHL.Lib.Eval` | shared evaluation lemmas: one equation per expression constructor, short circuit, `assignParams_cons'`, `assignParams_getElem`, `entry_loc`, `entry_length`, `entry_lengths` |
| `LHL.Logic.Tables` | `Contracts`, `specOf`, `specContracts`, `Contract.unusable`, `Contract.withArity`, `Contract.framed` |
| `LHL.Vcgen.Vcgen` | annotations (`ACmd`, `annot`, `ProcAnn`, `ProcAnn.contract`, `Annots`, `annContracts`), the goal markers, the position counters, frames, the generator `vcj` and its join relation `rel`, `ProcsVC`, `MainVC`, `ProgramVC`, `AdaptVC`, `ProgramProvable`, the simp set `vc_simp_set` |
| `LHL.Vcgen.VcgenHelpers` | the evaluation and marker lemmas (bit-vector values as `Int` formulas), `entry_loc_apply`, `vcj_mono` (consequence), the `CallFrame` marker of framed contracts, `ProgramProvable.of_main`, `MainVC.of_procVC`, `ProgramProvable.of_programVC`, the tactics `vc_gen`, `vc_simp`, `vc_split`, `vc_intros`, `vc_entry`, `vc_arith` |
| the task's program module | the program and its spec |

`VcgenHelpers` is proved inside the method: it imports neither
`VcgenSoundAndComplete` nor `LHL.Logic.Contracts`.
`LHL/Tests/VcgenScope.lean` checks this, and checks that none of the 286
theorems of the scope (outside `Core` and `Interp.Sound`) takes a semantic
assumption.

**Out of scope.**

- `LHL.Vcgen.VcgenSoundAndComplete`. It holds:
  - the reference generator `vc` and the equivalence `vcj_iff`;
  - soundness: `vc_sound`, `procsVC_valid`, `holds_of_mainVC`,
    `holds_of_vc`, `procHolds_of_vc`;
  - the `Safe`-based `Discharged` / `vc_sound_discharged` /
    `exact_discharged`;
  - the frames along the join relation (`rel_same`, `rel_frame`);
  - relative completeness (`vc_complete`, `exactAnns_procsVC`, `holds_iff`);
  - `programProvable_iff_holds`.
- `LHL.Logic.Contracts` (exact contracts).
- The examples, the other methods, and
  `LHL.Interp.{Complete,Fast,Program}`.

**Forbidden constants in the submission's proofs** (`arms/vcgen.json`,
`proof_forbidden_constants`, the same 92 names as the hoare and wp arms):
`LHL.BigStep` and its whole namespace, `LHL.Safe`, `LHL.ExactContracts`, and
their equation lemmas, in a proof of `_ok` (decision 12: a refutation may use them). The statement needs none of them.

## What the model is told (draft `ARM_BLOCK`)

> Your build has the language (`LHL.Core`), its notation, an interpreter,
> and a verification-condition generator (`LHL.Vcgen`). Prove
> `LHL.Vcgen.ProgramProvable spec program`. To do so:
> - annotate the program: a contract for every procedure you call, an
>   invariant for every loop, optionally a cut at a conditional;
> - state `MainVC program annots spec invs cuts` (and `ProcsVC program
>   annots` when procedures are called);
> - generate the conditions with `vc_gen [program, mainBody, spec,
>   annotations]`, split them with `vc_intros`, and close what arithmetic
>   closes with `vc_arith`;
> - prove the remaining goals by name (`case while1.inductive => ...`);
> - conclude with `⟨annots, invs, cuts, procs, main⟩`, with
>   `.of_main main` when no procedure is annotated, or with
>   `.of_programVC h` from `h : ProgramVC program annots spec` when `main`
>   has a contract like any procedure.
>
> A proof of `_ok` may not mention `BigStep`, `Safe` or `ExactContracts`. If you need to execute a program, the
> interpreter `run` (`LHL.Interp.Sound`) is available.

## Proof patterns (guidance, not lemmas)

1. **Annotate, as data next to the program.**
   - A loop invariant is an `Inv := State → State → Prop`. In `inv σ₀ σ`,
     `σ₀` is the entry state of the enclosing body and `σ` the state at the
     loop head. Invariants are listed in pre-order: a loop first, then the
     loops in its body.
   - Contracts are `Contract`s over `(γ, args)`, usually built with
     `Contract.returning` / `Contract.void`. A contract may read its
     arguments as `args[k]?.getD 0` (the `k`-th parameter reads exactly
     that, `LHL.Lib.assignParams_cons'`) instead of `∃ p, args = [p] ∧ …`.
   - A contract need not state the number of arguments: by default
     (`ProcAnn.arity`) every call must pass as many arguments as the
     callee declares parameters (`vc_gen` closes that check on a call
     with literal arguments), and the body assumes it (the last `hpre_N`,
     `args.length = n`).
   - `Contract.framed vars arrs c` adds to `c`'s postcondition that every
     global scalar outside `vars` and every array outside `arrs` is
     unchanged. At a call, `vc_split` turns that part into the frame
     hypotheses `cframeK_1` (scalars) and `cframeK_2` (arrays) and
     rewrites the caller's goals with them, as for loop frames; in the
     callee, it is a `post` goal. Do not pass `Contract.framed` to
     `vc_gen`.
   - **Frames are free.** The generator conjoins to every invariant the
     loop's frame: every slot of the body (local, global scalar, array)
     that the loop body does not write keeps its value from the loop's
     entry, in every iteration and after the loop (as Boogie, Why3 and
     Dafny havoc only a loop's modified variables). Likewise every cut
     gets the slots neither branch writes, unchanged since the
     conditional's entry. An invariant therefore never restates
     `σ.glob.arrs "a" = σ₀.glob.arrs "a"` for an array the loop does not
     write, nor `σ.loc "n" = …` for a local `n` set before the loop and
     not written in it.
2. **Generate and split.**
   ```lean
   open LHL.Vcgen in
   theorem prog_vc : MainVC program [] spec [inv₁] [some cut₁] := by
     vc_gen [program, mainBody, spec, inv₁, cut₁]
     vc_intros
     vc_arith
     case while1.inductive => ...
   theorem prog_ok : LHL.Vcgen.ProgramProvable spec program := .of_main prog_vc
   ```
   - Pass to `vc_gen` the program, its body, the specification's
     definitions and the annotations; keep your own predicates folded
     (unfold one in the goal that needs it).
   - In a loop whose body has a `WHEN`/`IF` (an array loop, typically),
     give that conditional a cut: the rest of the iteration is then
     generated once instead of once per branch, which keeps the goals few
     and the checks fast. `LHL/Examples/VcgenLoop.lean` is such a proof.
3. **Goal names: the program position.**
   - Goals are named after the command they come from: `whileK.entry`,
     `whileK.inductive`, `ifK.cut.then` / `ifK.cut.else`,
     `assignK.in_bounds`, `storeK.bounds`, `assertK`, `callK.pre`, `retK`,
     `post`.
   - After an uncut conditional, a goal is qualified `.ifK_then` /
     `.ifK_else`.
   - A procedure's goals are prefixed by its name (`fact.ret2`).
   - `K` counts the commands of that kind in pre-order, from 1, so
     `whileK` is the loop of the `K`-th invariant and `ifK` the conditional
     of the `K`-th cut.
   - Goals that share a tag are numbered `c1.tag`, `c2.tag`, … (`case
     tag` takes the first left); `vc_arith` names the conjuncts it split
     and could not close the same way.
4. **Hypothesis names: their origin.**
   - `invK_j`: conjunct `j` of loop `K`'s invariant. `guardK`: the loop's
     test, evaluated (also on exit); `guardK_1`, `guardK_2` for the two
     operands of `&&`.
   - `condK`: the test of conditional `K`. `cutK_j`: its cut.
   - `wframeK_x`: `x` holds in loop `K`'s iteration state (and on exit)
     the value it had at the loop's entry (`…_glob`: all the globals).
     `frameK_x`: the same after cut `K`, from the conditional's entry.
     These are rewritten, in chains, into the other hypotheses and the
     goal (a slot no loop or cut wrote ends up stated about `σ₀`, one set
     before the loop by its value there), so they rarely need citing.
   - `callpostK`: call `K`'s postcondition.
   - States: `σwK` is an iteration of loop `K`, `σcK` the state after cut
     `K`, `σrK` the state after call `K`.
   - Before the body: `hentry` is the entry state (`IsEntryState`,
     printed `IsEntryState ⋯ σ₀`), `hpre`, `hpre_1`, … the precondition
     (curried: one per conjunct), then, in a procedure's body, the number
     of arguments. `vc_intros` adds the entry state's facts: `hloc : ∀ x,
     σ₀.loc x = 0` and `hlen_a : (σ₀.glob.arrs "a").length = v.toNat` for
     every declared array `a` whose size evaluates.
   - An equation `x = t` about a variable the walk introduced is
     substituted away (states, exits, argument lists, the witnesses of a
     callee's contract, return values), except the specification
     variables: the scalars the precondition binds and the scalar
     witnesses of an existential in the precondition, an invariant or a
     cut keep their name and their equation. A variable or hypothesis of
     your own context is never substituted or rewritten.
   - Other hypotheses are `h`, `h_N`.
5. **Discharge.**
   - `vc_arith` closes, conjunct by conjunct, what `assumption`, `rfl`,
     `omega` or `grind` closes. `grind` gets the shared read-after-store
     lemmas `LHL.Lib.getD_set_toNat`, `getD_set` and `length_set`, and the
     lemmas in brackets: `vc_arith [LHL.Lib.sum_take_succ,
     LHL.Lib.toNat_add_one]` (the rest of `LHL/Lib/Data.lean`: `sum_set`,
     `count_set`, `take_set`, `count_take_succ`, `getD_take`, `swap_perm`,
     …).
   - Values: a bit-vector expression's value is an `Int` formula
     (`a % 2 ^ w` unsigned, `a.bmod (2 ^ w)` signed), its comparisons
     compare those; a division by a symbolic divisor leaves
     `div_nonzero : b % 2 ^ w ≠ 0`. `omega` decides most of it.
   - Each conjunct's `grind` call is capped at `vc.grindHeartbeats`
     (default 3000 thousand heartbeats), the same for every conjunct,
     whatever the goals before it cost. A conjunct that needs about the
     whole budget can still be closed or left depending on the text before
     it and on the elaboration mode (checker and comparator both use
     `Elab.async false`, PROTOCOL §10.3). Set it to `0` to turn `grind` off.
   - `vc_simp [extra] at h` is the method's simp set: Lean's default simp set
     is never used by the tactics.
   - `vc_entry` (on every goal) adds the entry facts when they are
     missing and clears `hentry` when every array has its `hlen_a`. By
     hand: `entry_length hentry "a" _ rfl _ rfl`.
6. **Conditionals.**
   - Without a cut, the rest of the body is stated once from the join of
     the two branches. `vc_intros` splits the join, so `n` uncut
     conditionals in sequence give `2^n` goals.
   - A cut `some (fun σ₀ σ => φ)` (in `cuts`, pre-order) makes each branch
     establish `φ` and starts the rest from `φ` and the frame.
     `chain10_vc` (ten conditionals) has 36 goals.
   - A test `b₁ && b₂` is one condition, `b₁ ∧ b₂` when true and
     `¬b₁ ∨ ¬b₂` when false, or `¬b₁ ∨ (b₁ ∧ ¬b₂)` when `b₂` can fault
     (an array read, a division); that `b₂` evaluates (`in_bounds`,
     `div_nonzero`) is a goal of its own, under the hypothesis `h` that
     `b₁` is true. `||` is dual.
7. **Calls.**
   - `callK.pre` is the callee's precondition on `(σ.glob, args)`.
   - After the call, `callpostK` holds the postcondition. A `returning`
     contract makes the exits without a value `False`.
   - Recursion uses the procedure's own contract.

## Checks

`LHL/Tests/VcgenScope.lean` (`lake env lean LHL/Tests/VcgenScope.lean`).
Every check is a `#guard_msgs`:

- `#arm_closure`: the closure of `LHL.Vcgen.VcgenHelpers` is exactly
  `Core`, `Notation`, `Interp.Sound`, `Lib.Data`, `Lib.Eval`,
  `Logic.Tables`, `Vcgen.Vcgen` and
  `Vcgen.VcgenHelpers`;
- `#vcgen_metatheory_outside`: neither `Vcgen` nor `VcgenHelpers` reaches
  `VcgenSoundAndComplete` or `Logic.Contracts`;
- `#arm_forbidden_list`: the 92 forbidden names of the current core;
- `#arm_hypotheses`: no theorem of the scope (286) takes a semantic
  assumption;
- `#arm_check_refs`: the 17 example theorems stay in the arm;
- negative tests: a proof through `BigStep`, and one through the metatheory,
  are flagged.

`LHL/Tests/VcgenAxioms.lean` prints the axioms of the metatheory, of the
consequence and `main`-contract lemmas and of the examples: `propext`,
`Classical.choice` and `Quot.sound` only.

`LHL/Tests/VcgenTactics.lean` tests the tactics: the names `hentry`,
`hpre`, `hpre_1`; the entry facts (`hloc`, `hlen_a`, added by `vc_split`,
the entry hypothesis printed `IsEntryState ⋯ σ₀`, cleared by `vc_entry`);
numbered tags (`c2.assign1.in_bounds`); a short-circuit loop test (one
body goal, the read's bounds apart); a user hypothesis neither rewritten by the walk nor taken for a
frame although named `frame…`; `vc_gen` on bit-vector operators; a local
set before a loop and not written in it, known in the body and after the
loop with no word of it in the invariant (and the same after a cut); the
arity check (assumed in the body, closed at a call with the right
number of arguments, `2 = 1` at a call with two arguments for one
parameter, dropped by `arity := false`).

## Open points

- Some hypotheses are still generic `h_N`:
  - the first operand of a short-circuit test in the goal that its
    second operand evaluates (`0 ≤ q` in `0 ≤ q && a[q] > key`);
  - the in-bounds facts of a conditional's test.

## Workspace examples

- `LHL/Examples/VcgenLoop.lean`
