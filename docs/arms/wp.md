# The wp arm

The model proves a program **through weakest preconditions**: an inductive
judgment `WpD F Γ c Q σ` (from the one state `σ`, `c` cannot fault and every
exit satisfies `Q`), whose rules are the big-step rules read backwards, so a
derivation is a symbolic execution. Method: `LHL/WP/WP.lean`; helpers (the
arm's scope): `LHL/WP/WPHelpers.lean`; metatheory (not in the scope):
`LHL/WP/WPSoundAndComplete.lean`. Reference proofs: `LHL/Examples/WP.lean`;
worked example: `LHL/WP/Example.lean`; scope check: `LHL/Tests/WPScope.lean`;
tactic tests: `LHL/Tests/WPTactics.lean`; configuration: `arms/wp.json`.

## The statement

The task's `_ok` theorem is method-specific (`arms/wp.json`, field
`ok_statement`):

```lean
theorem <bench>_ok : LHL.WP.ProgramProvable <Mod>.spec <Mod>.program
```

with, in `LHL/WP/WP.lean`,

```lean
def ProgramProvable (s : Spec) (prog : Program) : Prop :=
  ∃ Γ : Contracts, Valid prog.table Γ ∧ ProgramWp Γ s prog
```

"some contract table is valid (every procedure body derives its contract
under the table, recursion allowed) and `main`'s body derives the
postcondition under it from every admitted entry state". Both halves are
`WpD` derivations; nothing in the definition mentions `Holds`, `Safe` or
`BigStep`. `LHL/WP/WPSoundAndComplete.lean` proves

```lean
theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P
```

(no well-formedness hypothesis), so a proof of the task statement is a proof
of `Holds`. The `_not_ok` theorem stays `¬ Holds <Mod>.spec <Mod>.program`, as
in every arm: a refutation is an execution.

## Definition

**In scope** (`import LHL.WP.WPHelpers`). The import closure is exactly these
modules (plus `Init` and `Lean`, for the tactics):

| Module | What it gives |
|---|---|
| `LHL.Core` (trusted) | the language, `Holds`, `ProcHolds`, `Contract`, `Contract.returning/void` |
| `LHL.Notation` | the surface notation |
| `LHL.Interp.Sound` | the reference interpreter `run` and the refutation lemmas (as in every arm) |
| `LHL.Lib.Data` | shared data lemmas (namespace `LHL.Lib`): arrays in the normal form `l[i]?.getD 0` (`getD_set`, `getD_set_self`, `getD_set_ne`, `set_getD_self`, `ext_getD`, reads of `take`/`drop`/…, `sum_set`, `take_succ_getD`, `swap_perm`, `pairwise_iff_getD`, …), `Int` index lemmas, `upd` algebra, the value of every operator and cast as an `Int` formula |
| `LHL.Lib.Eval` | shared evaluation lemmas: one equation per constructor (array read `l[i.toNat]?.getD 0` under its bounds), short circuit, `assignParams_cons'`, entry states (`entry_loc`, `entry_length`, `entry_lengths`) |
| `LHL.Logic.Tables` | contract tables `Contracts := PName → Contract`; `specOf`, `specContracts F specs` (a listed procedure is called with its arity and precondition; an unlisted one cannot be called); `Contract.framed vars arrs c` (a frame of the globals in the postcondition) |
| `LHL.WP.WP` | `WpD` (one rule per command and outcome), `onOk`, `Valid`, `ProgramWp`, `ProcWp`, `ProgramProvable` |
| `LHL.WP.WPHelpers` | everything proved from the rules: state and evaluation lemmas, the method's simp set `wp_simp` (no global `simp` lemma), `WpD.conseq`, `seq_wp`, the `*_seq` steps, `ite_true_seq`/`ite_false_seq`, `ite_cases`, `seq_assoc`, `WpD.ite`, `WpD.assume`, `WpD.whileInv`, `WpD.conj`, `WpD.frame*`; fall-through derivations `okOnly`, `WpD.seq_ok`, `WpD.ok_conseq`; the iff calculus `WpD.skip_iff` … `WpD.lcall_iff` (one per command but `whileDo`; simp set `wp_calc`); `WpD.while_seq`, `Agree`, `WpD.whileInv_framed`, `WpD.while_seq_framed`, `WpD.while_unfold(_iff)`; `specContracts_valid`, `programProvable_of_specs`, `programProvable_of_noSpecs`; call rules `WpD.call_spec`, `lcall_spec`, `lcall_returning`, `call_returning`, `call_void`; the tactics |
| the task's program module | the program and its spec (imports only `Core` + `Notation`) |

**The forbidden-constant rule** (`arms/wp.json`, decision 1 of
`docs/PROTOCOL.md` §10; decision 12: proofs of `_ok` only): the submission's own proof terms may not mention
`LHL.BigStep`, any constant of its namespace, `LHL.Safe`, `LHL.ExactContracts`,
or their equation lemmas.

**Out of scope, by construction.**

- `LHL.WP.WPSoundAndComplete`: soundness (`sound`, `holds_of_programWp`,
  `procHolds_of_specs`, `holds_of_specs`), completeness (`complete`,
  `exact_valid`, `safe_iff`, `holds_iff_programWp`, `procHolds_iff_procWp`),
  `programProvable_iff_holds`, and the mixed tables (`Discharged`,
  `sound_discharged`, `SpecDischarged`, `holds_of_specs_discharged`,
  `WpD.call_exact`/`lcall_exact`: a contract proved semantically, or a call
  through the callee's body under the exact contracts). The scope test checks
  that this module is not in the closure of `LHL.WP.WPHelpers` and that no
  theorem of the scope takes a semantic assumption.
- `LHL.Logic.Contracts`, `LHL.Interp.{Complete,Fast,Program}`, the other
  logics, every example.

**Refutations.** As in every arm (decision 12): any proof of `¬ Holds`; the
interpreter is in scope and the forbidden constants do not apply.

## What the model is told (draft `ARM_BLOCK`)

> Your build has the language (`LHL.Core`), its notation, an interpreter, and
> the weakest-precondition method (`LHL.WP.WP`, `LHL.WP.WPHelpers`):
> `WpD F Γ c Q σ` (from `σ`, `c` cannot fault and every exit satisfies `Q`),
> rules that execute the program symbolically, the tactics
> `wp_eval`/`wp_vc`/`wp_step`/`wp_steps`/`wp_if`/`wp_while`/`wp_call`/`wp_arith`,
> and contract tables built from `Contract`s. Prove `ProgramProvable spec
> program`: a `WpD` derivation of `main` under a valid contract table; your
> proof of `_ok` may not mention `BigStep`, `Safe` or `ExactContracts`. If you need to execute a program, the
> interpreter `run` (`LHL.Interp.Sound`) is available.

Then the proof patterns below (same headings in every arm).

## Proof patterns (guidance, not lemmas)

1. **Open the goal.** Call-free code: `refine programProvable_of_noSpecs ⟨_,
   rfl, fun σ₀ hentry hpre => ?_⟩`; with calls, `refine
   programProvable_of_specs hbodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩`. The
   goal is `WpD prog.table (specContracts prog.table specs) body (s.post σ₀)
   σ₀`. One form: the rules read `σ.loc`/`σ.glob.vars`/`σ.glob.arrs`, specifications
   `σ.lv`/`σ.gv`/`σ.arr`; `wp_eval at h` puts a hypothesis in the rules'
   form (`omega` sees one atom per variable).
2. **Choose the table.** List the contracts as `(name, Contract)` pairs.
   `hbodies` gives a `ProcWp` per listed name: `⟨proc, rfl, fun i hlen hpre =>
   ?_⟩` (or `rintro ⟨γ, vs⟩ - hpre`), a derivation of the body from
   `calleeEntry i.1 proc i.2`. Every contract of the table is available at
   calls, itself included.
3. **Straight-line code.** `wp_vc` (`simp only [wp_calc, wp_simp_set]`, the
   per-command `↔` lemmas `WpD.*_iff`) turns loop-free code into one
   verification condition: evaluations computed, a branch per guard value,
   the side conditions of array reads and divisions left as propositions; a
   loop stays an atom. `wp_vc at h` (or `.mp` of a `WpD.*_iff`) inverts a
   derivation. Step by step: `wp_steps` executes every command whose
   evaluations compute (`;;` associates to the right; nested sequences are
   regrouped), leaves the state as a chain of updates over the start state
   (`(σ.updLocal "i" (σ.loc "x" + 1)).updLocal …`), and when it stops at a
   command it could take with more facts, says what that command needs. `wp_steps [h, …]` also takes the steps the hypotheses
   settle: array reads in bounds, divisions by a nonzero value, guards,
   stores (hypotheses in the rules' form). By hand:
   `WpD.lassign_seq`, `gassign_seq`, `store_seq`, `havocL_seq`, `havocG_seq`,
   `assert_seq`, `assume_seq`, `skip_seq`, with each evaluation by `rfl`,
   `by wp_value [h, …]` or `by wp_guard [h, …]`. The last command of a sequence
   takes its constructor (`.lassign`, `.store`, `.retv`, `.ret`, `.skip`).
4. **Evaluate** with `wp_eval`, `wp_eval [h, …]`, `wp_eval … at h` (=
   `wp_simp`: `simp only` over the method's simp set `wp_simp_set` and
   Lean's literal simprocs; plain `simp` is Lean's default set): one
   equation per expression constructor, operators as `Int` formulas
   (bit-vectors included); an array read becomes `if 0 ≤ i ∧ i.toNat < len
   then .ok (a[i.toNat]?.getD 0) else .error _` (a specification's
   `a.getD i 0` and a read after a store are put in this form); `&&?`,
   `||?`, `!?` compared to a truth value become propositions, short circuit
   kept; updates on distinct literal names resolve; `(if c then r else
   .error k) = .ok v` becomes `c ∧ r = .ok v`, but a general `if` compared
   to a value is not split (`ite_eq_iff'` is outside the set).
   `wp_eval_omega` decides such `if`s with `omega` from the context. Plain
   `wp_step` closes evaluation premises by `rfl` (slow on wide bit-vector
   literals); `wp_step [h, …]` and `wp_vc` rewrite.
   **Finish** arithmetic with `wp_arith` (or `wp_arith [h, …]`): `wp_eval`
   on the goal and every hypothesis, then `omega`, then `grind`.
5. **Branches.** `wp_if h`: one goal per value of the guard (`true` first),
   `h` the guard as a proposition, then the goal that the guard evaluates if
   it does not close by itself. `wp_step` never chooses a branch whose guard
   it cannot compute. By hand: `WpD.ite_cases`, `WpD.ite`, `.ite_true` /
   `.ite_false`.
6. **Loops.** `wp_while I`, alone or heading a sequence: goals `init`,
   `guard`, `body` (back into `onOk I Q`), `exit` (into `Q` or the rest of
   the sequence). `wp_while_framed I` also gives each premise `Agree c σ τ`:
   what the body never writes is as at loop entry (`hA.loc "n" rfl`,
   `hA.gvar`, `hA.arr`), so `I` speaks only of what the loop writes. By hand:
   `WpD.whileInv I h0 step`, `whileDo'`, `while_seq`, `whileInv_framed`;
   `WpD.frame_local`/`frame_gvar`/`frame_arr` for one slot;
   `WpD.while_unfold` peels one iteration. The four goals are tagged
   (`case body => …`); a loop in a body takes its own. **A loop as a
   lemma**: `theorem l (σ) (h₁ …) : WpD F Γ loop (okOnly P) σ` (proved by
   `wp_while`; `okOnly P`: every exit falls through into `P`), used where
   the loop stands: `refine WpD.seq_ok (l _ …) fun τ hτ => ?_`, or
   `WpD.ok_conseq (l _ …) fun τ hτ => ?_` at the end (`LHL/WP/Example.lean`).
7. **Calls and contracts.** `wp_call` (alone or heading a sequence; any
   contract shape): goals `pre` and `post`. By hand: `WpD.lcall_returning`,
   `call_returning`, `call_void` (or `call_spec`/`lcall_spec`, and the
   `*_framed` variants for `Contract.framed`, whose continuation also gets
   the frame): the contract by `rfl`, the argument values (`vs := …`, by
   `wp_eval`), the callee and the arity by `rfl`, the precondition, then
   the continuation for every value and final globals the contract admits.
8. **Recursion.** The recursive call uses the contract from the table; no
   induction on the argument.
9. **Glue.** `WpD.conseq`, `WpD.conj`, `seq_assoc`/`seq_assoc'`, `WpD.seq M`
   for an explicit cut point. Data: the `LHL.Lib` lemmas (`Lib.getD_set_ne`,
   `Lib.ext_getD`, `Lib.getD_reverse`, `Lib.sum_take_succ`, …); entry states:
   `Lib.entry_length hentry rfl rfl`, `Lib.entry_loc hentry`.

## Checks

`LHL/Tests/WPScope.lean` (`lake build LHL.Tests.WPScope`), through
`LHL/Tests/ArmScope.lean`. Every check is a `#guard_msgs`:

- the import closure of `LHL.WP.WPHelpers` is `Core`, `Notation`,
  `Interp.Sound`, `Lib.Data`, `Lib.Eval`, `Logic.Tables`, `WP.WP`,
  `WP.WPHelpers`; neither
  `LHL.WP.WPSoundAndComplete` nor `LHL.Logic.Contracts` is in it;
- `arms/wp.json` lists exactly the core's `BigStep` family, `Safe` and
  `ExactContracts` with their equation lemmas (92 constants today);
- the 334 theorems written in the scope's modules (outside `Core` and
  `Interp.Sound`) take no semantic assumption;
- the 10 reference theorems of `LHL/Examples/WP.lean` (6 proofs, 4
  refutations) stay in the allowed modules, and the proof terms of their
  module mention no forbidden constant;
- negative tests: a proof by inverting `BigStep`, one through
  `programProvable_iff_holds`, and one through
  `holds_of_programWp_discharged`, are flagged.

`LHL/Tests/WPTactics.lean` (`lake build LHL.Tests.WPTactics`) tests the
tactics: the state form after `wp_steps`/`wp_vc`, `wp_arith`, nested loops
and calls, the messages of `wp_steps`/`wp_while`/`wp_if` at a stuck
command, a loop proved as a lemma.

Axiom audit: `lake env lean LHL/Tests/WPAxioms.lean`. The `Holds` corollaries
of the reference proofs, and a table mixing in a contract proved on the
semantics, are in `LHL/Examples/WPMixed.lean`, outside the arm.

## Workspace examples

- `LHL/WP/Example.lean`
