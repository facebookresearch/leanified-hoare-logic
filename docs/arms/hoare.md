# The hoare arm

The model proves a program **with a Hoare logic**: syntax-directed rules
`HoareP F Γ P c Q`, one per command, over a contract table `Γ`. The `_ok`
statement is not `Holds` but the method's own predicate
`LHL.Hoare.ProgramProvable spec program` ("a Hoare proof of the program
exists"), which is equivalent to `Holds` by a theorem the model does not get.
Reference proofs: `LHL/Examples/Hoare.lean`, worked example
`LHL/Examples/HoareLoop.lean`; scope check: `LHL/Tests/HoareScope.lean`;
configuration: `arms/hoare.json`.

## The statement

```lean
-- LHL/Hoare/Hoare.lean
def ProgramProvable (s : Spec) (prog : Program) : Prop :=
  ∃ Γ : Contracts, Valid prog.table Γ ∧
    ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)
```

A contract table of the proof's choice, valid (every procedure body derivable
under the table itself, recursion allowed), and `main`'s body derivable from
each entry state the precondition admits. Nothing in it mentions an
execution. The bridge, in `LHL/Hoare/HoareSoundAndComplete.lean` (not given
to the model):

```lean
theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P
```

`arms/hoare.json` carries it as
`"ok_statement": "LHL.Hoare.ProgramProvable {spec} {program}"`. The `_not_ok`
statement stays `¬ Holds spec program`: a refutation is an execution, through
the interpreter.

## Definition

**In scope** (`import LHL.Hoare.HoareHelpers`). The import closure is exactly
these modules (plus `Init`):

| Module | What it gives |
|---|---|
| `LHL.Core` (trusted) | the language, `Holds`, `ProcHolds`, `Contract`, `Contract.returning/void` |
| `LHL.Notation` | the surface notation |
| `LHL.Interp.Sound` | the reference interpreter `run` and the refutation lemmas (as in every arm) |
| `LHL.Lib.Data` | shared data lemmas (namespace `LHL.Lib`): `List Int` arrays in the normal form `l[i]?.getD 0` (`getD_set`, `sum_set`, `swap_perm`, `pairwise_iff_getD`, …), `Int` indices, `upd`, the value of every integer and bit-vector operator as an `Int` formula |
| `LHL.Lib.Eval` | shared evaluation lemmas: one equation per `Expr`/`BExpr` constructor, short-circuit guards as propositions, `assignParams_cons'`, entry states (`entry_loc`, `entry_length`, `entry_lengths`) |
| `LHL.Logic.Tables` | contract tables `Contracts := PName → Contract`; `specOf`, `specContracts F specs` (a listed procedure is called with its arity and precondition; an unlisted one cannot be called); `Contract.framed vars arrs c` (every other global and array unchanged) |
| `LHL.Hoare.Hoare` | the method: `HoareP` (one rule per command; leaf premises are evaluation facts), `SeqPost`, `LoopPost`, `afterCall`, `afterLCall`, `Valid`, `ProgramProvable` |
| `LHL.Hoare.HoareHelpers` | everything proved from the rules (see below) |
| the task's program module | the program and its spec (imports only `Core` + `Notation`) |

`LHL.Hoare.HoareHelpers`, all proved inside the logic (no soundness):

- **simp set**, the tactics `hoare_simp` (`hoare_simp [h, …]`,
  `hoare_simp at h`), `hoare_simp_omega` (the same with `omega` as
  side-condition discharger) and the finisher `hoare_arith [h, …]`
  (`hoare_simp [h, …] at *`, then `omega`, else `grind`): `simp only` with the method's simp set
  `hoare_simp_set` (registered in `LHL.Hoare.Hoare`, filled by the helpers;
  nothing is added to Lean's default simp set, so plain `simp` is Lean's):
  `σ.lv`/`σ.gv`/`σ.arr` unfold to `σ.loc`/`σ.glob.vars`/`σ.glob.arrs` (the
  one spelling of the rules and of every simplified term), the
  state updates project, and the shared lemmas of `LHL.Lib.Eval` and
  `LHL.Lib.Data` are tagged in: evaluation one constructor at a time (an
  array read is `l[i]?.getD 0` behind one bounds test; `List.getD`
  normalises to the same form), short-circuit guards (`&&?`, `||?`, `!?`)
  compared to a truth value become propositions on their operands, every
  integer and bit-vector operator and cast computes to an `Int` formula on
  residues (`a % 2 ^ w`, `a.bmod (2 ^ w)`), parameters are bound for any
  argument list (a symbolic one reads `vs[k]?.getD 0`), `upd` on two
  literal names is decided, a read after a store is an `if` on the indices
  (`getD_set`), lengths, sums and counts after a store or of a one-longer
  prefix reduce under their bounds; exits, `SeqPost`, `OkPost`,
  `Contract.returning/void/framed` reduce, literal lists evaluate, plus a
  fixed list of Lean core logic, literal and arithmetic-normalisation
  lemmas. The other `LHL.Lib` lemmas (commutations, `swap_perm`,
  `ext_getD`, `pairwise_iff_getD`, entry states, …) are used by name;
- **inversion** `inv_skip` … `inv_whileDo`;
- **structural rules** `consequence`, `strengthen`, `weaken`,
  `weaken_exits`, `conj`, `forall_pre`, `exists_elim`, `disj`, `pre_false`,
  `pointwise`, `ite_of_true`/`ite_of_false` (dead branches), `seq_ok`/`OkPost`,
  `while_inv`, `ite_bv`, `seq_assoc`/`seq_assoc'` (regrouping),
  `while_unfold` (one iteration as a conditional);
- **frame rule** `frame`, `frame_conj`, `frame_var`, `frame_gvar`,
  `frame_arr`, over `writesLocal`/`writesGVar`/`writesArr` and `Agree`
  (`Agree.loc`/`Agree.gvar`/`Agree.arr`); **`while_framed I`**: the
  invariant `I σe σ` is indexed by the loop-entry state `σe`, and every
  premise also gets `Agree (whileDo b c) σe σ` (what the loop does not write
  keeps its loop-entry value) without restating it;
- **total expressions** `exprTotal`, `bexprTotal`, `exprVal`,
  `evalExpr_of_total`, `assign_total`, `gassign_total`, `assign_seq`,
  `seq_assign`, `store_cont`;
- **backward rules** `skip_bw`, `lassign_bw`, …, `call_bw`, `lcall_bw`,
  `call_returning_bw`, `lcall_returning_bw`, `call_void_bw`, `seq_bw`,
  `ite_bw`, `while_bw I`, `while_seq_bw I` (a loop heading a sequence),
  `while_framed_bw I` (`while_framed` backward: the frame becomes a
  hypothesis of the loop condition);
- **contracts** `specContracts_valid`, `call_spec`, `lcall_spec`,
  `lcall_returning`, `call_returning`, `call_void`; for a framed contract
  `call_framed`, `lcall_framed`, `lcall_returning_framed`,
  `call_returning_framed`, `call_void_framed` (the continuation gets the
  frame as two hypotheses) and their `_bw` forms;
- **statements** `programProvable_of_valid`, `programProvable_of_specs`,
  `programProvable_of_main`;
- **tactics** `hoare_simp`, `hoare_simp_omega`, `hoare_arith`, `hoare_bw`,
  `hoare_vcg`, `hoare_vcg [I₁, …]` (through loops, one invariant each),
  `hoare_while I`.

**The forbidden-constant rule** (`arms/hoare.json`, decision 1 of
`docs/PROTOCOL.md` §10; decision 12: proofs of `_ok` only). The submission's own proof terms may not mention
`LHL.BigStep`, any constant of its namespace (constructors, recursors),
`LHL.Safe`, `LHL.ExactContracts`, or their equation lemmas. With the new
statement this is a second line: `ProgramProvable` is not `Holds`, so
unfolding the goal gives no execution to reason about.

**Out of scope, by construction.**

- `LHL.Hoare.HoareSoundAndComplete`: soundness, relative completeness,
  `programProvable_iff_holds`, and the semantic discharge of contracts
  (`Discharged`, `sound_discharged`, the `*_lib` front-ends,
  `call_exact`/`lcall_exact`). The test checks it is not in the closure of the
  scope.
- `LHL.Logic.Contracts` (`ExactContracts`, `specContractsExact`).
- `LHL.Interp.{Complete,Fast,Program}`, the other methods, every example.

**Refutations.** As in every arm (decision 12): any proof of `¬ Holds`; the interpreter is in scope and the forbidden constants do not apply.

## What the model is told (draft `ARM_BLOCK`)

> Your build has the language (`LHL.Core`), its notation, an interpreter, and
> a Hoare logic (`LHL.Hoare.Hoare`, helpers in `LHL.Hoare.HoareHelpers`):
> `HoareP F Γ P c Q` (from any state satisfying `P`, `c` cannot fault and
> every exit satisfies `Q`), one rule per command, derived rules, contract
> tables built from `Contract`s, the evaluation simp set `hoare_simp`, the
> tactics `hoare_vcg`/`hoare_while` and the finisher `hoare_arith`. Prove
> `ProgramProvable spec program`: a valid contract table and a derivation of
> `main`'s body. A proof of `_ok` may not mention `BigStep`, `Safe` or
> `ExactContracts`. If you need to execute a program, the
> interpreter `run` (`LHL.Interp.Sound`) is available.

Then the proof patterns below (same headings in every arm).

## Proof patterns (guidance, not lemmas)

1. **Open the goal.** Write `open LHL.Hoare in` on the line before
   `theorem`. Call-free code: `refine programProvable_of_main ⟨_, rfl,
   fun σ₀ hentry hpre => ?_⟩` (`rfl` finds `main`). With contracts:
   `programProvable_of_specs (specs := specs) hbodies ⟨_, rfl, fun σ₀ hentry
   hpre => ?_⟩`. The goal is `HoareP prog.table (specContracts prog.table
   specs) (fun σ => σ = σ₀) body (s.post σ₀)`. Entry state with arrays:
   `obtain ⟨gv, contents, rfl, hlen⟩ := hentry`.
2. **Choose the table.** List the contracts as `(name, Contract)` pairs
   (`Contract.returning` / `Contract.void`). `hbodies` proves each listed body
   from `fun σ => σ = calleeEntry i.1 proc i.2` toward `s.post i`
   (`rintro ⟨γ, vs⟩ hlen hpre` after `simp only [specs, specOf] at hs; split
   at hs`). Bodies may call each other and themselves.
3. **Straight-line code, backward.** `hoare_vcg` applies `strengthen` and the
   backward rule of every command (second command of a sequence first; a call
   through its callee's `Contract.returning`/`Contract.void`), stopping at
   loops; the last goal is the verification condition
   `∀ σ, σ = σ₀ → …`: `intro σ hσ; subst σ` keeps the name `σ₀` (`rintro σ
   rfl` replaces `σ₀` by `σ`), then `hoare_simp [...]` or `hoare_arith [...]`.
   By hand: one constructor per command (`.lassign fun σ hσ => ⟨v, by hoare_simp,
   post⟩`, `.store`, …), `.seq (R := mid) h₁ h₂` (a return of `c₁` owes the
   final post: `SeqPost R Q`), or `seq_ok` when `c₁` never returns.
4. **Evaluate** with `hoare_simp`: it evaluates expressions, guards and state
   updates on concrete syntax and decides `upd` on distinct names; add the
   spec's definitions and the facts at hand (`hoare_simp [hg, Mod.spec]`).
   Compound guards become propositions. An array read evaluates to
   `l[i]?.getD 0` once its bounds are known: give them, or use
   `hoare_simp_omega`, which also settles divisors and `if`s that follow
   linearly from the context. Specs write `σ.lv x`, `σ.gv g`, `σ.arr a`;
   the rules and `hoare_simp` write the same terms `σ.loc x`, `σ.glob.vars
   g`, `σ.glob.arrs a`, which `omega` takes for other variables: finish with
   `hoare_arith [h, …]` (every hypothesis and the goal in the rules'
   spelling, then `omega`, else `grind`), or `hoare_simp at h ⊢` first.
5. **Branches.** `hoare_bw` uses `ite_bw` (each branch under the guard's
   value); `ite_of_true`/`ite_of_false` when the precondition decides the guard;
   `.ite hguard h₁ h₂` by hand.
6. **Loops.** `hoare_vcg [I₁, …, Iₙ]`, one invariant per loop in program
   order (an outer loop before the loops of its body): the goals are, per
   loop, `∀ σ, Iₖ σ → ∃ bv, guard = .ok bv ∧ (bv = true → body pre) ∧
   (bv = false → what follows the loop)`, then the entry condition.
   `hoare_while I` does one loop, alone or heading a sequence, on a goal
   (the loop goal of a plain `hoare_vcg`). By hand: `while_inv I hinit
   hstep hbody`, `while_bw I`, `while_seq_bw I`.
   With a frame: `while_framed (fun σe σ => …) hinit hstep hbody` — the
   invariant names loop-entry values (`σe.loc x`) and leaves out whatever the
   loop does not write (`hag.loc (by decide)`, `hag.gvar rfl`, `hag.arr rfl`
   give it back; `while_framed_bw I` is its backward form). `seq_assoc'`
   regroups `c₁ ;; c₂ ;; loop` to cut before the loop; `while_unfold` peels
   one iteration.
7. **Calls and contracts.** In straight-line code `hoare_vcg` handles them;
   the condition then holds `prog.table p = some proc` (`hoare_simp
   [Prog.program, Program.table, tableOf, findProc]`). By hand:
   `lcall_returning (hs := rfl) fun σ hσ => ⟨vs, proc, by hoare_simp, rfl, rfl,
   pre, fun v γ' hpost => ...⟩`; `call_void`, `call_returning`, or
   `call_spec`/`lcall_spec` for any `Contract`. A contract may read its
   arguments as `args[k]?.getD 0`. To keep globals across a call, give the
   callee `Contract.framed vars arrs c`: `hoare_vcg` (or `*_framed`) hands
   the caller "every global outside `vars`, every array outside `arrs`, is
   unchanged".
8. **Recursion.** Nothing special: the recursive call uses the procedure's own
   contract from the table (`specContracts_valid` handles mutual recursion).
9. **Glue.** `consequence`/`strengthen`/`weaken`, `conj`/`forall_pre`,
   `exists_elim`/`disj`/`pointwise` (case splits on the precondition), `frame`
   and `frame_var` (facts about untouched variables).

## Workspace examples

- `LHL/Examples/HoareLoop.lean`

## Checks

`LHL/Tests/HoareScope.lean` (`lake build LHL.Tests.HoareScope`), through
`LHL/Tests/ArmScope.lean`. Every check is a `#guard_msgs`:

- the import closure of `LHL.Hoare.HoareHelpers` is exactly `Core`,
  `Notation`, `Interp.Sound`, `Lib.Data`, `Lib.Eval`, `Logic.Tables`, `Hoare.Hoare`,
  `Hoare.HoareHelpers`, and `LHL.Hoare.HoareSoundAndComplete` is not in it;
- `arms/hoare.json` lists exactly the core's `BigStep` family, `Safe` and
  `ExactContracts` with their equation lemmas (92 constants today);
- the 318 theorems written in the scope's modules (outside `Core` and
  `Interp.Sound`) take no semantic assumption;
- the 17 reference theorems (13 proofs, 4 refutations) and the worked
  example stay in the allowed modules, and the proof terms of their module mention no forbidden constant;
- negative tests: a proof through `programProvable_iff_holds` and a `BigStep`
  inversion, one through the metatheory alone, and one through
  `holds_of_hoare_discharged` are flagged by the layer check (the first also
  by the forbidden-constant rule); a proof with the helpers alone is not.

`LHL/Tests/HoareTactics.lean` tests `hoare_vcg [I₁, …]` (goals left, their
order, nested and sequenced loops, unused invariants), `hoare_while`,
`hoare_arith` and `while_framed_bw`.

`LHL/Tests/HoareAxioms.lean` audits the metatheory, the helpers and the
examples (standard axioms only). The `Holds`/`ProcHolds` forms of the
references and the mixing of methods are in `LHL/Examples/HoareMixed.lean`,
outside the arm.
