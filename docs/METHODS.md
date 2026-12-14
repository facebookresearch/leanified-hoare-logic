# Proof methods

Each method except opsem is three Lean files in its own directory:
`LHL/<M>/<M>.lean` (the method and the task predicate `ProgramProvable`),
`LHL/<M>/<M>Helpers.lean` (everything that helps prove programs with the
method, proved inside the method; the arm's scope) and
`LHL/<M>/<M>SoundAndComplete.lean` (the metatheory, with
`programProvable_iff_holds`; never in a task's import closure).

## Shared library

Lemmas every method needs about the same data live once, in namespace
`LHL.Lib`, as plain theorems with no attribute: each method tags the ones it
wants into its own simp set (`attribute [hoare_simp_set] LHL.Lib.getD_set …`),
and no global `@[simp]` is declared. The chain of imports is
`Core → Lib.Data → Lib.Eval → Logic.Tables → <M> → <M>Helpers`.

- `LHL/Lib/Data.lean` (imports `Core` only; in every arm, opsem included):
  - arrays as `List Int` in one normal form for a read, `l[i]?.getD 0`:
    `getD_set`, `getD_set_self`, `getD_set_ne`, `getD_set_toNat`,
    `set_getD_self`, `set_set_same`, `set_comm`, `ext_getD`,
    `mem_iff_getD`; the reads of `take`/`drop`/`replicate`/`append`/
    `reverse`/`map`; `sum_set`, `count_set`, `take_set*`, `drop_set*`,
    `reverse_set`, `map_set`; `take_succ_getD`, `sum_take_succ`,
    `count_take_succ`; `swap_perm`, `pairwise_iff_getD`;
  - `Int` indices: `toNat_add_nat`, `toNat_add_one`, `toNat_sub_one`, ...;
  - `upd`: `upd_same`, `upd_other`, `upd_upd_same`, `upd_comm`, `upd_eta`;
  - the operators: `intBinop_*`, `intCmp_*`, and the `Int` value of every
    bit-vector operator, comparison and cast (`val_ofVal`, `toInt_ofVal`,
    `bvUnop_*`, `bvBinop_*`, `bvCmp_*`, `ofVal_eq_zero_iff`): unsigned
    reading `a % 2 ^ w`, signed reading `a.bmod (2 ^ w)`.
- `LHL/Lib/Eval.lean` (in the hoare, wp and vcgen arms, not opsem): one
  evaluation equation per `Expr`/`BExpr` constructor (an in-bounds read is
  `evalExpr_aread_of_lt`, in the normal form above), the short-circuit
  lemmas (`evalBExpr_and_eq_true`, ..., `evalBExpr_or_defined`),
  `assignParams_cons'` (for every argument list), `assignParams_getElem`,
  and the entry-state lemmas `entry_loc`, `entry_length`, `entry_lengths`.
- `Contract.framed vars arrs c` (`LHL/Logic/Tables.lean`): `c` whose
  postcondition also says that every global scalar outside `vars` and every
  array outside `arrs` ends as the call's initial state had it;
  `Contract.post_of_framed`, `framed_var`, `framed_arr`, `framed_post_of`,
  `framed_mono`.

Tests: `LHL/Tests/Lib.lean` (every bit-vector lemma at least once, an
axiom audit of the whole library).

## Hoare

- `LHL/Hoare/Hoare.lean`: the judgment `HoareP F Γ P c Q` (one rule per
  command, postconditions over exits, calls through a contract table
  `Γ : Contracts`), `Valid F Γ` (every body derivable under `Γ`), and
  `ProgramProvable s prog`: some valid table under which `main`'s body is
  derivable from each entry state `σ₀` the precondition admits, toward
  `s.post σ₀`.
- `LHL/Hoare/HoareHelpers.lean` (scope of the hoare arm): the simp set
  `hoare_simp` for states and evaluation (`simp only` over the simp set
  `hoare_simp_set`, registered in `Hoare.lean`, into which the shared
  `LHL.Lib` evaluation and data lemmas are tagged, plus listed Lean core
  lemmas; no global simp attribute; array reads in the form
  `l[i]?.getD 0`, short-circuit guards as propositions, bit-vector
  operators as `Int` formulas) and
  `hoare_simp_omega` (the same, `omega` discharging side conditions),
  inversion lemmas, structural rules (consequence, conjunction,
  intersection, ∃-elimination, disjunction, pointwise, dead branches,
  sequence regrouping, loop unrolling), the frame rule and `while_framed`
  (invariant indexed by the loop-entry state, the loop's frame for free),
  total expressions, backward rules (calls through `Contract`s included),
  contract tables from `Contract`s and call rules (framed contracts
  included: the caller keeps what the callee does not write), constructors of
  `ProgramProvable`, and the tactics `hoare_bw`/`hoare_vcg`. Nothing in it
  uses soundness.
- `LHL/Hoare/HoareSoundAndComplete.lean`: `sound` (induction on the
  execution), `complete` under the exact contracts (induction on the
  command), `programProvable_iff_holds`, and the semantic discharge of
  contracts used to mix methods.
- Task statement: `LHL.Hoare.ProgramProvable {spec} {program}`
  (`arms/hoare.json`); `_not_ok` stays `¬ Holds`. Details:
  `docs/arms/hoare.md`.

## WP

Weakest preconditions as an inductive judgment. Three files, namespace
`LHL.WP`:

| File | Content | In tasks |
|---|---|---|
| `LHL/WP/WP.lean` | `WpD F Γ c Q σ` (from `σ`, `c` cannot fault and every exit satisfies `Q`; one rule per command and outcome, calls by the contract table `Γ`), `onOk`, `Valid`, `ProgramWp`, `ProcWp`, the task statement `ProgramProvable` | yes |
| `LHL/WP/WPHelpers.lean` | proved from the rules only: the state normal form (`σ.lv`/`σ.gv`/`σ.arr` unfold to the core's fields; `upd` on distinct names), the shared `LHL.Lib` evaluation and data lemmas tagged into its simp set (array reads in the normal form `l[i]?.getD 0`, operators as `Int` formulas), consequence, symbolic-execution steps, `ite_cases`, `whileInv`, the iff calculus (`WpD.*_iff`, one per command but `whileDo`, simp set `wp_calc`: symbolic execution by rewriting, and inversion), loops heading a sequence, the framed loop rule (`Agree`, `whileInv_framed`), unrolling (`while_unfold_iff`), conjunction, frame, `Contract` tables (`programProvable_of_specs`, `programProvable_of_noSpecs`) and call rules (also for `Contract.framed`: `call_framed`, `lcall_framed`), the method's simp sets `wp_simp_set` and `wp_calc` (registered in `WP.lean`, filled here; `wp_simp` is `simp only [wp_simp_set, <literal simprocs>]`; no global `simp` lemma) and the tactics `wp_eval [h, …] at h` (= `wp_simp`), `wp_vc` (= `wp_simp` with `wp_calc`), `wp_step [h, …]`, `wp_steps`, `wp_if h`, `wp_while I`, `wp_while_framed I`, `wp_call`, `wp_value`, `wp_guard`, `wp_eval_omega` | yes (the arm's scope) |
| `LHL/WP/WPSoundAndComplete.lean` | soundness against `Safe` (one induction on the run, under a table whose contracts are met by a derivation or semantically), relative completeness under the exact contracts (no well-formedness hypothesis), `programProvable_iff_holds`, mixed tables, calls through the body under the exact contracts | no |

The task statement:

```lean
def ProgramProvable (s : Spec) (prog : Program) : Prop :=
  ∃ Γ : Contracts, Valid prog.table Γ ∧ ProgramWp Γ s prog

theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P
```

`Valid prog.table Γ` asks every procedure body to derive its contract under
`Γ` (recursion: every contract is assumed at calls); `ProgramWp Γ s prog` asks
`main`'s body to derive `s.post σ₀` from every entry state `σ₀` admitted by
`s.pre`. `→` is soundness; `←` takes the exact contracts. Examples:
`LHL/Examples/WP.lean` (in the arm), `LHL/Examples/WPMixed.lean` (the `Holds`
corollaries and a mixed table). Arm definition: `docs/arms/wp.md`.

## Vcgen

- `LHL/Vcgen/Vcgen.lean`:
  - annotated commands `ACmd` and `annot` (invariants at loops, optional
    cuts at conditionals), and contracts by procedure (`Annots`,
    `annContracts`), with the arity check of the shared tables by default
    (`ProcAnn.arity`, `Contract.withArity`): a call passes as many
    arguments as the callee has parameters, and the body assumes it
    (`ProcVC`), so a contract need not state it;
  - the goal markers and position counters that name each condition after
    its command;
  - frames: the slots of the body (`entryFrame`) a loop does not write
    keep, in every iteration and on exit, their value at the loop's entry
    (`Frame (frameAfter U c V) σ σ'`, `σ` the loop's entry state),
    conjoined to its invariant; the slots neither branch of a cut writes
    keep their value from the conditional's entry. A loop havocs only what
    it writes, as in Boogie, Why3 and Dafny;
  - the generator `vcj` (continuation style, with joins `rel`), and
    `ProcsVC`, `MainVC`, `ProgramVC`, `AdaptVC`;
  - `ProgramProvable S P`: some annotations whose conditions hold
    (`ProcsVC P A` and `MainVC P A S invs cuts`);
  - the registered simp set `vc_simp_set`.
- `LHL/Vcgen/VcgenHelpers.lean` (scope of the vcgen arm):
  - evaluation and marker lemmas (bit-vector values as `Int` formulas,
    from `LHL.Lib`), the `&&`/`||` short-circuit normalisation; the list,
    index, `upd`, operator, parameter and entry-state lemmas are the shared
    ones of `LHL/Lib/Data.lean` and `LHL/Lib/Eval.lean`, tagged into
    `vc_simp_set` or given to `grind`; framed callee contracts
    (`Contract.framed`) give frame hypotheses at calls; `vcj_mono` (the consequence rule: the generator is
    monotone in its continuations); `ProgramProvable.of_main`,
    `MainVC.of_procVC` and `ProgramProvable.of_programVC` (`main` checked
    against its own contract: `ProgramVC` is a proof in the method);
  - the tactics:
    - `vc_gen` generates the conditions (every operator's `apply`
      unfolded, bit-vector ones included);
    - `vc_simp` is the method's simp set;
    - `vc_split` / `vc_intros` give one goal per condition, goals and
      hypotheses named by origin (`hentry`, `hpre` before the body); they
      rewrite, substitute and split only what they introduced, tracked by
      identity, never a hypothesis of the user's;
    - `vc_entry` adds the entry state's facts (locals `0`, array lengths);
    - `vc_arith` runs `omega` and `grind` conjunct by conjunct, each
      `grind` call with the same heartbeat cap.
  - Nothing in it uses soundness, and it declares no global `@[simp]`.
- `LHL/Vcgen/VcgenSoundAndComplete.lean`:
  - the reference generator `vc` and `vcj_iff`;
  - soundness (`vc_sound`, `holds_of_mainVC`, `procHolds_of_vc`);
  - frames along the join relation (`rel_same`, `rel_frame`), which
    completeness uses;
  - relative completeness under the exact contracts and the weakest
    invariants (`vc_complete`, `holds_iff`);
  - `programProvable_iff_holds`, with no well-formedness hypothesis.
- Task statement: `LHL.Vcgen.ProgramProvable {spec} {program}`
  (`arms/vcgen.json`). `_not_ok` stays `¬ Holds`. Details:
  `docs/arms/vcgen.md`.
