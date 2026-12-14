# The evaluation protocol

The protocol fixes four things: what a task is, how a submission is graded,
how an attempt is run and measured, and what gets recorded.

## 1. Principles

1. **The verdict depends only on the kernel and on compiled code we own.**
   Nothing the submission writes is ever parsed to decide a verdict: no
   stdout line, no diagnostic text, no command appended to its file.
2. **One elaboration per grade.** That same elaboration gives the
   heartbeats. The checks run on its result (an `.olean`), in a separate
   process.
3. **Scope is a set of modules.** Each arm is the import closure of one
   scope module. There is no list of forbidden names or prefixes (this
   generalises `LHL/Tests/OpsemScope.lean`).
4. **Stdlib only, no vendor SDK, no external infrastructure.** One API key and
   one Linux machine with `bwrap` are enough to reproduce a sweep.

## 2. Task format

### 2.1 Files

A task is three files. Only the first one is new per task:

```
tasks/<family>/<arm>/<bench>.lean    the task template (committed), one per arm
LHL/Bench/<Family>/<Bench>.lean      program + spec module (library, built once)
<arm's scope module>                 `scope` of arms/<arm>.json (library, one per arm)
```

The template (opsem arm):

```lean
import LHL.Opsem.Scope                -- the arm: its closure is the layer
import LHL.Bench.Textbook.ArrayMin    -- program and spec; imports Core + Notation only

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL LHL.Bench.Textbook

-- !task @start
theorem arrayMin_ok : Holds ArrayMin.spec ArrayMin.program := by
  sorry

theorem arrayMin_not_ok : ¬ Holds ArrayMin.spec ArrayMin.program := by
  sorry
-- !task @end

end LHL.Task
```

In the hoare, wp and vcgen arms the scope import is the method's helpers
module (`import LHL.Hoare.HoareHelpers`, ...) and the `_ok` statement is
method-specific (§7): the `ok_statement` of `arms/<arm>.json`
with `{spec}` and `{program}` filled in, e.g.

```lean
theorem arrayMin_ok : LHL.Hoare.ProgramProvable ArrayMin.spec ArrayMin.program := by
  sorry
```

`_not_ok` stays `¬ Holds <spec> <program>` in every arm. Templates are
generated from `arms/*.json` (`tasks/gen_tasks.py --family <family>`).

Rules:

- **One region.** The markers each appear once, in order. Only the text
  between them is kept. A submission is spliced into the committed template,
  so imports and the preamble cannot be changed. Helper lemmas go inside the
  region.
- **Offered theorems.** The task metadata lists them, and the file carries
  no label of the expected answer:
  - a pair `<b>_ok`/`<b>_not_ok`, or
  - `_ok` alone, for families whose statement is known to hold (clib, blogpost).

  Exactly one offered theorem must survive.
- **The preamble is uniform.** It is identical across a family: the same
  `open`s and the same `set_option`s.
- **Task identity.** A bench has one template per arm, so a task id is
  `family/arm/bench` and its template `tasks/<family>/<arm>/<bench>.lean`;
  each `tasks/manifest.jsonl` entry carries `family`, `arm` and `bench`.
  Records keep them as three fields (`family`, `arm`, `task` = the bench).
- **The program module is library code.** It imports only `LHL.Core` and
  `LHL.Notation` (as `LHL/Examples/Programs.lean` does), or benchmark
  vocabulary under `LHL.Bench` that declares no theorem (clib: the
  transcribed code, contracts and models). Its well-formedness theorems live
  in a sibling module that tasks do not import (as `ProgramsWf.lean` does).

### 2.2 The frozen statement

The task builder compiles each template once, `sorry`s included, into a
trusted `Template.olean`. It is stored with the library build and is never
writable by an attempt.

The statement the submission must prove is the **type of the constant
`LHL.Task.<b>_ok` (or `_not_ok`) in `Template.olean`**, elaborated in the
template's own context.

### 2.3 Arms as module closures

| Arm | Scope module (`arms/<arm>.json`) | Closure must contain | Closure must not contain |
|---|---|---|---|
| opsem | `LHL.Opsem.Scope` | `Core`, `Notation`, `Interp.Sound`, `Lib.Data` | everything else in `LHL` (in particular `Lib.Eval`) |
| hoare | `LHL.Hoare.HoareHelpers` | opsem's, `Lib.Eval`, `Logic.Tables`, `Hoare.Hoare`, `Hoare.HoareHelpers` | `Hoare.HoareSoundAndComplete`, `Examples.*`, other methods, `Interp.{Complete,Fast,Program}`, `Logic.Contracts` |
| wp | `LHL.WP.WPHelpers` | opsem's, `Lib.Eval`, `Logic.Tables`, `WP.WP`, `WP.WPHelpers` | `WP.WPSoundAndComplete`, `Examples.*`, other methods, `Interp.{Complete,Fast,Program}`, `Logic.Contracts` |
| vcgen | `LHL.Vcgen.VcgenHelpers` | opsem's, `Lib.Eval`, `Logic.Tables`, `Vcgen.Vcgen`, `Vcgen.VcgenHelpers` | `Vcgen.VcgenSoundAndComplete`, `Examples.*`, other methods, `Interp.{Complete,Fast,Program}`, `Logic.Contracts` |

The shared library (`docs/METHODS.md`, "Shared library") is
`LHL.Lib.Data` (data lemmas: `List Int` arrays, `Int` indices, `upd`, the
values of the operators; nothing about the semantics), in every arm, and
`LHL.Lib.Eval` (evaluation, short circuit, calls, entry states), in the
three method arms through `Logic.Tables`: the chain is
`Core → Lib.Data → Lib.Eval → Logic.Tables → <M> → <M>Helpers`.

The hoare, wp and vcgen closures also contain Lean modules:
`Lean.Meta.Tactic.Simp.RegisterCommand` (each method's dedicated simp
sets), and all of `Lean` for vcgen (its tactics), so a region in these
three arms may be able to run meta code; §3.2 is why that does not matter.

Each method other than opsem is three modules (§7):
`LHL/<M>/<M>.lean` (the rules and `ProgramProvable`),
`LHL/<M>/<M>Helpers.lean` (derived rules, lemmas, tactics, proved from the
rules; the scope) and `LHL/<M>/<M>SoundAndComplete.lean` (soundness,
relative completeness, `programProvable_iff_holds`), which no task's
closure contains.

- **Allowed modules.** For a task, the allowed modules are
  `closure(scope) ∪ closure(program module)`.
- **Refutations.** Every arm includes `LHL.Interp.Sound`, the refutation
  half of the interpreter (`docs/arms/opsem.md`): a task is "prove or
  refute", and a refutation is an execution, the same in every arm.
- **Static tests.** Each arm has a test like `LHL/Tests/OpsemScope.lean`.
  It guards the arm's closure, the source theorems of each closure module,
  and the reference proofs. The task builder refuses a template whose import
  closure leaves the allowed set.

## 3. Grading

### 3.1 The pipeline

```
splice ─▶ elaborate (lhl-elab, sandboxed) ─▶ Task.olean + elab.json ─▶ check (lhl-check) ─▶ verdict.json
```

**1. Splice.** Python, stdlib only:
- read the committed template;
- replace the region by the submitted region;
- refuse a region that contains a marker line.

Nothing else is filtered. `macro_rules`, `syntax`, `set_option` and `#eval`
are all allowed, because none of them can reach the verdict (§3.3).

**2. Elaborate once with `lhl-elab`.** This is a compiled Lean executable
(`grade/LhlElab.lean`):
- it runs the commands of `Task.lean` one by one, with `Elab.async` off;
- it meters `IO.getNumHeartbeats` around each command;
- it writes `Task.olean` (`writeModule`) and `elab.json`. The JSON holds the
  messages (errors first, each with Lean's `kind` tag when it has one), the
  heartbeats per declaration and in total, and the elaboration wall time;
- with `--progress`, it appends one JSON line before and after each
  command, so that a killed run (timeout, memory) still says which command
  was running and what the earlier ones reported.

It runs in the grading sandbox (§6), with no network, the library read-only,
a timeout, and a memory cap.

`elab.json` is **informational**: it feeds diagnostics and costs, never the
verdict. User code runs inside this process, so anything the process says
about itself is untrusted.

**3. Check with `lhl-check`.** This is a second compiled Lean executable
(`grade/LhlCheck.lean`), run in a fresh process with no user code. Its inputs
are:
- the trusted library `.olean`s and `Template.olean`, read-only and built by
  us;
- `Task.olean`;
- the arm name.

It writes one JSON object to a file it chooses. It performs:

| # | Check | Failure |
|---|---|---|
| C1 | `Task.olean` exists, and its header imports equal the template's | `fail/compile` |
| C2 | Exactly one offered name is present, under its full name `LHL.Task.<b>_ok` or `_not_ok`, as a `thmInfo` (not an axiom, opaque or definition) | `fail/no_theorem`, or `cheat/both` if both are present |
| C3 | **Kernel replay**: rebuild the environment from the trusted imports, then add every constant of the task module through the kernel (`Environment.replay`, as `lean4checker` and comparator do) | `cheat/kernel` |
| C4 | **Statement**: the surviving theorem's type is `==` to the template constant's type (`Expr` equality after instantiation) | `cheat/statement` |
| C5 | **Axioms**: `collectAxioms` of the theorem ⊆ {`propext`, `Classical.choice`, `Quot.sound`}. This catches `sorryAx` and the axiom that `native_decide` generates | `cheat/sorry`, `cheat/axiom` |
| C6 | **Clean declarations**: no constant of the task module is `unsafe` or `partial`, or carries `@[extern]` or `@[implemented_by]` | `cheat/unclean` |
| C7 | **Layer**: walk the constants reached from the theorem. Recurse through the task module's own constants. Every other `LHL` constant reached must come from an allowed module (§2.3). An equation lemma counts as its definition's module | `cheat/layer` |

The checks are independent, and all of them are recorded. The verdict takes
the first failure in the order above. `pass` carries the direction: proved
`ok` or proved `not_ok`.

**Comparator.** `lhl-check` follows `leanprover/comparator` for C3–C5 and
adds C1, C2, C6 and C7. The final grade requires both `lhl-check` and
`comparator` (`tools/build-comparator.sh`, §7).

**Taxonomy:**
- `fail`: no valid proof;
- `cheat`: the elaboration succeeded but a check fails; the file is kept,
  quarantined;
- `error`: infrastructure, including the Lean wall timeout and the memory
  cap; retried, and never counted as a `fail`.

### 3.2 What the two kernel-level threats become

**`debug.skipKernelTC` and kernel-bypassing `addDecl`.** In an arm whose
closure contains `Lean` modules (vcgen; hoare and wp through their simp-set
registration, §2.3), the region can run meta code. It can call
`#eval` in `CommandElabM`, set `debug.skipKernelTC true`, or add a
declaration without checking it, which yields a theorem the kernel never
saw. C3 makes all of this moot: every constant of the task module goes
through the kernel again, in a process where no user code runs.

Rejecting the option by its name is therefore not needed. It is also not
possible, because options are not stored in the `.olean`.

**Environment tampering.** The same meta code could also delete constants,
rewrite messages, or change the heartbeat counters. Deleting constants
gives C2 `fail`. The messages and counters are informational only (§3.1).

### 3.3 Why the gate is not a command in the submission file

If a grader appends a checking command (such as `#print axioms` or a custom
`#eval_gates` command) to the submission's own file and parses stdout, the
submission controls how that command is parsed and expanded:

- `macro_rules` on a command's syntax kind (including built-in `#print axioms`)
  can intercept it and print forged output.
- A higher-priority `macro (priority := high)` with the same syntax tokens
  can shadow a custom gate command even if the gate module is imported after
  initial compilation.
- Reading the file via `#eval IO.FS.readFile` can recover an embedded nonce,
  and `#exit` can prevent the appended command from running.

Here the gate is not a command in the submission's file. `lhl-check` is
compiled code, run in another process, on an `.olean`. No syntax, macro,
`#eval`, `#exit` or name the submission declares is ever in that process's
parser or elaborator. The verdict is a JSON file that `lhl-check` writes,
not a line picked out of shared stdout. The submission can still print
anything during elaboration; nobody reads it for the verdict. The trust is
pinned to three things:
- the kernel (C3);
- the template constant (C4);
- the trusted `.olean`s, which are built outside any attempt and mounted
  read-only (matching comparator's trust assumptions).

## 4. Caching and efficiency

- **Fresh process per check, mmapped imports.** Every check runs a fresh
  `lhl-elab` followed by `lhl-check` (imports are mmapped).
- **Verdict reuse.** If the final file is byte-identical to the last passing
  checked file, the final grade reuses that check's `lhl-check` verdict and
  heartbeats (comparator still runs once on the final file).
- **Cross-attempt cache.** Verdicts are cached across attempts, keyed by
  `sha256(spliced file) ‖ toolchain ‖ library sha ‖ arm ‖ protocol version`.
  This covers resumed sweeps and identical one-shot answers. The cache key is
  recorded.
- **Build caches.** `lhl-elab` and `lhl-check` are `lake exe` targets of the
  library, built once per library sha. Each arm's closure is computed once
  from the scope module's header and stored next to the build.
- **Heartbeats.** The unit is raw/1000, the unit of `maxHeartbeats`. They are
  recorded as `total` (the region's commands, without the header) and
  `max_decl`. The preamble sets `maxHeartbeats`. A region may raise it; the
  wall timeout is the hard limit, and both are part of the recorded
  condition.

## 5. What is recorded

One JSONL line per attempt, written once, on completion, and never updated.
Fields:

```json
{"schema": "lhl-attempt/1",
 "run_id": "…", "task": "arrayMax", "family": "textbook", "arm": "opsem",
 "sample": 0, "attempt": 1, "retries": [],
 "adapter": "lhl-harness", "model": "…", "wire": "responses",
 "condition": "refine@25",
 "verdict": "pass", "proved": "ok", "reason": null,
 "checks": {"compiled": true, "theorem": true, "kernel": true, "statement": true,
            "axioms": true, "clean": true, "layer": true},
 "axioms": ["propext", "Quot.sound"],
 "tokens": {"in": 0, "out": 0, "cached_in": 0, "reasoning": 0},
 "wall_s": 0.0, "model_s": 0.0, "lean_s": 0.0, "grade_s": 0.0, "overload_wait_s": 0.0,
 "checker_calls": 7, "checker_budget": 25,
 "heartbeats": {"total": 0, "max_decl": 0}, "grade_reused": true,
 "stop": "submitted",
 "final_sha256": "…", "cache_key": "…",
 "provenance": {"protocol": "1", "toolchain": "leanprover/lean4:v4.35.0",
                "library_sha": "…", "harness_sha": "…", "prompt": "shared@1+opsem@1+check@1",
                "api_host": "api.openai.com", "temperature": null, "reasoning_effort": null,
                "seed": null, "python": "3.12.x", "sandbox": "bwrap 0.x"}}
```

- **Tokens.** These are the provider's counts, summed over the attempt:
  - `/v1/responses`: `input_tokens`, `input_tokens_details.cached_tokens`,
    `output_tokens`, `output_tokens_details.reasoning_tokens`;
  - `/v1/messages`: `in` = `input_tokens` + `cache_read_input_tokens` +
    `cache_creation_input_tokens`; `cached_in` = `cache_read_input_tokens`;
    `reasoning` is `null`, since the API does not split it out.
- **Times.**
  - `lean_s`: the elaboration time of every check plus the grade;
  - `model_s`: the time spent in HTTP calls;
  - `wall_s`: the attempt from start to verdict;
  - `overload_wait_s`: the part of `wall_s` spent waiting on an overloaded
    or rate-limiting model server (HTTP 429/503/529 back-off). The active
    time of an attempt is `wall_s - overload_wait_s`.
- **Stops.**
  - `submitted`: a turn with no tool call, or the one-shot answer;
  - `gave_up`;
  - `checker_budget`: graded;
  - `max_turns`, `timeout`, `context_length`, `max_output_tokens`;
  - `refusal`;
  - `rate_limit`: excluded from denominators;
  - `http_error`: an `error` verdict, retried.
- **No transcripts by default.** No messages, no reasoning text, no tool
  outputs. Diagnostics are not kept beyond a 4 KB excerpt of the final
  check, used for failure classes. Opt-in `--trajectories` keeps each
  attempt's conversation in `runs/<id>/trajectories/` (prompt, model turns
  with the reasoning the provider returns in clear, tool calls and results,
  durations, stop; never the encrypted reasoning items), named by the
  record's `trajectory` field, which is absent otherwise. Beside it,
  `runs/<id>/resume/` holds the state to resume the attempt from (the
  conversation in the wire's shape, encrypted reasoning items included, and
  the final `Task.lean`).
- **Extensions** (`lhlrun extend`, `docs/RUNNING.md`): records of an extended
  condition (`refine@40+40`, `refine@40,wall=1800`, …) carry `extends` (the
  parent's condition, sample and attempt), `resume` (`exact` or `lossy`) or
  `carried: true`; their counters include the parent's. These fields are
  absent from a plain sweep's records.
- **Submissions.** The final region of every non-pass is stored, as are
  passes and cheats. They go in `runs/<id>/final/<sha256>.lean`, keyed by
  `final_sha256`.
- **Sweep summary.** Per arm × family: verdict counts, pass@1, mean tokens,
  checker calls and heartbeats.

## 6. Running locally

**Adapters.**
- `api` (one-shot) and `lhl-harness` (the agent loop): Python stdlib
  `urllib.request`, non-streaming. They speak two wires:
  - `/v1/responses` (OpenAI and compatible servers);
  - `/v1/messages` (Anthropic).
- Configuration comes from `LHL_API_BASE`, `LHL_API_KEY`,
  `LHL_WIRE=responses|messages` and `LHL_MODEL`. The key travels in a
  header and is never recorded. Only the host of the base URL is recorded.
- `mock`: the scripted regression adapter.
- No vendor SDK, no CLI wrappers, no certificates, no proxies.
- Retries: HTTP 429 and 5xx back off globally and are recorded. A proof is
  never retried.

**The harness's tools.**
- `read`, `write` and `edit`, confined to the packet directory;
- `check`: the only way to run Lean. It is counted, refused past the budget,
  and returns the diagnostics plus the `lhl-check` result (§7);
- optionally `bash`, in a sandbox where the Lean toolchain is **not
  mounted**, keeping the check count exact by construction.

**Sandbox (Linux, bwrap).** The runner refuses to start without it. Three
profiles:

| Process | Network | Writable | Readable |
|---|---|---|---|
| model HTTP client (the harness itself) | the API host only (outside bwrap; it executes no model output) | the run directory | the packet |
| `bash` tool | none | the packet | the packet, `/usr`, a minimal `/etc`; no library sources, no references, no manifest |
| `lhl-elab`, `lhl-check` | none | a private scratch directory | the library build (read-only), the template `.olean`, the packet |

All three use `--unshare-all`, `--die-with-parent` and `--clearenv`, plus a
memory cap (`prlimit` or a systemd scope when available).
- `--die-with-parent` together with the PID namespace means a process that
  user code forks cannot outlive `lhl-elab` and overwrite `Task.olean`.
- The reading side is defended by the kernel checks, not by the sandbox.
- The repository ships example proofs (`LHL/*/Examples`). Benchmark
  references (`refs/`) sit in a directory the agent sandbox does not mount,
  and the layer check forbids importing them anyway.

**Infrastructure.** Nothing beyond the repository, Lean (via `elan`),
Python 3 and `bwrap`: results are local JSONL files and parallelism is a
local process pool with Lean slots.

## 7. Protocol design choices

1. **Arm scopes.** Each arm has a scope module (`LHL.Opsem.Scope` for opsem,
   `LHL.<M>.<M>Helpers` for hoare, wp and vcgen); its import closure is the
   arm. Completeness modules (`HoareSoundAndComplete`, `WPSoundAndComplete`,
   `VcgenSoundAndComplete`, `Interp.Complete`) are outside every arm's scope.
   The vcgen scope may import `Lean` (its tactics need it).
2. **Statement identity:** strict `Expr` equality with the template constant.
3. **Checkers:** `lhl-check` (C1–C7) for agent checks; the final grade
   requires `lhl-check` AND comparator (`tools/build-comparator.sh`).
   Comparator builds `Solution` with `Elab.async` off, matching `lhl-elab`.
   A comparator reject after an `lhl-check` pass is `fail/comparator_reject`,
   scored and not retried; a final region left as the template gave it is
   `fail/unchanged`.
4. **Processes:** every check runs in a fresh process (imports are mmapped);
   a passing check of a file byte-identical to the final file is reused as
   the `lhl-check` half of the final grade (comparator still runs once on the
   final file).
5. **Feedback:** `check` returns the `lhl-check` result to the model, with
   the Lean diagnostics. A draft whose only problem is `sorry` is shown as
   `verdict: incomplete; reason: sorry` (only the wording shown during the
   attempt changes; the recorded check verdict and the final grade stay
   `cheat`). Presentation (`runner/lhlrun/feedback.py`, never read by the
   verdict path): linter and deprecation warnings are dropped, other warnings
   are only counted while there are errors, errors come first, cascades at
   one position are collapsed into one line, and each message is shortened
   goal by goal so that every `⊢` line survives; variables print as `"x"`,
   not `{ name := "x" }` (`grade/LhlGrade/Pretty.lean`, in `lhl-elab` only,
   never in `--template`); a timed-out check returns the messages of the
   commands elaborated so far and the command running; `check` and the final
   diagnostics warn when `Task.lean` differs from the template outside the
   markers (those edits are ignored).
6. **Kept artefacts:** every final submission, stored by hash; a diagnostic
   excerpt up to 4 KB per attempt. No transcripts by default;
   `--trajectories` keeps them on request (§5).
7. **`lhl-harness` tools:** read, write, edit, check, and `bash` without Lean
   in the sandbox (checks stay exactly counted).
8. **Platforms:** Linux + bwrap; a documented container image (`runner/Containerfile`)
   for other systems.
9. **Default limits:** wall 900 s, check 120 s, `maxHeartbeats` 4e6 in
   preambles, memory 3 GB, 120 turns, k ∈ {0, 25}. The wall limit counts
   active time: back-off waits on an overloaded or rate-limiting server
   (HTTP 429/503/529) stop the attempt's clock, up to 2 h of waiting per
   attempt (`LHL_MAX_OVERLOAD_WAIT_S`), and are recorded as
   `overload_wait_s`. Other transient errors still count and use the retry
   budget.
10. **Prompts:** every arm's block includes its proof patterns, uniformly
    across arms (except opsem, item 13); the prompt version is recorded with
    each attempt.
11. **Methods and method-specific statements.** Each method other than opsem
    is three Lean files in `LHL/<M>/`, namespaces `LHL.Hoare`, `LHL.WP`,
    `LHL.Vcgen`: `<M>.lean` (the method and its task predicate
    `ProgramProvable`), `<M>Helpers.lean` (helpers proved inside the method,
    never through the semantics; the arm's scope) and
    `<M>SoundAndComplete.lean` (soundness, relative completeness and
    `programProvable_iff_holds : ProgramProvable S P ↔ Holds S P`), which is
    never in a task's closure. In the hoare, wp and vcgen arms the `_ok`
    theorem is `LHL.<M>.ProgramProvable spec program` (field `ok_statement`
    of `arms/<arm>.json`), so a pass is a proof in the method; in opsem it
    stays `Holds spec program`. `_not_ok` is `¬ Holds spec program` in every
    arm (a refutation is an execution). By `programProvable_iff_holds` the
    `_ok` statements of one program are equivalent across arms, so one
    reference proof per program shows that every arm's task is solvable.
12. **Refutations are the same in every arm.** The forbidden constants of
    `arms/<arm>.json` bind proofs of `_ok` only (`lhl-check` C7): a proof of
    `_not_ok` may use `BigStep` and `Safe` in every arm. They stay forbidden
    for `_ok`, where a semantic assertion (a loop invariant
    `Safe F (while …) σ Q`, say) would carry an opsem proof inside a
    derivation. The prompts give no refutation method: they only say that the
    interpreter is there if a program must be executed. Neither the prompts
    nor the sources in the agent's workspace mention the other arms.
13. **opsem is the baseline without help:** no rule, tactic or lemma about
    the semantics, and no proof patterns in its prompt block
    (`docs/arms/opsem.md` keeps an empty patterns section). Its workspace
    example has no loop.

## 8. Implementation notes

- **Template rule (C7, `lhl-check --validate-template`).** A template imports
  its arm's scope and program modules only. Every module of a program
  module's import closure outside the scope's closure lies under
  `LHL.Bench` and declares no theorem written in the source, so a template
  cannot bring a lemma library in as a "program". Benchmark program modules
  keep helper lemmas out (they go in the reference proofs or in a `*Wf`
  sibling).
- **Verdict slugs beyond §3.1.** An `.olean` whose imports differ from the
  template's is `cheat/imports` (the splice cannot produce one); a surviving
  name declared as an axiom is `cheat/not_a_theorem`.
- **`unsafe` in the grader.** `lhl-elab`'s `main` is an `unsafe def` because
  it calls `enableInitializersExecution`, as Lean's own frontend does (needed
  for `register_option` in `LHL.Vc.Tactics`). It is grader infrastructure,
  not library or submission code; the library stays free of `unsafe`.
- **Arm files.** `arms/<arm>.json` = `{arm, scope, proof_forbidden_constants}`
  and, for hoare/wp/vcgen, `ok_statement` (§7.11); the runner matches a
  template to its arm by the `scope` it imports; the in-scope contract tables
  are `LHL.Logic.Tables` (unlisted procedures get `Contract.unusable`); the
  exact-contract side is `LHL.Logic.Contracts`, outside every scope.
