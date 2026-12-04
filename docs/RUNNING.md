# Running the evaluation

How to grade submissions and run sweeps with the runner in `runner/`
(package `lhlrun`, Python stdlib only). The protocol itself is
`docs/PROTOCOL.md`.

Supported platform (PROTOCOL §10.8): **Linux with bubblewrap**, natively.
Other systems use the container image of `runner/Containerfile`.

## 1. Requirements

| Need | Why | Check |
|---|---|---|
| Linux, `bwrap` (bubblewrap) with unprivileged user namespaces | every Lean process runs sandboxed; the runner refuses to start without it | `bwrap --unshare-all --die-with-parent --ro-bind / / true` |
| a systemd user instance | the per-process memory cap (a cgroup, `MemoryMax`) | `systemd-run --user --scope -q -p MemoryMax=3G true` |
| Python ≥ 3.11 | the runner | `python3 --version` |
| `elan`, `git` | the Lean toolchain of `lean-toolchain`; building comparator | `elan --version` |
| network at setup | elan, GitHub (comparator) | |
| network at run time | the model API host only | |

## 2. Setup (native)

```sh
git clone <this repository> lhl && cd lhl
elan toolchain install "$(cat lean-toolchain)"
lake build LHL lhl-elab lhl-check          # the library and the two checker executables
tools/build-comparator.sh ~/comparator-435 # comparator + lean4export at the matching tag
```

`lake build LHL` builds the modules `LHL.lean` imports (the library, the
arms and the textbook family); the checkers read the `.olean` files under
`.lake/build`, which the grading sandbox mounts read-only. Rebuild after
any change to `LHL/`: the library sha is part of every cache key and of
each run's provenance.

**Benchmark families outside the default build.** The other families are
modules of the same `LHL` library that `LHL.lean` does not import; build a
family by name before grading its tasks:

| Family | Command | Modules |
|---|---|---:|
| svd (SV-COMP) | `lake build LHL.Bench.Svd` | 100 programs + 100 `Wf` |
| memsafe | `lake build LHL.Bench.Memsafe` | 380 programs + 380 `Wf` |
| blogpost (concurrent tasks) | `lake build LHLConc` | the `LHLConc` library (`concurrency/`), about a minute |

The svd `Wf` modules prove `WfProgram program` by `decide +kernel`, which
is memory-heavy on the largest programs: up to 9.4 GB (8.8 GiB) for one
Lean process (`XcspHaystacks09Wf`), and
`XcspHaystacks08Wf` above 5 GB too.
`lake build` runs one Lean process per core, so on a machine with many cores build module by
module, one Lean process at a time, under a memory cap:

```sh
systemd-run --user --scope -q -p MemoryMax=14G sh -c '
  for m in $(sed -n "s/^import //p" LHL/Bench/Svd.lean); do
    lake build -q "$m" || exit 1
  done && lake build LHL.Bench.Svd'
```

Measured (2026-11-28, Lean 4.35, library already built): 291 s wall for
the 316 modules one at a time (each step includes about 0.3 s of `lake`
start-up: the median module 0.5 s, the largest `Wf` 25 s), peak 5.6 GB. A plain
`lake build LHL.Bench.Svd` on a machine with enough memory for one Lean
process per core is faster.

The memsafe modules are larger (median about 60 KB, the largest 1.4 MB):
building the family took about 3 CPU hours (elaboration plus `WfProgram` by
`decide`), 24 minutes wall with 8 Lean processes, each under 3 GB. Build
it in batches of a few modules per `lake build` call to cap the number of
Lean processes, or one task at a time: `lake build LHL.Bench.Memsafe.T<id>Wf`
(seconds to a minute).

## 3. Configuration

Environment variables (all optional):

| Variable | Default | Meaning |
|---|---|---|
| `LHL_ROOT` | the repository holding `runner/` | library root |
| `LHL_TOOLCHAIN` | `~/.elan/toolchains/<lean-toolchain, mangled>` | toolchain directory (`bin/lake`, `lib/lean`) |
| `LHL_ELAB`, `LHL_CHECK` | `$LHL_ROOT/.lake/build/bin/lhl-elab`, `lhl-check` | checker executables |
| `LHL_COMPARATOR` | `~/comparator-435` | comparator build (`bin/comparator`, `bin/lean4export`, `bin/fake-landrun.sh`, `revision`) |
| `LHL_CACHE_DIR` | `$LHL_ROOT/runs/.cache` | verdict cache, built `Template.olean`s |
| `LHL_SCRATCH_DIR` | system temp | per-process scratch directories (deleted after use) |
| `LHL_MEMORY_MB` | 3072 | memory cap per Lean process |
| `LHL_MEMORY_CAP` | `auto` | `auto`/`systemd`: a cgroup per process; `none`: no per-process cap (see §6) |
| `LHL_CHECK_TIMEOUT_S` | 120 | wall limit of one `lhl-elab` or `lhl-check` |
| `LHL_COMPARATOR_TIMEOUT_S` | 600 | wall limit of one comparator run |
| `LHL_LEAN_SLOTS` | cores / 4 | grading processes at once, over every runner process of the user |
| `LHL_API_BASE`, `LHL_API_KEY`, `LHL_WIRE`, `LHL_MODEL` | | model access (PROTOCOL §6); the key is never recorded |

## 4. Commands

Run from `runner/` (or put `runner/` on `PYTHONPATH`):

```sh
cd runner
python3 -m lhlrun tasks --family textbook --arm opsem
python3 -m lhlrun check textbook/opsem/arrayMin my.lean    # one agent check: lhl-check verdict + diagnostics
python3 -m lhlrun grade textbook/opsem/arrayMin my.lean    # the final grade: lhl-check AND comparator
python3 -m lhlrun sweep --arms opsem,wp --families textbook --models MODEL \
    --samples 4 --k 0,25 --parallel 8 --lean-slots 16 --run-id textbook-2026-12
python3 -m lhlrun summary runs/textbook-2026-12
```

**An svd (SV-COMP) sweep.** The svd tasks import their program modules,
which `lake build LHL` does not build: build the family first (§2,
module by module under a memory cap), then sweep it like textbook; the
100 programs give 400 tasks over the four arms:

```sh
python3 -m lhlrun tasks --family svd --arm wp                   # 100 tasks per arm
python3 -m lhlrun sweep --arms opsem,hoare,wp,vcgen --families svd --models MODEL \
    --samples 1 --k 25 --parallel 8 --lean-slots 16 --run-id svd-2026-12
```

Every svd specification is assertion safety (`pre` and `post` are `True`):
`_ok` says that no run of `main` faults, `_not_ok` that one does.

**A clib sweep.** The clib family is in the default build (`lake build
LHL`). It has one task per procedure of five C libraries, with each
procedure's contract fixed by the library's contract table, plus one task
per driver's `main`. That
gives 106 tasks per arm, 424 over the four arms, `_ok` alone (every
statement holds):

```sh
python3 -m lhlrun tasks --family clib --arm wp                  # 106 tasks per arm
python3 -m lhlrun sweep --arms opsem,hoare,wp,vcgen --families clib --models MODEL \
    --samples 1 --k 40 --parallel 8 --lean-slots 16 --run-id clib-2026-12
```

The tasks are larger than textbook's. The wp references of the 100
procedures (`refs/clib/wp/`, each with the lemmas it uses) have a median
of 355 lines and a 90th percentile of 1,500; the largest, tinf's
`decode_trees`, has 4,200. The 6 `main` tasks are whole driver programs,
with references of 400 to 9,400 lines. Every reference grades within the
default limits, the slowest in about 70 s of Lean and 6 minutes of
comparator. At the default 900 active seconds, the largest tasks are
probably out of reach; `--wall-s` and `--max-turns` raise the limits (§4,
"Other limits").

**A blogpost sweep.** The blogpost family is a fixed list of 8 tasks,
`_ok` alone: the textbook's recursive quicksort `quickSortRec` in opsem
and vcgen, and three concurrent programs of `LHLConc`
(`concurrency/README.md`): the recursive parallel quicksort
`parallelQuickSort` and Dijkstra et al.'s on-the-fly garbage collector,
coarse (`gcCoarse`) and fine (`gcFine`), each in the arms `conc-opsem`
(`CHolds` from the definitions, `docs/arms/conc-opsem.md`) and `conc-rg`
(a rely-guarantee derivation, `docs/arms/conc-rg.md`). The concurrent
tasks import `LHLConc`, which `lake build LHL` does not build: build it
first. A sweep names the four arms; it plans the 8 tasks the family
poses, not 4 × 4. The budget is meant to be large enough for every task
(user decision); `--trajectories` keeps the state `lhlrun extend` resumes
from:

```sh
lake build LHL LHLConc lhl-elab lhl-check
python3 -m lhlrun tasks --family blogpost                       # the 8 tasks
python3 -m lhlrun sweep --arms opsem,vcgen,conc-opsem,conc-rg --families blogpost --models MODEL \
    --samples 1 --k 500 --wall-s 14400 --max-turns 2000 --trajectories --run-id blogpost-2026-12
python3 -m lhlrun extend runs/blogpost-2026-12 --from refine@500,wall=14400,turns=2000 \
    --k 1000 --wall-s 28800 --max-turns 4000                     # push the unfinished ones
```

Extension is the intended way to push the attempts that stop on a limit
(`checker_budget`, `timeout`, `max_turns`): they resume with their
conversation and `Task.lean` (§4, "Extending a run"). What still caps
such a run: the conversation is never compacted, so a long attempt ends
on the model's context window (`context_length`, which `extend` does not
resume) long before 2,000 turns; one turn's output is capped by
`LHL_MAX_OUTPUT_TOKENS` (16,000 by default on `/v1/messages`), so a long
proof is written in several `write`/`edit` calls; each tool result
returned to the model is cut at 50 KB (`read` takes an offset and a
limit); overload waits stop the clock up to `LHL_MAX_OVERLOAD_WAIT_S`
(2 h) per attempt. The references (`refs/blogpost/`; the conc-rg ones
are the proofs of `concurrency/LHLConc/Programs/`, 1,100 to 3,000 lines
in one region) grade in 5 to 7 s of `lhl-elab` and 14 to 16 s of comparator,
far inside the check (120 s) and comparator (600 s) limits.

- `TASK` is `family/arm/bench` from `tasks/manifest.jsonl`, or a template
  path (`tasks/<family>/<arm>/<bench>.lean`: the arm is the scope it
  imports, the family its grandparent directory). One bench has one
  template per arm.
- A submission is a whole file (only the text between `-- !task @start`
  and `-- !task @end` is kept) or a bare region.
- `grade` exits 0 on `pass`, 1 on `fail`/`cheat`, 2 on `error`.

`--adapter api` is one-shot: a single condition, `one-shot`, with checker
budget 0 (`--k` is ignored).

**Sweeps.** Each attempt runs in a pool of `--parallel` threads (the model
calls). The grading processes they start share `--lean-slots` slots
(`flock`ed files under `$TMPDIR/lhl-<uid>/lean-slots`, so concurrent runs
of one user share them too). An attempt whose verdict is `error`, or which
stopped on `rate_limit`/`http_error`/`harness_error`, is retried up to
`--retries` times (default 2); every try is its own record.

**Resuming.** Run the same command with the same `--run-id`: samples whose
last try is final are skipped; capped error samples stay capped unless
`--retries` is raised. A resume is refused if the protocol version,
toolchain, library sha or comparator revision changed (`--force`
overrides).

**Outputs** (`runs/<run_id>/`):

| File | Content |
|---|---|
| `provenance.json` | protocol, toolchain, library sha, runner sha, comparator and lean4export revisions, prompt-file hashes, Python, bwrap, the condition's limits, sweep arguments |
| `attempts.jsonl` | one write-once line per try (PROTOCOL §5), with a ≤ 4 KB diagnostics excerpt |
| `final/<sha256>.lean` | every final submission, by hash |
| `trajectories/<model>/<condition>/<arm>/<family>.<task>.s<sample>.a<attempt>.json.gz` | with `--trajectories` only: the attempt's conversation |
| `resume/…` (same names) | with `--trajectories` only: the state `extend` resumes from (wire-shaped conversation, final `Task.lean`) |

By default no transcripts are kept. `--trajectories` (on `run` and `sweep`)
keeps, per attempt, the prompt, every model turn (text, the reasoning the
provider returns in clear, tool calls with their arguments, usage), every
tool result as the model saw it with its duration, and the stop; the
encrypted reasoning items are not kept. The record names the file in its
`trajectory` field. To read one:

```sh
python3 -m lhlrun show runs/<run_id> --task arrayMax --arm wp   # every attempt of that task
python3 -m lhlrun show runs/<run_id>/trajectories/.../x.json.gz --full --prompt
```

Long blocks are clipped to 2000 characters unless `--full`; the prompt is
shown with `--prompt`.

**Other limits.** `--wall-s S` and `--max-turns N` (on `run` and `sweep`)
replace the defaults (900 active seconds, 120 turns) and are named in the
condition (`refine@200,wall=3600,turns=600`); they are not announced to the
model.

**Extending a run** (more checks, time or turns, without rerunning):

```sh
python3 -m lhlrun extend runs/<run_id> --from refine@40 --k 80              # refine@40+40
python3 -m lhlrun extend runs/<run_id> --from refine@40 --wall-s 1800       # refine@40,wall=1800
python3 -m lhlrun extend runs/<run_id> --from refine@40 --k 80 --include-submitted
```

Every sample of `--from` gets one record under the extended condition. An
attempt that stopped on a limit (`checker_budget`, `timeout`, `max_turns`),
did not pass and has checks left is resumed: the conversation continues,
with its `Task.lean` and its counters (checks, turns, tokens, times are
cumulative). A raised check budget is announced to the model in a user
message, since the prompt announced the old one; more time or turns are not.
`--include-submitted` also resumes attempts that ended on their own without
a pass, with a notice that the file does not pass yet. Every other sample is
carried unchanged (`carried: true`), so `summary` gives pass@1 at the new
limits over all samples. Records name their parent (`extends`) and how they
were resumed (`resume`): `exact` from the resume state that `--trajectories`
stores under `runs/<run_id>/resume/` (the conversation in the wire's shape,
encrypted reasoning items included), or `lossy` from the trajectory alone
(no reasoning items) for runs recorded before resume states existed.
Rerunning the command skips samples already extended.

### Tasks and reference proofs

Templates and the manifest are generated, then committed, one family at
a time (`--family textbook` or `svd`; `tasks/gen_textbook.py` is
`tasks/gen_tasks.py --family textbook`):

```sh
python3 tasks/gen_tasks.py --family svd            # tasks/svd/<arm>/<bench>.lean + tasks/manifest.jsonl
python3 tasks/gen_tasks.py --family svd --check    # exit 1 if a committed file is stale
python3 tasks/gen_tasks.py --family svd --build --jobs 4
```

The programs of a family are the non-`Wf` modules its index imports
(`LHL/Bench/Textbook.lean`, `LHL/Bench/Svd.lean`): after programs are
added to the index, rerun the generator (and `--build`). The bench name
is the module name with its first letter lowered (`LHL.Bench.Svd.LoopsSimple3A`:
bench `loopsSimple3A`, task `svd/wp/loopsSimple3A`). The two families
share the template shape; the preamble differs only in the namespace it
opens (`open LHL LHL.Bench.Textbook`, `open LHL LHL.Bench.Svd`).

Everything arm-specific comes from `arms/<arm>.json`: the scope module
imported by the template (`scope`, also how a template given by path is
matched to its arm) and the `_ok` statement (`ok_statement`, with `{spec}`
and `{program}` filled in; `Holds {spec} {program}` when absent, as in
opsem). `_not_ok` is `¬ Holds <Mod>.spec <Mod>.program` in every arm.

`--build` runs `grade/build_template.py` on every template (compile with
`sorry`, validate against the arm) and leaves `Template.olean`,
`template.json` and `frozen.json` under `.lake/build/tasks/` (with the
library build, not committed). It then writes the committed
`tasks/<family>/statements.jsonl`: per task, the offered theorems with
their frozen types (pretty-printed) and type hashes, and the toolchain, so
a library change that alters a statement shows in the diff. `--check`
compares it too when every artefact is present and up to date, and
otherwise prints `statements: not checked (...)`. A template builds in
about 2 seconds: the svd templates (632 of them then) took 2.5 minutes wall with
`--jobs 4` (2026-11-29, family modules already built), under 1.6 GB.

Reference proofs are regions in `refs/<family>/<arm>/<bench>.lean`, outside
every sandbox the agent sees. One reference per program, in any one arm,
graded against that arm's template (user decision, 2026-11-27; for
textbook the shortest of the opsem, wp and vcgen references written for all
83 was kept, the others are in git history). The `_ok` statement is
arm-specific (`Holds` in opsem, `LHL.<M>.ProgramProvable spec program` in
hoare, wp and vcgen: the `ok_statement` of `arms/<arm>.json`), but the
library proves `LHL.<M>.programProvable_iff_holds : ProgramProvable S P ↔
Holds S P` for each method (in `LHL/<M>/<M>SoundAndComplete.lean`, outside
every task's closure), so the `_ok` statements of one program are
equivalent across arms, `_not_ok` is `¬ Holds` everywhere, and one
reference per program still shows that every arm's task is solvable. `tools/check_refs.py [--family F] [--arm A]
[--bench B] [--jobs N≤4] [--no-cache] [--complete]` grades each one with the final grade
(`lhl-check` AND comparator) and checks that it proves the expected theorem
(`_ok` or `_not_ok` as recorded in `refs/<family>/expected.json`,
or `_ok` for a family without one): one line per reference, a summary, exit 1 on any failure or
on two references of one program (`--complete`: also on a program without
one).
For svd, `refs/svd/` holds 8 references (one `_ok` and one `_not_ok` per
arm, on small programs) that check the pipeline end to end; the other 92
programs have none yet (`tools/check_refs.py --family svd`: 8 ok, about
2 minutes with `--jobs 2 --no-cache`).

## 5. What runs where

| Process | Network | Writable | Readable |
|---|---|---|---|
| runner, model HTTP client | the API host | `runs/`, cache | everything (it executes no model output) |
| `lhl-elab` (elaborates the submission) | none | one fresh scratch directory | library build (`.lake/build`), toolchain, `Template.olean` |
| `lhl-check` (C1–C7, no user code) | none | one fresh output directory | the same, plus a read-only copy of `Task.olean` |
| comparator (final grade) | none | one fresh project directory | the library package only (`LHL/`, `LHL.lean`, `concurrency/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.lake`; not `refs/`, `runs/`, `tasks/`), toolchain, comparator build |
| harness `bash` tool | none | the packet | the packet, `/usr` (with any `lean`/`lake`/`elan` under it replaced by `/dev/null`, `lean*` directories by an empty tmpfs), a minimal `/etc`; no toolchain |

All use `bwrap --unshare-all --die-with-parent --new-session --clearenv`
and a fresh `/tmp`. Comparator's own build step runs under its no-op
`landrun` shim, confined by our bwrap only; the `lhl-check` half of the
verdict does not depend on it.

## 6. Memory caps

Each sandboxed Lean process runs in its own systemd user scope with
`MemoryMax=$LHL_MEMORY_MB` (a cgroup v2 limit on the whole process tree);
exceeding it kills the process and the attempt gets an `error` verdict,
which is retried.

Resource limits (`ulimit -v`, `prlimit --as`, `prlimit --data`) are **not
offered**. Lean maps `.olean` files into memory and starts a pool of worker
threads with large stacks, so its address space and private data size are
far above its resident memory, and scale with the number of cores. On a
192-core machine, with `import LHL.Opsem` and a one-line file:

| Limit | Result |
|---|---|
| `prlimit --as=3072M` | aborts at start-up: `failed to create thread: Resource temporarily unavailable` |
| `prlimit --data=3072M` | aborts at start-up, same message |
| `prlimit --as=8192M` | runs |

Such a limit either kills healthy runs or caps nothing.

**Without a systemd user instance** (some containers, minimal systems),
`LHL_MEMORY_CAP=auto` refuses to run. Set `LHL_MEMORY_CAP=none`, and cap the
runner as a whole from outside, for example with a container's `--memory`.
Size that limit as roughly `lean slots × 3 GB + 1 GB`. Without per-process
caps, one runaway elaboration can take the whole budget; the kernel's OOM
killer then ends it, and the attempt is graded `error` and retried. The
setting is recorded in `provenance.json` (`limits`, `sandbox`).

## 7. Container

For systems without native bwrap, use `runner/Containerfile`. It contains:
- Debian with bubblewrap and Python 3;
- elan with the toolchain of `lean-toolchain`;
- the library and the checker executables, built;
- comparator, built with `tools/build-comparator.sh`.

Build it from the repository root; this needs network for elan and GitHub:

```sh
podman build -f runner/Containerfile -t lhl-runner .      # or: docker build -f ...
```

bwrap inside the container needs to create user namespaces and to mount
`/proc`. Container runtimes block both by default, so relax them:

```sh
podman run --rm --security-opt seccomp=unconfined --security-opt unmask=ALL \
  --memory 16g --cpus 8 \
  -e LHL_API_BASE -e LHL_API_KEY -e LHL_WIRE -e LHL_LEAN_SLOTS=4 \
  -v "$PWD/runs:/home/lhl/lhl/runs" \
  lhl-runner sweep --arms opsem --families textbook --models MODEL --samples 1 --k 25

docker run --rm --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
  --security-opt systempaths=unconfined --memory 16g ... lhl-runner ...
```

If bwrap still fails, use `--privileged` as a last resort. The runner
probes bwrap at start and stops with its error message, so a sweep never
runs unsandboxed. The image sets `LHL_MEMORY_CAP=none`, so `--memory` is
the only memory limit (§6).

The image has not yet been built or run in this repository's CI.

## 8. Troubleshooting

| Symptom | Cause |
|---|---|
| `refusing to run: bwrap cannot create a sandbox` | user namespaces disabled (`sysctl kernel.unprivileged_userns_clone`, AppArmor `unprivileged_userns` restrictions) or container options (§7) |
| `refusing to run: no systemd user instance` | no user systemd: see §6 |
| every grade is `error/template_build` | `lhl-elab` not built (`lake build lhl-elab lhl-check`) or `LHL_ELAB` wrong |
| `error/comparator_unavailable` | `LHL_COMPARATOR` does not hold `bin/comparator` |
| `fail/comparator_reject` after a checker pass | a disagreement between `lhl-check` and comparator: scored as `fail`, not retried, never cached; investigate the stored final file (a known cause: a tactic near a heartbeat budget leaving different goals open in the two builds) |
| `fail/unchanged` | the final region is the template's (e.g. a stop on `max_output_tokens` before any edit) |
| resume refused | the library, toolchain, protocol or comparator changed since the run started |
