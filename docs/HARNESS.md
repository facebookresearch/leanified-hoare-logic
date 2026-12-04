# Running models: `lhl-harness` and `api`

How to run the benchmarks against a model with your own API key, and what
each attempt leaves behind. The protocol itself is `docs/PROTOCOL.md`; the
code is `runner/lhlrun/{models,harness,oneshot,prompts}.py`.

## Adapters

| Adapter | What the model gets | Lean runs |
|---|---|---|
| `lhl-harness` | an agent loop with tools `read`, `write`, `edit`, `bash`, and `check` when the budget `k > 0` | only through `check`, counted, at most `k` |
| `api` | one request, no tools; the answer's last ```` ```lean ```` block is the submission | none before the grade |
| `mock` | no model: `$LHL_MOCK_DIR/<family>/<arm>/<bench>.lean` (or the untouched template) is the submission | none before the grade |

Every attempt ends with one final grade (`lhl-check` and comparator,
PROTOCOL §10 decision 3).

## Requirements

Linux with `bwrap` (bubblewrap), Python 3.11 or newer (standard library only),
Lean through `elan`, and the grading executables built:
`lake build lhl-elab lhl-check`, plus comparator (`tools/build-comparator.sh`).
The runner refuses to start without a working `bwrap`. Installation, the
container image, sweeps and resuming are in `docs/RUNNING.md`; this page is
about the model side.

## Configuration

Everything comes from the environment. The key is read when a request is
sent, travels in a header, and is never written anywhere; of the base URL
only the host is recorded.

| Variable | Meaning | Default |
|---|---|---|
| `LHL_API_KEY` | API key (`Authorization: Bearer` on `responses`, `x-api-key` on `messages`) | none |
| `LHL_WIRE` | `responses` (OpenAI `POST /v1/responses`) or `messages` (Anthropic `POST /v1/messages`) | `responses` |
| `LHL_MODEL` | model id, as the API expects it (`run --model` overrides) | required |
| `LHL_API_BASE` | base URL, ending in `/v1` | `https://api.openai.com/v1` or `https://api.anthropic.com/v1` |
| `LHL_REASONING_EFFORT` | `reasoning.effort` (responses) or `output_config.effort` (messages) | unset: the model's default |
| `LHL_MAX_OUTPUT_TOKENS` | `max_output_tokens` (responses) or `max_tokens` (messages) | unset (responses); 16000 (messages, where it is required) |
| `LHL_THINKING` | messages only: the `thinking` object, as JSON, sent verbatim (`{"type": "adaptive"}`) | unset |
| `LHL_THINKING_BUDGET` | messages only: shorthand for `{"type": "enabled", "budget_tokens": N}`, for models that still take a budget | unset |
| `LHL_TEMPERATURE` | `temperature` | unset |
| `LHL_CLIENT_CERT` | PEM with a client certificate and key, for gateways using mutual TLS | unset |
| `LHL_CA_FILE` | CA bundle verifying the server | system default |
| `LHL_MAX_OVERLOAD_WAIT_S` | total waiting on HTTP 429/503/529 per attempt; these waits do not count against the wall limit | 7200 |
| `LHL_MOCK_DIR` | answers of the `mock` adapter | unset |

`https_proxy`/`http_proxy` are honoured as Python's `urllib` does.

### OpenAI (or an OpenAI-compatible server)

```sh
export LHL_API_KEY=sk-...                    # your key; never recorded
export LHL_WIRE=responses
export LHL_MODEL=<model id>
export LHL_REASONING_EFFORT=high             # optional
cd runner
python3 -m lhlrun run --arm opsem --family textbook --budget 25 --samples 1
python3 -m lhlrun run --arm opsem --family textbook --adapter api   # one-shot
python3 -m lhlrun sweep --arms opsem,wp --families textbook --models <model id> --k 0,25
```

A server that speaks `/v1/responses` (vLLM, a local gateway) works the same
with `LHL_API_BASE=http://host:port/v1`. Reasoning items are replayed verbatim
on every turn; the client does not set `store`, so the server's default
applies.

### Anthropic

```sh
export LHL_API_KEY=sk-ant-...
export LHL_WIRE=messages
export LHL_MODEL=<model id>                  # the provider's model id
export LHL_REASONING_EFFORT=high             # output_config.effort
cd runner
python3 -m lhlrun run --arm opsem --family textbook --budget 25
```

Requests carry `anthropic-version: 2026-10-21`. On that version the API
refuses `temperature`, so leave `LHL_TEMPERATURE` unset. Current models think
adaptively whatever the request says, and their depth is the effort; set
`LHL_THINKING_BUDGET` only for a model that still accepts
`budget_tokens`. Each request carries a top-level
`cache_control: {"type": "ephemeral"}`, so each turn reads the prefix the
previous one cached. Assistant turns, thinking blocks included, are sent back
exactly as received.

### From Python

```python
from lhlrun import harness, records, tasks
from lhlrun.config import Config
from lhlrun.grade import Grader

cfg = Config.from_env()
task = tasks.load_task(cfg.root, "textbook/arrayMax")
record = harness.run_attempt(task=task, arm="opsem", model="<model id>",
                             wire="responses", checker_budget=25,
                             grader=Grader(cfg), run_id="my-run")
records.write(cfg.root / "runs" / "my-run", record)
```

`run_attempt` also takes `adapter="api"` or `"mock"`, a `limits=Limits(...)`,
and an explicit `model_cfg=ModelConfig(...)`.

## The agent loop

1. A private temporary workspace gets `Task.lean` (the template) and copies of
   the library sources the template imports (the import closure under `LHL.`:
   the arm's scope modules and the program module), plus the arm's worked
   examples: the files `docs/arms/<arm>.md` lists under `## Workspace
   examples` (that section is not prompt text), with the modules they import
   that the workspace lacks. Nothing else.
2. The model sees the system prompt and a user message holding `Task.lean`
   and the list of those sources, one line each (the first sentence of the
   module's leading comment), then the worked examples, listed the same way;
   it reads them with `read`. Each reply's tool
   calls run in order; their results go back in the next request. A reply
   without a tool call submits.
3. Tools:
   - `read(path, offset?, limit?)`, `write(path, content)`,
     `edit(path, old_text, new_text)`: confined to the workspace; `edit` needs
     `old_text` to occur exactly once.
   - `check()`: sends the region of `Task.lean` to the grader's agent check
     and returns its verdict, failing checks, checker messages and Lean
     diagnostics (decision 5), shaped by `lhlrun/feedback.py`: no linter or
     deprecation warnings, errors first and other warnings only counted
     while there are errors, cascades at one position on one line, each
     message within 6000 characters cut goal by goal so that every `⊢`
     line stays (long hypotheses keep their head; `⟨… …⟩` markers say what
     was cut), and a line when `Task.lean` differs from the template
     outside the markers. A timed-out check gives the messages of the
     commands finished and the line of the command that was running.
     Counted; the call after the `k`-th ends the
     attempt. A file whose markers are broken is refused without running Lean
     and without counting. Absent when `k = 0`.
   - `bash(command, timeout?)`: runs in bwrap with no network, the workspace
     writable, `/usr` and a minimal `/etc` readable, no Lean toolchain and no
     library (decision 7), under the memory cap.
4. `Task.lean` as left is graded once.

Tool results are capped at 50 KB (the tail for `bash`, the head otherwise);
`check` shapes its Lean messages to fit within 40 000 characters first.

### Limits (decision 9)

| Limit | Default |
|---|---|
| wall clock per attempt | 900 s |
| one Lean run in a check or grade | 120 s (grader, `LHL_CHECK_TIMEOUT_S`) |
| model turns | 120 |
| checker budget `k` | 25 (`--budget`; 0 disables `check`) |
| one `bash` call | 120 s |
| memory | 3 GB (`bash`, and the grader's `LHL_MEMORY_MB`) |

### Stops

| `stop` | When | Graded |
|---|---|---|
| `submitted` | a reply without a tool call (or the one-shot answer) | yes |
| `checker_budget` | a `check` after the last one | yes |
| `max_turns` | 120 replies | yes |
| `timeout` | the wall clock ran out | yes |
| `context_length` | the API reports the prompt too long | yes |
| `max_output_tokens` | the reply was cut at the output limit | yes |
| `refusal` | the model or a safety filter declined | yes |
| `rate_limit` | HTTP 429 past the retries | no: verdict `error` |
| `http_error` | another HTTP or transport failure past the retries | no: verdict `error` |

After `max_output_tokens`, `refusal`, `context_length` and `timeout`, the
final file is graded as it stands and the stop is recorded beside the verdict.
`error` verdicts are infrastructure: the runner retries them and they never
count as `fail`. A grader exception is not caught: it is a bug, not a verdict.
The harness never emits `gave_up` (the enum value exists in `records.STOPS`
only); a model that gives up simply replies without a tool call.

### Retries

HTTP 408, 429, 5xx (529 included), timeouts, dropped connections and
unreadable bodies are retried, up to 8 times, with exponential backoff
(2 s doubling, capped at 60 s, jittered) or the server's `Retry-After`. A
429 pauses every attempt in the process. A retry is not attempted if it
would leave less than 30 s of the attempt's wall clock. Each retry is logged
(logger `lhlrun.models`) and counted by the client; the record does not
carry them yet (its `retries` field is the sweep's history of retried
attempts). Context
overflows and other 4xx are never retried: the same bytes would fail again.
A proof is never retried.

## Prompts

The system prompt is three blocks, the same for every task:

1. shared rules: the markers, one surviving offered theorem, the kernel
   checks;
2. the arm block, read from `docs/arms/<arm>.md`: the blockquote under the
   heading starting `## What the model is told`, then the section starting
   `## Proof patterns` (decision 10: every arm's block includes its proof
   patterns). A missing document or section is an error before any request;
3. the mode: the tools and the budget `k`, or the one-shot answer format.

The task goes in the user message: `Task.lean` and the template's library
sources, inlined in one-shot mode, listed by path with one line each for the
agent (which reads them from its workspace). The record's `provenance.prompt` is
`<arm>/<mode>[@k<k>]:<12 hex>`, the hex being the start of the SHA-256 of the
system prompt: two attempts with the same value saw the same instructions.

## What is recorded

One JSONL line per attempt in `runs/<run_id>/attempts.jsonl` (PROTOCOL §5,
`lhlrun/records.py`), written once:

- identity: `run_id`, `task`, `family`, `arm`, `sample`, `attempt`,
  `adapter`, `model`, `wire`, `condition` (`refine@k`, or `one-shot`);
- outcome: `verdict`, `proved`, `reason`, `checks`, `axioms`, `stop`,
  `heartbeats`, `grade_reused`, `final_sha256`, `cache_key`;
- cost: `tokens` (`in`, `out`, `cached_in`, `reasoning`), `wall_s`,
  `model_s` (time inside HTTP requests), `lean_s` (every check plus the
  grade), `grade_s`, `checker_calls`, `checker_budget`; `retries` lists the
  earlier attempts of the same sample that the sweep retried;
- `diagnostics`: at most 4 KB of the final grade's messages (or of the HTTP
  error that ended the attempt);
- `provenance`: protocol, toolchain, library and harness commits, prompt
  version, API host, temperature, reasoning effort, Python, bwrap version.
- `trajectory` (only with `--trajectories`): the path, relative to the run
  directory, of the attempt's conversation (`lhlrun/trajectory.py`: prompt,
  model turns with clear reasoning, tool calls and results with durations,
  stop; schema `lhl-trajectory/1`, gzipped JSON). Read it with
  `python3 -m lhlrun show` (docs/RUNNING.md).
- `extends`, `resume`, `carried` (only on the records of `lhlrun extend`):
  the attempt continued, how it was resumed, or that its outcome is copied.

Tokens are the provider's counts summed over the attempt's requests:

| Field | `/v1/responses` | `/v1/messages` |
|---|---|---|
| `in` | `input_tokens` | `input_tokens + cache_read_input_tokens + cache_creation_input_tokens` |
| `cached_in` | `input_tokens_details.cached_tokens` | `cache_read_input_tokens` |
| `out` | `output_tokens` | `output_tokens` |
| `reasoning` | `output_tokens_details.reasoning_tokens` | `null` (included in `out`, not reported apart) |

The final submission (the region of `Task.lean`, or the one-shot answer's) is
stored as `runs/<run_id>/final/<final_sha256>.lean`.

Not recorded: the key, the base URL beyond its host, messages, reasoning or
thinking text, tool calls and their results, the workspace (deleted after
the attempt).

## Tests

```sh
cd runner && python3 -m unittest discover -s tests -t .
```

Offline: fake servers for both wires, a stub grader, and the bwrap `bash`
tool when `bwrap` is installed.
