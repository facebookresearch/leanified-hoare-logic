# Model proofs

Passing submissions written by models during sweeps, kept as examples of
what a model writes. They are not references: `refs/` holds one reference
per program (`docs/RUNNING.md`, §4), and `tools/check_refs.py` does not read
this directory.

A file is `model-proofs/<family>/<arm>/<bench>.<model>.lean`: the task
template with the model's final region between `-- !task @start` and
`-- !task @end`, unedited. A header comment, outside the region, names the
model, the condition, the arm prompt's release commit, and the attempt's
checks, turns, wall time and tokens. Grade one with

```
python3 -m lhlrun grade <family>/<arm>/<bench> model-proofs/<family>/<arm>/<bench>.<model>.lean
```

These files are records: they stay unedited and pass against the library
they were written for. When the library changes under them, a migrated copy
`<bench>.<model>.migrated.lean` beside the record makes only the mechanical
edits the change requires; its header names the change and counts the
changed lines of the region (`diff` against the record). The copies below
are for basic commands (`BCmd`, `CCmd.basic`, `Cmd.toC`, ed419bd326) and
the rule names without the `c` prefix (5bdb73cd74).

| File | Model | Lines | Checks | Wall | Passes at |
|---|---|---|---|---|---|
| `blogpost/conc-opsem/parallelQuickSort.claude-opus-5-5.lean` | Claude Opus 5.5 | 1,350 | 18 | 26 min | 45f09abc98 |
| `blogpost/conc-opsem/parallelQuickSort.claude-opus-5-5.migrated.lean` | (migrated) | 1,350, 32 changed | | | 5bdb73cd74 |
| `blogpost/conc-rg/parallelQuickSort.claude-opus-5-5.lean` | Claude Opus 5.5 | 934 | 14 | 18 min | 45f09abc98 |
| `blogpost/conc-rg/parallelQuickSort.claude-opus-5-5.migrated.lean` | (migrated) | 934, 16 changed | | | 5bdb73cd74 |

The records pass `lhl-check` and comparator with standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`): graded at d835a65f7, whose
library 45f09abc98 (the commit before basic commands) leaves unchanged.
At 5bdb73cd74 they fail to compile (`fail/compile`: unknown constant
`LHL.Conc.CCmd.cmd`, removed in ed419bd326). The migrated copies pass `lhl-check` at 5bdb73cd74, all checks, with
the same axioms (and `#print axioms` of `parallelQuickSort_ok` gives the
same three); comparator was not run on them, not being installed on the
machine that made them (`error/comparator_unavailable`).
