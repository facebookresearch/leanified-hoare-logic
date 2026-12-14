# AGENTS.md

The gate is CI (`.github/workflows/ci.yml`): run its `lean` and `runner` steps before you
open a pull request. The benchmark targets (`LHL.Bench.Svd`, `LHL.Bench.Memsafe`) are opt-in;
build the ones you touch.

Files under `tasks/`, `refs/` and `runner/tests/e2e/` are task templates and reference
regions: tests and graders read their exact text and line numbers, so edit them only on purpose.

