# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""A tiny library root and task for the harness tests (no Lean involved)."""

from __future__ import annotations

from pathlib import Path

from lhlrun.tasks import Task

TEMPLATE = """import LHL.Opsem
import LHL.Bench.Toy

namespace LHL.Task
open LHL

-- !task @start
theorem toy_ok : Holds toySpec toy := by
  sorry

theorem toy_not_ok : ¬ Holds toySpec toy := by
  sorry
-- !task @end

end LHL.Task
"""

SOURCES = {
    "LHL/Opsem.lean": "import LHL.Core\nimport LHL.Interp.Sound\n",
    "LHL/Interp/Sound.lean": "import LHL.Core\ntheorem run_sound : True := trivial\n",
    "LHL/Core.lean": "/- the trusted core -/\ninductive BigStep\n",
    "LHL/Bench/Toy.lean": "import Lean\nimport LHL.Core\ndef toy := 1\n",
    # Not imported by the template: must not reach the model.
    "LHL/Opsem/Examples.lean": "import LHL.Opsem\ntheorem reference_proof : True := trivial\n",
}

#: The answer a passing model writes.
PROOF = "theorem toy_ok : Holds toySpec toy := by\n  simp\n"


def solved(template: str = TEMPLATE) -> str:
    start = template.index("-- !task @start") + len("-- !task @start")
    end = template.index("-- !task @end")
    return template[:start] + "\n" + PROOF + template[end:]


def make_root(base: Path) -> tuple[Path, Task]:
    root = base / "root"
    for relative, text in SOURCES.items():
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    template = root / "tasks" / "toy" / "opsem" / "toy.lean"
    template.parent.mkdir(parents=True)
    template.write_text(TEMPLATE, encoding="utf-8")
    task = Task("toy", "toy", "opsem", template, ("toy_ok", "toy_not_ok"), "LHL.Bench.Toy")
    return root, task
