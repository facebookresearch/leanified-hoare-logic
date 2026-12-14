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

"""The Lean environment of the grading executables (docs/PROTOCOL.md §3).

`lhl-elab` and `lhl-check` read the library through `LEAN_PATH` and the
toolchain through `LEAN_SYSROOT`; this module computes both for this
repository, and locates the executables and the arm files.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
BIN = REPO / ".lake" / "build" / "bin"
ARMS = REPO / "arms"


def toolchain_dir(repo: Path = REPO) -> Path:
    """`leanprover/lean4:v4.35.0` -> `~/.elan/toolchains/leanprover--lean4---v4.35.0`."""
    name = (repo / "lean-toolchain").read_text(encoding="utf-8").strip()
    mangled = name.replace("/", "--").replace(":", "---")
    return Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / mangled


def lean_env(repo: Path = REPO, base: dict[str, str] | None = None) -> dict[str, str]:
    """An environment with `LEAN_SYSROOT` and `LEAN_PATH` for `repo`'s build."""
    sysroot = toolchain_dir(repo)
    env = dict(os.environ if base is None else base)
    env["LEAN_SYSROOT"] = str(sysroot)
    env["LEAN_PATH"] = f"{repo / '.lake' / 'build' / 'lib' / 'lean'}:{sysroot / 'lib' / 'lean'}"
    return env


@dataclass(frozen=True)
class Arm:
    name: str
    scope: str
    path: Path


def load_arm(name_or_path: str, arms: Path = ARMS) -> Arm:
    """An arm by name (`arms/<name>.json`) or by path."""
    path = Path(name_or_path) if name_or_path.endswith(".json") else arms / f"{name_or_path}.json"
    data: object = json.loads(path.read_text(encoding="utf-8"))
    name = data.get("arm") if isinstance(data, dict) else None
    scope = data.get("scope") if isinstance(data, dict) else None
    if not isinstance(name, str) or not isinstance(scope, str):
        raise ValueError(f"{path}: not an arm file")
    return Arm(name=name, scope=scope, path=path)


_IMPORT = re.compile(r"^import\s+(\S+)\s*$", re.MULTILINE)


def infer_arm(template_text: str, arms: Path = ARMS) -> Arm:
    """The arm whose scope module the template imports."""
    imports = set(_IMPORT.findall(template_text))
    found = [a for a in (load_arm(str(p)) for p in sorted(arms.glob("*.json")))
             if a.scope in imports]
    if len(found) != 1:
        raise ValueError(f"the template imports {len(found)} arm scopes "
                         f"({[a.name for a in found]}); give --arm")
    return found[0]


def run(argv: list[str], cwd: Path, env: dict[str, str], timeout_s: float) -> int:
    """Run a grading executable; its outputs are files, not stdout."""
    return subprocess.run(argv, cwd=cwd, env=env, timeout=timeout_s,
                          capture_output=True, text=True).returncode
