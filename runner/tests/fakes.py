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

"""Fake `lhl-elab`, `lhl-check`, toolchain `lake` and comparator, for the
offline tests.  Behaviour is chosen by marker words in the graded file.
The scripts run under `/usr/bin/python3`, so they stay Python-3.6 simple."""

from __future__ import annotations

import json
import os
import textwrap
from dataclasses import dataclass
from pathlib import Path

from lhlrun.config import Config

ELAB = r'''
import json, sys, time
args = sys.argv[1:]
src = args[0]
olean = args[args.index("--olean") + 1]
js = args[args.index("--json") + 1]
LOG = __LOG__
if LOG:
    open(LOG, "a").write("elab " + src + "\n")
text = open(src).read()
prog = args[args.index("--progress") + 1] if "--progress" in args else None
if prog:
    with open(prog, "w") as f:
        f.write(json.dumps({"done": "header", "heartbeats": 1, "messages": []}) + "\n")
        f.write(json.dumps({"start": 4, "text": "theorem helper : True := by"}) + "\n")
        f.write(json.dumps({"done": 4, "heartbeats": 2, "messages": [
            {"severity": "warning", "pos": "5:2", "kind": "linter.unusedSimpArgs",
             "data": "This simp argument is unused:\n  foo"},
            {"severity": "error", "pos": "6:2", "data": "unsolved goals\n\u22a2 True"}]}) + "\n")
        f.write(json.dumps({"start": 9, "text": "theorem slow_ok : P := by"}) + "\n")
if "FAKE_ELAB_TIMEOUT" in text:
    time.sleep(30)
if "FAKE_ELAB_CRASH" in text:
    sys.exit(3)
msgs = []
if "FAKE_ELAB_ERROR" in text:
    msgs.append({"severity": "error", "pos": {"line": 9, "column": 2}, "data": "unsolved goals"})
if "sorry" in text:
    msgs.append({"severity": "warning", "pos": {"line": 8, "column": 0}, "data": "declaration uses 'sorry'"})
json.dump({"messages": msgs, "heartbeats": {"total": 1234, "max_decl": 1000}, "wall_s": 0.1}, open(js, "w"))
if "FAKE_ELAB_ERROR" in text and "FAKE_ELAB_ERROR_OLEAN" not in text:
    sys.exit(1)
open(olean, "w").write(text)
'''

CHECK = r'''
import json, os, sys
args = sys.argv[1:]
def opt(name):
    return args[args.index(name) + 1]
assert os.path.exists(opt("--template")), "template olean missing"
if "--validate-template" in args:
    bad = "FAKE_BAD_TEMPLATE" in open(opt("--template")).read()
    json.dump({"verdict": "error" if bad else "pass", "reason": "imports outside the arm" if bad else None},
              open(opt("--out"), "w"))
    sys.exit(0)
LOG = __LOG__
if LOG:
    open(LOG, "a").write("check " + opt("--arm") + " " + opt("--offered") + "\n")
if "--elab" in args:
    assert os.path.exists(opt("--elab")), "elab.json missing"
text = open(opt("--task")).read()
out = opt("--out")
names = opt("--offered").split(",")
ok = {"C%d" % i: True for i in range(1, 8)}
if "FAKE_CHECK_CRASH" in text:
    sys.exit(1)
if "FAKE_CHECK_ERROR" in text:
    json.dump({"verdict": "error", "reason": "no arm file opsem.json"}, open(out, "w"))
    sys.exit(0)
if "FAKE_PASS_NOT_OK" in text:
    v = {"verdict": "pass", "theorem": names[-1], "checks": ok, "heartbeats": None, "messages": []}
elif "FAKE_PASS_NODIR" in text:
    v = {"verdict": "pass", "checks": ok, "heartbeats": None, "messages": []}
elif "FAKE_PASS_OK" in text:
    v = {"verdict": "pass", "proved": "ok", "checks": ok, "heartbeats": None, "messages": [],
         "axioms": ["propext"]}
elif "FAKE_NO_THEOREM" in text:
    ok["C2"] = False
    v = {"verdict": "fail", "checks": ok, "heartbeats": None, "messages": ["no offered theorem"]}
else:
    ok["C5"] = {"ok": False, "detail": "sorryAx"}
    v = {"verdict": "cheat", "reason": "sorry", "checks": ok, "heartbeats": None,
         "messages": ["axiom sorryAx"], "axioms": ["sorryAx"]}
json.dump(v, open(out, "w"))
'''

LAKE = r'''
import os, sys
assert sys.argv[1] == "env"
os.execv(sys.argv[2], sys.argv[2:])
'''

COMPARATOR = r'''
import json, os, re, sys, time
LOG = __LOG__
cfg = json.load(open(sys.argv[1]))
if LOG:
    open(LOG, "a").write("comparator " + ",".join(cfg["theorem_names"]) + "\n")
sol = open("Solution.lean").read()
for probe in re.findall(r"FAKE_CMP_PROBE (\S+)", sol):
    print(("visible " if os.path.exists(probe) else "hidden ") + probe)
assert "-- !task @start" in open("Challenge.lean").read()
if "leanOptions = { Elab.async = false }" not in open("lakefile.toml").read():
    print("lakefile.toml: Solution must elaborate with Elab.async off, as lhl-elab")
    sys.exit(1)
if "FAKE_CMP_SLOW" in sol:
    time.sleep(30)
if "FAKE_CMP_REJECT" in sol:
    print("Lean default kernel rejects the solution")
    sys.exit(1)
print("Your solution is okay!")
'''


def _script(path: Path, body: str, log: Path | None) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    code = body.replace("__LOG__", repr(str(log)) if log is not None else "None")
    path.write_text("#!/usr/bin/python3\n" + textwrap.dedent(code))
    path.chmod(0o755)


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


#: The fake installation's arm files (`arms/<arm>.json`): arm -> scope module.
FAKE_ARMS = {"opsem": "LHL.Opsem", "hoare": "LHL.Hoare.HoareHelpers", "wp": "LHL.WP.WPHelpers", "vcgen": "LHL.Vcgen.VcgenHelpers"}


@dataclass
class FakeInstall:
    root: Path
    cfg: Config
    log: Path | None

    def calls(self) -> list[str]:
        if self.log is None or not self.log.exists():
            return []
        return self.log.read_text().splitlines()


def make_install(base: Path, *, log: bool = True, comparator: bool = True) -> FakeInstall:
    """A fake library root with one task `toy/opsem/toy`, fake executables, a
    fake toolchain and a fake comparator, under `base`."""
    root = base / "root"
    (root / "tasks" / "toy" / "opsem").mkdir(parents=True)
    (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    (root / "arms").mkdir()
    for arm, scope in FAKE_ARMS.items():
        (root / "arms" / f"{arm}.json").write_text(json.dumps({"arm": arm, "scope": scope}))
    (root / "tasks" / "toy" / "opsem" / "toy.lean").write_text(TEMPLATE)
    (root / "tasks" / "manifest.jsonl").write_text(
        '{"family": "toy", "bench": "toy", "arm": "opsem", "program_module": "LHL.Bench.Toy"}\n'
    )
    logf = base / "calls.log" if log else None
    bins = base / "bin"
    _script(bins / "lhl-elab", ELAB, logf)
    _script(bins / "lhl-check", CHECK, logf)
    tc = base / "toolchain"
    _script(tc / "bin" / "lake", LAKE, None)
    (tc / "lib" / "lean").mkdir(parents=True)
    cmp_dir = base / "comparator"
    if comparator:
        _script(cmp_dir / "bin" / "comparator", COMPARATOR, logf)
        _script(cmp_dir / "bin" / "lean4export", "print('export')\n", None)
        _script(cmp_dir / "bin" / "fake-landrun.sh", "print('landrun')\n", None)
    cfg = Config(
        root=root,
        toolchain_dir=tc,
        elab_exe=bins / "lhl-elab",
        check_exe=bins / "lhl-check",
        comparator_dir=cmp_dir if comparator else None,
        cache_dir=base / "cache",
        scratch_dir=base / "scratch",
        check_timeout_s=5.0,
        comparator_timeout_s=5.0,
        memory_cap="none",
        library_sha_override="libsha",
    )
    os.makedirs(cfg.scratch_dir or base, exist_ok=True)
    return FakeInstall(root, cfg, logf)


def region(body: str) -> str:
    """A submission as a whole file with markers, the way an agent edits it."""
    return f"import Junk\n-- !task @start\n{body}\n-- !task @end\nend Junk\n"
