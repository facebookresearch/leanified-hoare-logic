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

"""Task builder: one committed task template -> its trusted grading artefacts.

    python3 grade/build_template.py TEMPLATE.lean --out DIR [--arm ARM]

Needs `lake build LHL lhl-elab lhl-check`.  Steps (docs/PROTOCOL.md §2.2,
§11):

1. `lhl-elab --template` compiles the template (its proofs are `sorry`)
   into `DIR/Template.olean` and lists the offered theorems with their
   types (`DIR/template.json`); a template with errors is refused;
2. `lhl-check --validate-template` checks it against the arm (given, or
   inferred from the scope the template imports): the scope is imported,
   every other import is a program module (its closure outside the scope's
   lies under `LHL.Bench` and declares no theorem);
3. `DIR/frozen.json` records the frozen statements: arm, offered names,
   pretty-printed types and type hashes, and the SHA-256 of the template
   source and of `Template.olean`, with the toolchain.

Templates are committed, trusted text: nothing here is sandboxed.  Exit
code 0 when the artefacts are written, 1 when the template is refused.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import leanenv  # noqa: E402

TIMEOUT_S = 600.0


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(template: Path, out: Path, arm_name: str | None = None) -> dict[str, object]:
    """Build and validate `template` into `out`; returns the frozen record.
    Raises `ValueError` with the reason when the template is refused."""
    text = template.read_text(encoding="utf-8")
    arm = leanenv.load_arm(arm_name) if arm_name else leanenv.infer_arm(text)
    env = leanenv.lean_env()
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lhl-template-") as tmp:
        work = Path(tmp)
        shutil.copy(template, work / "Template.lean")
        code = leanenv.run([str(leanenv.BIN / "lhl-elab"), "Template.lean", "--olean",
                            "Template.olean", "--json", "template.json", "--template"],
                           work, env, TIMEOUT_S)
        info = json.loads((work / "template.json").read_text(encoding="utf-8"))
        if code != 0 or not info.get("ok"):
            errors = [m["data"] for m in info.get("messages", []) if m.get("severity") == "error"]
            raise ValueError(f"{template} does not compile: {errors[:5]}")
        offered = info.get("offered", [])
        if not offered:
            raise ValueError(f"{template} offers no theorem (no `sorry` proof)")
        leanenv.run([str(leanenv.BIN / "lhl-check"), "--arm", str(arm.path), "--template",
                     "Template.olean", "--out", "valid.json", "--validate-template"],
                    work, env, TIMEOUT_S)
        valid = json.loads((work / "valid.json").read_text(encoding="utf-8"))
        if valid.get("verdict") != "pass":
            raise ValueError(f"{template} is not a valid {arm.name} template: {valid.get('reason')}")
        for name in ("Template.olean", "template.json"):
            shutil.copy(work / name, out / name)
    record: dict[str, object] = {
        "template": str(template),
        "template_sha256": sha256(template),
        "olean_sha256": sha256(out / "Template.olean"),
        "arm": arm.name,
        "scope": arm.scope,
        "offered": offered,
        "toolchain": (leanenv.REPO / "lean-toolchain").read_text(encoding="utf-8").strip(),
    }
    (out / "frozen.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return record


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("template", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--arm", default=None, help="arm name or arms/<arm>.json path")
    args = p.parse_args(argv)
    try:
        record = build(args.template, args.out, args.arm)
    except ValueError as e:
        print(f"refused: {e}", file=sys.stderr)
        return 1
    offered = record["offered"]
    names = [o.get("name") for o in offered if isinstance(o, dict)] if isinstance(offered, list) else []
    print(f"{args.template}: {record['arm']} template, offers {names} -> {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
