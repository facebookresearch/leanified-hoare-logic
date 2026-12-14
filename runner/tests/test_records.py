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

import json
import tempfile
import unittest
from pathlib import Path

from lhlrun import records
from lhlrun.records import AttemptRecord, RecordError, Tokens


def rec(**kw: object) -> AttemptRecord:
    base: dict[str, object] = dict(run_id="r1", task="toy", family="toy", arm="opsem", model="m",
                                   verdict="pass", proved="ok", stop="submitted")
    base.update(kw)
    return AttemptRecord(**base)  # type: ignore[arg-type]


class RecordsTest(unittest.TestCase):
    def test_write_once_and_fields(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            r = rec(final_text="theorem toy_ok : True := trivial\n", tokens=Tokens(10, 5, 2, None),
                    diagnostics="é" * 5000, heartbeats={"total": 3, "max_decl": 2})
            records.write(run, r)
            lines = (run / "attempts.jsonl").read_text().splitlines()
            self.assertEqual(len(lines), 1)
            d0 = json.loads(lines[0])
            self.assertEqual(d0["schema"], "lhl-attempt/1")
            self.assertEqual(list(d0)[:4], ["schema", "run_id", "task", "family"])
            self.assertEqual(d0["tokens"], {"in": 10, "out": 5, "cached_in": 2, "reasoning": None})
            self.assertNotIn("final_text", d0)
            self.assertLessEqual(len(d0["diagnostics"].encode()), 4096)
            stored = run / "final" / f"{d0['final_sha256']}.lean"
            self.assertEqual(stored.read_text(), "theorem toy_ok : True := trivial\n")
            for key in ("verdict", "proved", "reason", "checks", "axioms", "wall_s", "model_s", "lean_s",
                        "grade_s", "checker_calls", "checker_budget", "heartbeats", "grade_reused", "stop",
                        "cache_key", "provenance", "retries", "adapter", "wire", "condition", "sample", "attempt"):
                self.assertIn(key, d0)
            self.assertIn("python", d0["provenance"])
            with self.assertRaises(RecordError):
                records.write(run, rec())
            records.write(run, rec(sample=1, verdict="fail", proved=None))
            self.assertEqual(len(records.read(run)), 2)

    def test_validation(self) -> None:
        for bad in (dict(verdict="maybe"), dict(stop="bored"), dict(proved=None),
                    dict(final_text="a", final_sha256="0" * 64)):
            with self.subTest(bad=bad), tempfile.TemporaryDirectory() as d, self.assertRaises(RecordError):
                records.write(Path(d), rec(**bad))

    def test_excerpt_utf8(self) -> None:
        s = records.excerpt("ab" + "é" * 10, 5)
        self.assertEqual(s, "abé")
        self.assertEqual(records.excerpt("short"), "short")

    def test_summary(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            records.write(run, rec(sample=0, checker_calls=4, heartbeats={"total": 10, "max_decl": 5}))
            records.write(run, rec(sample=1, verdict="fail", proved=None, checker_calls=2))
            records.write(run, rec(sample=2, verdict="error", proved=None, stop="http_error"))
            records.write(run, rec(sample=3, verdict="fail", proved=None, stop="rate_limit"))
            records.write(run, rec(sample=2, attempt=2, verdict="pass", proved="ok"))
            s = records.summarize(run)["opsem/toy/m/"]
            self.assertEqual(s["attempts"], 4)  # sample 2 counts its retry only
            self.assertEqual(s["verdicts"], {"pass": 2, "fail": 2, "cheat": 0, "error": 0})
            self.assertAlmostEqual(s["pass@1"], 2 / 3)
            self.assertEqual(s["mean_heartbeats"], 10)


if __name__ == "__main__":
    unittest.main()
