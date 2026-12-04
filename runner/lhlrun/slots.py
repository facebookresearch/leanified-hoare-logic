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

"""Lean slots: a bound on grading processes running at once.

`LeanSlots(n, directory)` hands out one of `n` slot files under an exclusive
`flock`.  The locks are per open file, so they bound threads of one process
and every runner process of the user alike, and the kernel releases them
when a process dies.  Every sandboxed Lean process of a grade (`lhl-elab`,
`lhl-check`, comparator) holds a slot while it runs; model calls do not.
"""

from __future__ import annotations

import fcntl
import os
import time
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path


def default_count() -> int:
    env = os.environ.get("LHL_LEAN_SLOTS")
    if env:
        return max(1, int(env))
    return max(1, (os.cpu_count() or 4) // 4)


def default_dir() -> Path:
    return Path(os.environ.get("TMPDIR", "/tmp")) / f"lhl-{os.getuid()}" / "lean-slots"


class LeanSlots:
    def __init__(self, count: int | None = None, directory: Path | None = None, poll_s: float = 0.1) -> None:
        self.count = default_count() if count is None else max(1, count)
        self.directory = default_dir() if directory is None else directory
        self.poll_s = poll_s
        self.directory.mkdir(parents=True, exist_ok=True)

    @contextmanager
    def slot(self) -> Iterator[int]:
        """Block until a slot is free; yield its index."""
        while True:
            for i in range(self.count):
                f = open(self.directory / f"slot{i}", "a+")
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    f.close()
                    continue
                try:
                    yield i
                finally:
                    fcntl.flock(f, fcntl.LOCK_UN)
                    f.close()
                return
            time.sleep(self.poll_s)
