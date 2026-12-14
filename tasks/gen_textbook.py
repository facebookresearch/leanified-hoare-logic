#!/usr/bin/env python3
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

"""Generate the textbook task templates: `tasks/gen_tasks.py --family textbook`.

    python3 tasks/gen_textbook.py [--check] [--build [--jobs N] [--force]]

Kept because every textbook template names it in its first line; the
generator, its options and its rules are those of `tasks/gen_tasks.py`.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_tasks  # noqa: E402

if __name__ == "__main__":
    sys.exit(gen_tasks.main(family="textbook"))
