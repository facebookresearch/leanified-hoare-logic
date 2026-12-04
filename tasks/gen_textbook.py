#!/usr/bin/env python3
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
