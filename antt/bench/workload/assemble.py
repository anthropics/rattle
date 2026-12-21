#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Assemble bench/workload/All.core.antt from the area files, and check that their copies of the
prefix agree (bench/workload/README.md, "Files").

Until antt has imports, every area file is self-contained: GroupoidLaws.core.antt begins with a
byte-for-byte copy of Path.core.antt, and Nat.core.antt's dependents (HLevels.core.antt, List.core.antt) with a
copy of Nat.core.antt, which itself begins with Path.core.antt. Each file's own section starts at its
header line '-- bench/workload/<Name>.core.antt'. All.core.antt is Path.core.antt followed by every other
file's own section, in the order below, so the whole dependency graph is checked once with no
definition repeated.

    python3 assemble.py          # write All.core.antt (and fail if a prefix copy has drifted)
    python3 assemble.py --check  # only check: the prefix copies agree (and All.core.antt, if
                                 # present, is up to date). All.core.antt is not committed.
"""

import sys
from pathlib import Path as P

HERE = P(__file__).resolve().parent
# (file, the file its prefix must equal); order = order of sections in All.core.antt
AREAS = [
    ("GroupoidLaws.core.antt", "Path.core.antt"),
    ("Nat.core.antt", "Path.core.antt"),
    ("HLevels.core.antt", "Nat.core.antt"),
    ("List.core.antt", "Nat.core.antt"),
]


def section(name: str) -> tuple[str, str]:
    """(prefix, own section) of an area file, split at its header line."""
    text = (HERE / name).read_text()
    marker = f"-- bench/workload/{name}"
    at = text.find(marker)
    if at < 0:
