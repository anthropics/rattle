#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Generate K renamed copies of a core-text file, side by side in one file — the workload's DEPTH ×
WIDTH knob for the parallel checker's measurements (bench/workload/README.md).
Copy 0 is the file itself; copy k renames every name the file declares (definitions,
sorts, constructors, records, record fields) by suffixing `·k`, so the copies are independent
"modules" with the original's internal dependency graph each: K × the items, K × the critical
paths side by side, realistic item costs. Names the file does not declare (the kernel's built-in
prelude, level variables, bound variables) are untouched; a bound variable that happens to share
a declared name would be renamed consistently within its copy, which is harmless.

    python3 gen/copies.py FILE K > CopiesK.core.antt

Nothing here is trusted: the output is checked like any other file, and `antt check` on it must
admit exactly K times what it admits on FILE (the measurements script asserts that).
"""

import re
import sys

# the core text lexer's identifier characters: everything but whitespace and these delimiters
# (crates/antt-text/src/lexer.rs, is_ident_char)
TOKEN = re.compile(r"[^\s(){}:;,.=→λ×⊔?|\[\]@↦∧∨⊤⊥⟨⟩]+")


def declared(src: str) -> set[str]:
    names: set[str] = set()
    in_block = (
        False  # inside a data/record 'where' block: indented 'name : …' lines declare
    )
    for line in src.splitlines():
        if not line.strip() or line.lstrip().startswith("--"):
            continue
        if line[0].isspace():
            if in_block:
                m = re.match(r"\s+(\S+)\s*:", line)
                if m:
