#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""sweep.py with SEVERAL clauses of a text made holes at once (README.md, 'Several holes at once').

Usage: as sweep.py's, with the same options:  python3 tools/sketch-sweep/multi.py --base PROGRAM --head PROGRAM --work DIR --jobs 12

Only the maker of sketches is replaced. For each clause i of a text, in the order of the text: clauses i and i+1; i and i+2; i, i+1 and i+2.
Only the texts that mention a dimension are taken: the aim is what is compared at a path constructor's faces.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from . import sweep
except ImportError:  # run by its path
    import sweep

paste_back = sweep.paste_back


def holes_of(source):
    """As sweep.holes_of. The 'line' of a sketch is ten times the line of its first clause, plus 0, 1 or 2 for which clauses go with it."""
    if "𝕀" not in source:
        return []
    text = paste_back.Text(source)
