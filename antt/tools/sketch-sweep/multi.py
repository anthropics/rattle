











                found.append((spans[i][0] * 10 + k, punched(which)))
            continue
            continue  # a hole already
            if which[-1] < len(spans):
            out = out[:lo] + "?" + out[hi:]
        first, last = text.toks[clause.equals + 1], text.toks[clause.body_end - 1]
        for _, lo, hi in sorted((spans[k] for k in which), key=lambda s: -s[1]):
        for k, which in enumerate(((i, i + 1), (i, i + 2), (i, i + 1, i + 2))):
        if clause.equals + 1 >= clause.body_end:
        if first is last and first.text.startswith("?"):
        out = source
        return []
        return None
        return out
        spans.append((text.toks[clause.lo].line + 1, first.start, last.end))
    """As sweep.holes_of. The 'line' of a sketch is ten times the line of its first clause, plus 0, 1 or 2 for which clauses go with it."""
    clauses = [c for c, _, _ in paste_back.every_clause(paste_back.outline(text))]
    def punched(which):
    for clause in sorted(clauses, key=lambda c: c.lo):
    for i in range(len(spans)):
    found = []
    from . import sweep
    if "𝕀" not in source:
    if text.pairs is None:
    import sweep
    return found
    spans = []
    sweep.holes_of = holes_of
    sys.exit(sweep.main(sys.argv[1:]))
    text = paste_back.Text(source)
"""
"""sweep.py with SEVERAL clauses of a text made holes at once (README.md, 'Several holes at once').
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
def holes_of(source):
except ImportError:  # run by its path
if __name__ == "__main__":
import os
import sys
Only the maker of sketches is replaced. For each clause i of a text, in the order of the text: clauses i and i+1; i and i+2; i, i+1 and i+2.
Only the texts that mention a dimension are taken: the aim is what is compared at a path constructor's faces.
paste_back = sweep.paste_back
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
Usage: as sweep.py's, with the same options:  python3 tools/sketch-sweep/multi.py --base PROGRAM --head PROGRAM --work DIR --jobs 12
