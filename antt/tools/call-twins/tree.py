









                body += "\n" + lines[j]
                continue
                continue
                continue
                continue
                j += 1
                multi += 1
                not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip(" ")) > ind
                r"(?:^|(?<=[\s(]))" + re.escape(name) + r"(?=[\s)])", body
            ):
            ):
            body = ln[e + 3 :]
            clauses += n
            continue
            d += 1
            d -= 1
            e = top_eq(ln)
            files += 1
            if any(x.strip() for x in lines[i + 1 : j]):
            if not m or m.group(1) in RESERVED or m.group(1) in MARKS or e < 0:
            if not re.search(
            if not s or s.startswith("--"):
            ind = len(ln) - len(s)
            indented += ind > 0
            j = i + 1
            lines.insert(after_the_header(lines), Z)
            lines[i] = ln[: e + 3] + HEAD + ln[e + 3 :]
            m = re.match(r"^([^\s=:(){}]+)\s", s)
            n += 1
            name = m.group(1)
            open(p, "w", encoding="utf8").write("\n".join(lines))
            return i
            s = ln.lstrip(" ")
            while j < len(lines) and (
        elif c in ")}]":
        elif d == 0 and ln.startswith(" = ", i):
        for i, ln in enumerate(lines):
        if c in "({[":
        if n:
        if not f.endswith(".antt") or f.endswith(".core.antt"):
        lines = open(p, encoding="utf8").read().split("\n")
        n = 0
        p = os.path.join(d, f)
    "clauses",
    "files changed",
    "of which on an indented line",
    "| recursive clauses that run over several lines, left as they are",
    clauses,
    d = 0
    files,
    for f in fs:
    for i, c in enumerate(ln):
    from ..antt_words import MARKS, RESERVED
    from .twins import after_the_header
    from antt_words import MARKS, RESERVED
    from twins import after_the_header
    indented,
    multi,
    return -1
    shutil.rmtree(dst)
"""tree.py SRC DST
# (importing antt_words must leave no __pycache__ in the source tree)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
A clause counts as recursive if its right-hand side names its first word. So a clause of an infix operator, 'P ⊢ Q = …', is taken too where
A copy of a tree of libraries (say a folder that holds copies of lib/ and port/) in which EVERY one-line clause that has a recursive call,
at the top level or indented (under 'where', in a block), begins with an 'unfold … in': twins.py's mode U for whole libraries at once, so that real texts go down the road on which nothing is
carried from the reading of a clause as written. 'antt check' on a library of DST should say what it says of the one in SRC, with two
declarations more for each file changed. Prints how many files and clauses it changed.
def top_eq(ln):
except ImportError:  # run by its path
files = clauses = multi = indented = 0
for d, _, fs in os.walk(dst):
HEAD = "let zz00 : ZZ0 = unfold zzdd in zz0c in "
if os.path.exists(dst):
import os
import re
import shutil
import sys
print(
shutil.copytree(src, dst)
src, dst = sys.argv[1:3]
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
the right-hand side names P: that changes nothing of what it says. NOT REACHED: a clause that runs over several lines; those are counted."""
try:
Z = "data ZZ0 : Type 0 where\n  zz0c : ZZ0\n  zz1c : ZZ0\n\nzzdd : ZZ0 → ZZ0\nzzdd x = x\n\n"
