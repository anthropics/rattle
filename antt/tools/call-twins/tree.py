#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""tree.py SRC DST

A copy of a tree of libraries (say a folder that holds copies of lib/ and port/) in which EVERY one-line clause that has a recursive call,
at the top level or indented (under 'where', in a block), begins with an 'unfold … in': twins.py's mode U for whole libraries at once, so that real texts go down the road on which nothing is
carried from the reading of a clause as written. 'antt check' on a library of DST should say what it says of the one in SRC, with two
declarations more for each file changed. Prints how many files and clauses it changed.

A clause counts as recursive if its right-hand side names its first word. So a clause of an infix operator, 'P ⊢ Q = …', is taken too where
the right-hand side names P: that changes nothing of what it says. NOT REACHED: a clause that runs over several lines; those are counted."""

import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import MARKS, RESERVED
    from .twins import after_the_header
except ImportError:  # run by its path
    from antt_words import MARKS, RESERVED
    from twins import after_the_header

src, dst = sys.argv[1:3]
Z = "data ZZ0 : Type 0 where\n  zz0c : ZZ0\n  zz1c : ZZ0\n\nzzdd : ZZ0 → ZZ0\nzzdd x = x\n\n"
HEAD = "let zz00 : ZZ0 = unfold zzdd in zz0c in "


def top_eq(ln):
    d = 0
    for i, c in enumerate(ln):
        if c in "({[":
            d += 1
        elif c in ")}]":
            d -= 1
        elif d == 0 and ln.startswith(" = ", i):
            return i
    return -1


if os.path.exists(dst):
    shutil.rmtree(dst)
shutil.copytree(src, dst)
files = clauses = multi = indented = 0
