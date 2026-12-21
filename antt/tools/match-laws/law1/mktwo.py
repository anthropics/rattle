#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""mktwo.py ROOT LABEL [SET ...]: THE VERDICT HALF, SORTED. For each group at two verdicts under LABEL, and each refused member r beside the first admitted member a, it appends to the sister set
SET.conv.LABEL (which mkconv.py has just written; one run of antt then serves both halves):
  lawt<N>  the identity function from a's whole type to r's: are the two one type?
  lawy<N>  A HYBRID, where the two signatures differ both beneath a formal V, hcom, box, cap, vin or vproj and outside those forms: r's own text under a new name, with a's spelling put at the places BENEATH those forms,
           so that r's spelling stands only outside them. Refused: the places outside suffice for the refusal: a PLAIN failure. Admitted: the refusal needs the places beneath: K3.
  lawz<N>  a control on the hybrid: the identity from a's whole type to the hybrid's.
and writes two-index.json beside each text. sorttwo.py reads the reports."""

import collections
import copy
import difflib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .mkconv import (
        PRELUDE,
        TOK as WTOK,
        indent,
        known_names,
        norm,
        read_defs,
        shape,
    )
    from .sets import SETS
    from .verdicts import groups, load, row
except ImportError:  # run by its path
    from mkconv import PRELUDE, TOK as WTOK, indent, known_names, norm, read_defs, shape
    from sets import SETS
    from verdicts import groups, load, row

TOK = re.compile(r"[()\[\]{},;.]|[^\s()\[\]{},;.]+")
FORMAL = set("V hcom box cap vin vproj".split())  # 1.3's list; coe is not on it


def heads(B):
    """for each token: the heads of the groups that enclose it"""
    st, out = [[None]], []
    for t in B:
        if t in "([{":
            st.append([None])
        elif t in ")]}":
            if len(st) > 1:
                st.pop()
        elif t in ("→", "↦", ";", "=", ","):
            st[-1][0] = None
        elif st[-1][0] is None and t != ".":
            st[-1][0] = t
        out.append(set(x[0] for x in st if x[0]))
    return out


def hybrid(sa, sr, own=None):
    """(tag, r's signature with a's spelling at the places beneath formal forms). A place counts as beneath only if one of the two spellings there names an OWN binder of the declaration (own; None: any):
    a witness is wanted only where a part spells a variable that a step removes; a part over Γ or closed terms alone is no excuse. 'An own binder' is the nearest that a walk over text can come to that."""
    ma, mr = list(TOK.finditer(sa)), list(TOK.finditer(sr))
    A, B = [m.group(0) for m in ma], [m.group(0) for m in mr]
    HA, HB = heads(A), heads(B)
    ops = [
        (i, j, k, l)
        for t, i, j, k, l in difflib.SequenceMatcher(
            None, A, B, autojunk=False
        ).get_opcodes()
        if t != "equal"
    ]
    und = [
        bool(
            ((HB[k] if k < len(HB) else set()) | (HA[i] if i < len(HA) else set()))
            & FORMAL
        )
        and (own is None or bool(set(A[i:j] + B[k:l]) & own))
        for i, j, k, l in ops
    ]
    tag = "same" if not ops else "all" if all(und) else "mixed" if any(und) else "none"
    s = sr
    for (i, j, k, l), u in sorted(zip(ops, und, strict=False), key=lambda x: -x[0][2]):
        if not u:
            continue
        ta = sa[ma[i].start() : ma[j - 1].end()] if j > i else ""
        if l > k:
            s = s[: mr[k].start()] + ta + s[mr[l - 1].end() :]
        else:
            p = mr[k].start() if k < len(mr) else len(s)
            s = s[:p] + ta + " " + s[p:]
    return tag, s


def balanced(s):
    st = []
    for t in TOK.findall(s):
        if t in "([{":
            st.append(t)
        elif t in ")]}":
            if not st or "([{".index(st.pop()) != ")]}".index(t):
                return False
    return not st


def main():
    root, label = sys.argv[1:3]
    for s in sys.argv[3:] or SETS:
        res, bad = load(root, s, label)
        by = collections.defaultdict(list)
        for g, ks in groups(res).items():
            if row(g, ks, res)[0] == "TWO":
                by[g.split("/")[0]].append((g, ks))
        c = collections.Counter()
        for f, gl in sorted(by.items()):
            src = os.path.join(root, s, f)
            dst = os.path.join(root, "%s.conv.%s" % (s, label), f)
            text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
            lines, defs = read_defs(text)
            known = known_names(text)
            out, idx, n = [], [], 0
