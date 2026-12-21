#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""verdicts.py ROOT LABEL [SET ...]: one row a group; counts by set.

A group is a declaration at several spellings that convert: names gNAME-spelling in one folder's text, the
spelling being what stands after the last '-'. A row: folder/gNAME, then ALL, NONE kind/kind, or TWO spelling=verdict ...
Rows go to ROOT/verdicts-SET-LABEL.txt; the printed line of a set is: n (declarations), groups, all, none, two, and lost (folders with no usable report).
The old kit's 'two' is this 'two' (a group with more than one status). A report is LOST if it is missing, does not parse, or holds no declarations or a stop,
unless known-empty.txt names the folder: those texts (mutated fixtures, one generated folder) are refused whole by trunk too, and stand there by name.
"""

import collections
import json
import os
import sys


def known_empty():
    f = os.path.join(sys.argv[1], "known-empty.txt")
    return set(open(f).read().split()) if os.path.exists(f) else set()


def read_report(f):
    """The report at f, or None if it is missing, does not parse, or holds no declarations, or stopped."""
    try:
        j = json.load(open(f))
    except Exception:
        return None
    return j if j.get("declarations") and not j.get("stopped") else None


def load(root, s, label):
    """{folder/name: (status, kind, message)} and the list of folders lost."""
    res, bad = {}, []
    R = os.path.join(root, s)
    ke = known_empty()
    for d in sorted(os.listdir(R)):
        f = os.path.join(R, d, label + ".json")
        if not os.path.isdir(os.path.join(R, d)):
            continue
        j = read_report(f)
        if j is None:
            if s + "/" + d not in ke or not os.path.exists(f):
                bad.append(d)
            continue
        for x in j["declarations"]:
            n = x["name"].split(".")[-1]
            e = (x.get("errors") or [{}])[0]
            res[d + "/" + n] = (
                x["status"],
                e.get("kind", ""),
                (e.get("message") or e.get("text") or "")[:400],
            )
    return res, bad


def groups(res):
    """{folder/gNAME: [folder/gNAME-spelling, ...]}, groups of two or more, members in the report's order."""
    G = collections.defaultdict(list)
    for k in res:
