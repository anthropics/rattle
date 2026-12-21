#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""migrate.py [--abbrev-users pub|abbrev] [--dry-run] ROOT < OUTPUT-OF-antt-check

Mends the texts that antt now refuses: something private where other modules can come to see it. That is the body of an 'abbrev pub' or
'unfoldable pub' definition, what unfolds in it, and the signature of a 'pub' declaration.
It reads antt's own refusals from standard input ('antt check' run in ROOT), and edits the files that they name, which are relative to ROOT.

For each refusal it takes one of the ways out that the refusal names:
  * the refusal offers the 'unfolding' line of the definition that shows the names, or of its 'mutual' block: the names go onto it.
    They then unfold wherever it does, and nowhere else.
  * it does not (an 'abbrev', which a line would seal): each private definition is marked 'pub' (or 'abbrev', with --abbrev-users abbrev, where
    the refusal offers that).
    'pub' changes what can be named and nothing that is checked. 'abbrev' makes the definition unfold everywhere, which can break or slow what rests on it.
  * an 'unfold … in' opens what the line does not: the names go onto the line. MIND: that seals an 'abbrev' that had no line.
Which way is right is the author's to say: read the diff. Run 'antt check' again afterward, and the tool again, until nothing is refused: a refusal lists the
names of one definition at a time, and what is put on a line is held to the rule in its turn.
A private definition of ANOTHER file (a module above) is not mended: "the signature of p was not found", and the tool exits 1.

--self-test runs the tool on texts of its own."""

import os
import re
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import ANY_MARKS, MARKS
except ImportError:  # run by its path
    from antt_words import ANY_MARKS, MARKS

# (antt writes 'FILE:L:C: Scope: in `x`: …' or '… (in `x`)'; Rattle's driver writes 'FILE:L:C: error: `x`: …'. The names are a list and nothing else.)
REFUSAL = re.compile(
    r"^(?P<file>[^\s:][^:]*\.antt):(?P<line>\d+):(?P<col>\d+): (?:[A-Za-z]+: )?(?:(?:in )?`[^`]+`: )?"
    r"(?P<names>`[^`]+`(?:(?:, | and )`[^`]+`)*) (?:is|are) private and "
    r"(?:`(?P<user>[^`]+)` is (?:`[a-z ]+ pub`|(?P<block>`pub` in an `[a-z ]+` `mutual` block))|stands? in the signature of `(?P<of>[^`]+)`, which is `pub`)"
    r", so other modules would meet .*?: mark (?P<ways>.*)$"
)
# (an 'unfold … in' that opens what the shown definition's line does not: the one way out is the line)
UNFOLD = re.compile(
    r"^(?P<file>[^\s:][^:]*\.antt):(?P<line>\d+):(?P<col>\d+): (?:[A-Za-z]+: )?(?:(?:in )?`[^`]+`: )?"
    r"an `unfold … in` opens (?P<names>`[^`]+`(?:(?:, | and )`[^`]+`)*) and `(?P<user>[^`]+)` is "
    r"(?:`[a-z ]+ pub`|(?P<block>`pub` in an `[a-z ]+` `mutual` block)), so other modules would meet a stuck constant"
)


def refusals(text):
    for l in text.split("\n"):
        m = UNFOLD.match(l)
        if m:
            yield (
                m["file"],
                int(m["line"]),
                re.findall(r"`([^`]+)`", m["names"]),
                m["user"],
                "block" if m["block"] else "line",
                False,
            )
            continue
        m = REFUSAL.match(l)
        if m:
            # (the line, where the refusal offers it)
            how = (
                ("block" if m["block"] else "line")
                if " `unfolding` line" in m["ways"]
                else "mark"
            )
            # (whether the refusal offers 'abbrev' for what it lists)
            offers = "`pub` or `abbrev`" in m["ways"]
            yield (
                m["file"],
                int(m["line"]),
                re.findall(r"`([^`]+)`", m["names"]),
                m["user"] or m["of"],
                how,
                offers,
            )


def indent(l):
    return len(l) - len(l.lstrip(" "))


def signature(lines, name, before=None):
    """The number of the line that begins the signature of 'name': the last one above the line 'before'; if none stands above it, the first below. (In a 'mutual'
    block a refusal can stand above what it names.)"""
    # (a definition's signature is 'name :' or 'name {ℓ} :'; a clause, 'name (x) = …', is none. A type's head may have parameters before its colon.)
    sig = re.compile(
        r"^\s*"
        + ANY_MARKS
        + r"(?:"
        + re.escape(name)
        + r"(?:\s*\{[^}]*\})?\s*:|(?:data|record)\s+"
        + re.escape(name)
        + r"(?:\s|$))"
    )
    found = [i for i, l in enumerate(lines) if sig.match(l)]
    above = [i for i in found if before is None or i < before]
    return above[-1] if above else found[0] if found else None


def onto_the_line(lines, user, names, at, block):
    i = signature(lines, user, at)
    if i is None:
        return "the signature of %s was not found" % user
    if block:
        # (a block's line stands first inside it)
        k = i
        while k >= 0 and not (
            re.match(r"^\s*" + ANY_MARKS + r"mutual\s*(--.*)?$", lines[k])
            and indent(lines[k]) < indent(lines[i])
        ):
            k -= 1
        if k < 0:
            return "the mutual block of %s was not found" % user
        j, margin = k + 1, indent(lines[i])
        while j < len(lines) and not lines[j].strip():
            j += 1
    else:
        j, margin = i + 1, indent(lines[i])
        while j < len(lines) and (not lines[j].strip() or indent(lines[j]) > margin):
