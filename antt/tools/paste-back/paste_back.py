#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Pastes what antt prints back into the text, at the place where antt printed it, and counts what antt then refuses.

antt's user pastes what a goal or a refusal shows back into its text. A print that antt does not read back, or reads
as something else, costs that user a check and a guess. This tool measures how often that happens on real text, so
that a change to the printer or to the reader of names can be held against the count before it. README.md beside
this file says what each count means, what the tool cannot reach, and how a run and a comparison are read.

  paste_back.py --antt PROGRAM --tree DIR --out OUT [options] MAKER...   make prints, paste them back, write OUT/rows.jsonl
  paste_back.py compare A.jsonl B.jsonl                                  join two runs' whole rows check by check
  paste_back.py rows ROWS.jsonl [--no-texts]                             print the rows; --no-texts: without their texts
  paste_back.py refused ROWS.jsonl [--no-texts]                          print the rows that antt refused
  paste_back.py summary ROWS.jsonl                                       print a run's summary again
  paste_back.py --cases                                                  run this tool's own cases, which need no antt

A MAKER makes prints and pastes each back where it was printed:
  signatures   the type of each definition of a file or of a mod _ block, as a goal shows it, pasted after the
               definition as the type of a new definition whose body is the old one's name
  goals        holes made in real clauses (a clause's whole right-hand side, the body of a λ or of a let, a case of an
               elim, an argument), in where-bound functions and mod _ blocks too; each goal, the second forms that it
               shows (computed, unfolded), its boundary and its "given" line, and each line of its context with its value,
               pasted at the hole; a goal or a line that antt check prints over several lines is pasted so too
  refusals     the two terms that a refusal of a text under --rejects shows as data, each pasted as a probe in place
               of the text that was refused; held: it parses, its names are in scope, and its labels name something;
               whether it also fits there is kept beside the verdict
  commands     what antt type prints of each definition of a file, pasted after the file's last line as the type of a new
               definition whose body is the old one's name
  advice       what antt says to write for an implicit argument that nothing determines ("to decide it, write: f {A = ▢}"): each
               name that a file's clauses write is handed to a function that forgets its type, and the edit is made as told
  lines        the unfolding line that antt advises: a definition's own line is taken away, and the advised one written in its place
  sentences    the terms that a refusal's sentences quote, as the report lists them, each pasted as "refusals" pastes: of the texts
               under --rejects, and of each definition of a project's file that is refused once its unfolding line is taken away

Options:
  --project P    a project's folder below DIR, once for each (default: lib port/cubical port/collections port/seplogic)
  --rejects R    the folder below DIR whose texts the makers "refusals" and "sentences" take (default: fixtures/surface/reject)
  --jobs N       how many files are worked on at a time (default 8)
  --most N       the maker "goals": at most N holes in one definition, spread evenly over those that could be made (default 24; 0: all)
  --alone        the maker "goals" makes each hole as its file's only hole: slow, and what an author sees who makes one hole
  --places LIST  the maker "goals" makes only the holes of LIST, rows of an earlier run over the same texts, each as with --alone
  --beside P     with --places: each hole is given to P too, right after PROGRAM or right before it, by turns, so that the two programs'
                 seconds are taken under one load; P's rows go to OUT/beside/rows.jsonl
  --as-written   the maker "goals" leaves each clause's left-hand side as it is, and names no implicit argument that it passes over
  --only PART    only the files whose path below DIR holds PART
  --except PART  not the files whose path below DIR holds PART, once for each
  --flags "F"    flags that every call of PROGRAM gets, such as a consumer's own limits
  --seconds N    how long one call of PROGRAM may take (default 900)

DIR is never written to. The tool works in copies under OUT that share DIR's files by hard links, and replaces a file
there by a new one, never by writing into it. It needs Python 3.10 or later.
Exit status: 0 the run ended, whatever it counted, or the cases pass; 1 a case fails; 2 the tool was called
incorrectly; 3 the run ended but is not whole: somewhere antt gave no report, or the tool failed on a file.
"""

import argparse
import bisect
import collections
import concurrent.futures
import contextlib
import hashlib
import io
import itertools
import json
import multiprocessing
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import typing

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import (
        ALONE,
        BEGINS,
        BYTE,
        LINE_COMMENT,
        MARKS,
        TEXT,
        leading_marks,
        use_of_a_from_line,
    )
except ImportError:  # run by its path
    from antt_words import (
        ALONE,
        BEGINS,
        BYTE,
        LINE_COMMENT,
        MARKS,
        TEXT,
        leading_marks,
        use_of_a_from_line,
    )

# Raised whenever this tool changes how it makes, pastes or judges prints: two runs' rows can then differ though antt is the same.
# Every row has it, and 'compare' says so if two runs differ in it. (Rows without it: 1, or 2 if they have the field 'alone'.)
VERSION = 28
MAKERS = ("signatures", "goals", "refusals", "commands", "advice", "lines", "sentences")
PROJECTS = ("lib", "port/cubical", "port/collections", "port/seplogic")
REJECTS = "fixtures/surface/reject"

# ---------------------------------------------------------------------------------------------------------------
# Reading antt's text by layout and brackets, not by antt's parser: tokens, a file's outline, the places for holes.
# A place that is none shows as a hole that antt refuses, and is counted as "not tried", never as a refused print.
# A place or a definition that is missed leaves no row at all.
# ---------------------------------------------------------------------------------------------------------------


class Token(typing.NamedTuple):
    text: str
    start: int  # where it begins and ends in the file's text, in characters
    end: int
    line: int  # from 0
    column: int  # from 0
    first: bool  # no token stands before it on its line


OPENS = {"(": ")", "{": "}", "⦃": "⦄", "[": "]", "{!": "!}"}
CLOSES = set(OPENS.values())


def tokens(source):
    """The tokens of a text, without its comments. A dot that ends a λ's binders is a token; any other dot is part of
    the name around it, so Nat.add, .0 and x are one token each. A quoted text is one token, and so is a byte, b'('."""
    found, at, end, probes = [], 0, len(source), 0
    starts = [0] + [k + 1 for k, c in enumerate(source) if c == "\n"]

    def add(start, stop):
        line = bisect.bisect_right(starts, start) - 1
        first = not found or found[-1].line < line
        found.append(
            Token(source[start:stop], start, stop, line, start - starts[line], first)
        )

    while at < end:
        c = source[at]
        if c.isspace():
            at += 1
        elif source.startswith("{-", at):
            depth = 0
            while at < end:
                if source.startswith("{-", at):
                    depth, at = depth + 1, at + 2
                elif source.startswith("-}", at):
                    depth, at = depth - 1, at + 2
                    if depth == 0:
                        break
                else:
                    at += 1
        elif comment := LINE_COMMENT.match(source, at):
            at = comment.end()
        elif closed := BYTE.match(source, at) or TEXT.match(source, at):
            add(at, closed.end())
            at = closed.end()
        elif (probes and source.startswith("!}", at)) or (
            source.startswith("{!", at)
            and source[at - 1 : at] != "."
            and not (found and found[-1].text == "use")
        ):
            # (!} closes a probe only where a token begins: in {x = n!} the name is n!. And use M.{!} brings the name !.)
            probes += 1 if c == "{" else -1
            add(at, at + 2)
            at += 2
        elif c in ALONE:
            add(at, at + 1)
            at += 1
        else:
            stop = at
            while (
                stop < end
                and not source[stop].isspace()
                and source[stop] not in ALONE + '"'
            ):
                stop += 1
            if stop == at:  # a quote that nothing closes
                stop = at + 1
            elif source[stop - 1] == "." and stop - at > 1:
                stop -= 1  # the dot after a λ's last binder
            add(at, stop)
            at = stop
    return found


def brackets(toks):
    """For each opening bracket's index the index of the one that closes it, or None if they do not match up."""
    pairs, open_now = {}, []
    for k, t in enumerate(toks):
        if t.text in OPENS:
            open_now.append(k)
        elif t.text in CLOSES:
            if not open_now or OPENS[toks[open_now[-1]].text] != t.text:
                return None
            pairs[open_now.pop()] = k
    return None if open_now else pairs


class Text:
    """A file's text with its tokens and brackets."""

    def __init__(self, source):
        self.source = source
        self.toks = tokens(source)
        self.pairs = brackets(self.toks)

    def level(self, lo, hi):
        """The indices of the tokens from lo to hi that stand inside no bracket that opens in that range."""
        k = lo
        while k < hi:
            yield k
            k = self.pairs[k] + 1 if k in self.pairs else k + 1

    def find(self, lo, hi, *words):
        """The first token from lo to hi, inside no bracket, that is one of the words; None if there is none."""
        return next((k for k in self.level(lo, hi) if self.toks[k].text in words), None)

    def split(self, lo, hi, word):
        """The ranges between the tokens `word` that stand from lo to hi inside no bracket. Empty ranges are left out."""
        cuts = [k for k in self.level(lo, hi) if self.toks[k].text == word]
        edges = [lo - 1] + cuts + [hi]
        return [(a + 1, b) for a, b in itertools.pairwise(edges) if a + 1 < b]

    def written(self, lo, hi):
        return self.source[self.toks[lo].start : self.toks[hi - 1].end]


def past_marks(toks, lo, hi):
    """The index of the first token of the item from lo to hi that is not a mark."""
    return lo + leading_marks([t.text for t in toks[lo : min(hi, lo + len(MARKS) + 1)]])


def first_word(text, head, hi):
    """The word at 'head', which begins an item that ends at hi. Two spellings of one thing give one word: "module" for a block that begins 'mod' too,
    and "use" for a line 'from a.b use c' too."""
    word = text.toks[head].text if head < hi else ""
    if word == "mod" and (text.find(head, hi, "where") or hi) + 1 < hi:
        return "module"
    if word == "from" and use_of_a_from_line([t.text for t in text.toks[head:hi]]):
        return "use"
    return word


NO_DEFINITION = {
    "data", "record", "use", "mod", "infix", "infixl", "infixr", "open", "ruleset",
}  # fmt: skip


class Clause(typing.NamedTuple):
    lo: int  # its tokens: lo to hi, with its where block
    equals: int
    body_end: int  # its right-hand side: equals + 1 to body_end
    hi: int
    helpers: list  # the definitions of its where block


class Level(str):
    """A level parameter's name. 'declared' is how a group of braces declares it, with its bound."""

    declared: str


def level_parameters(text, lo, hi):
    """The parameters of {ℓ κ}, {h ≥ 1} or {ℓ (h ≥ ℓ + 1)}, whose tokens inside the braces are lo to hi."""
    if text.find(lo, hi, "≥"):
        parts = [(lo, lo, hi)]
    else:
        parts = [
            (k + 1, k + 1, text.pairs[k]) if k in text.pairs else (k, k, k + 1)
            for k in text.level(lo, hi)
        ]
    found = []
    for name, a, b in parts:
        found.append(Level(text.toks[name].text))
        written = squeezed(text.written(a, b))
        found[-1].declared = written if b == a + 1 else f"({written})"
    return found


def declaring(levels):
    return " {" + " ".join(it.declared for it in levels) + "}" if levels else ""


class Definition(typing.NamedTuple):
    name: str
    lo: int  # its first token, marks included
    name_at: int
    colon: int
    signature_end: int  # its type as written: colon + 1 to signature_end
    levels: list  # the level parameters after its name
    clauses: list
    # Where a new declaration can follow it, and at which indentation: at its end, or for a
    # member of a mutual block at the block's end.
    hi: int
    column: int
    under: tuple  # "module" and "where", outermost first: the blocks that it stands in
    outer: tuple = ()  # the level parameters of the mod _ blocks that it stands in, outermost first


def items(text, lo, hi):
    """The ranges of the items of a block: an item begins at the block's indentation, outside every bracket, and holds all
    that is indented more. (The bracket that closes a record's or a system's lines may stand at that indentation.)"""
    if lo >= hi:
        return []
    indent = text.toks[lo].column
    begins = [
        k
        for k in text.level(lo, hi)
        if text.toks[k].first and text.toks[k].column <= indent
    ]
    return list(itertools.pairwise(begins + [hi]))


def outline(text, lo=0, hi=None, under=(), mutual=None, outer=()):
    """The definitions that stand from lo to hi: each a signature and the clauses that follow it. Those of a mod _
    block and of a mutual block are listed like the file's own; a where block's are listed under their clause."""
    toks, found, current = text.toks, [], None
    for a, b in items(text, lo, len(toks) if hi is None else hi):
        head = past_marks(toks, a, b)
        word = first_word(text, head, b)
        if word == "unfolding" and current:
            continue
        if word == "module" or word == "mutual":
            current = None
            body = (
                head + 1
                if word == "mutual"
                else (text.find(head, b, "where") or b - 1) + 1
            )
            inner = under + ("module",) if word == "module" else under
            # (mod _ {ℓ κ} (A : Type ℓ) where: a group of braces with no colon in it, right after the name, holds levels)
            group = text.pairs.get(head + 2) if word == "module" else None
            its_levels = (
                tuple(level_parameters(text, head + 3, group))
                if group
                and toks[head + 2].text == "{"
                and not text.find(head + 3, group, ":")
                else ()
            )
            found += outline(
                text,
                body,
                b,
                inner,
                mutual or ((b, toks[a].column) if word == "mutual" else None),
                outer + its_levels,
            )
            continue
        sign = None if word in NO_DEFINITION else text.find(head, b, ":", "=")
        if sign is None:
            current = None
        elif toks[sign].text == ":":
            group = text.pairs.get(head + 1) if toks[head + 1].text == "{" else None
            levels = (
                level_parameters(text, head + 2, group) if group == sign - 1 else []
            )
            after = mutual or (b, toks[a].column)
            current = (
                Definition(word, a, head, sign, b, levels, [], *after, under, outer)
                if sign == head + 1 or levels
                else None
            )
            if current:
                found.append(current)
        elif current:
            where = text.find(sign, b, "where")
            helpers = (
                outline(text, where + 1, b, under + ("where",), None, outer)
                if where
                else []
            )
            current.clauses.append(Clause(a, sign, where or b, b, helpers))
            if not mutual:
                found[-1] = current = current._replace(hi=b)
    return found


class Place(typing.NamedTuple):
    kind: str  # "clause", "λ", "let", "elim" (the body of each), "argument"
    lo: int  # its tokens
    hi: int
    # What binds around it, outermost first: "module", "where", "λ", "let", "elim".
    under: tuple
    # The definition of the file, or of a mod _ block, that it stands in.
    definition: str


def places_in(text, lo, hi, under, found):
    """Adds (kind, lo, hi, under) for the places in the term that the tokens from lo to hi write."""
    toks = text.toks
    here = list(text.level(lo, hi))
    for n, k in enumerate(here):
        word = toks[k].text
        if word == "do":
            return  # its lines are laid out by indentation: a hole would break that
        if word == "λ":
            dot = text.find(k, hi, ".")
            if dot and dot + 1 < hi:
                found.append(("λ", dot + 1, hi, under + ("λ",)))
                places_in(text, dot + 1, hi, under + ("λ",), found)
            return
        if word == "let":
            depth, close = 0, None
            for j in here[n:]:
                depth += (toks[j].text == "let") - (toks[j].text == "in")
                if depth == 0:
                    close = j
                    break
            if close and close + 1 < hi:
                value = text.find(k, close, "=")
                if value:
                    places_in(text, value + 1, close, under, found)
                found.append(("let", close + 1, hi, under + ("let",)))
                places_in(text, close + 1, hi, under + ("let",), found)
            return
        if k not in text.pairs:
            continue
        close = text.pairs[k]
        if (
            word == "["
            and any(toks[j].text == "elim" for j in here[:n])
            and not any(toks[j].text == "[" for j in here[:n])
        ):
            for a, b in text.split(k + 1, close, "|"):
                arrow = text.find(a, b, "↦")
                if arrow and arrow + 1 < b:
                    found.append(("elim", arrow + 1, b, under + ("elim",)))
                    places_in(text, arrow + 1, b, under + ("elim",), found)
        elif (
            word == "("
            and toks[text.find(k + 1, close, ":", ".", "λ") or k].text in "(λ"
        ):
            # (It is no binder, (x : A), and no line, (i. A).)
            parts = text.split(k + 1, close, ",")
            if n > 0 and len(parts) == 1 and toks[here[n - 1]].text != "elim":
                found.append(("argument", k, close + 1, under))
            for a, b in parts:
                places_in(text, a, b, under, found)
        elif word == "{":
            for a, b in text.split(k + 1, close, ";"):
                value = text.find(a, b, "=")
                if value:
                    places_in(text, value + 1, b, under, found)
    last = toks[hi - 1]
    if (
        len(here) > 1
        and here[-1] == hi - 1
        and PLAIN_NAME.match(last.text)
        and last.text not in RESERVED
    ):
        found.append(("argument", hi - 1, hi, under))


PLAIN_NAME = re.compile(r"^[^\W\d_][\w'′″.₀-₉-]*$")
RESERVED = {"Type", "𝕀", "𝔽"}


def places(text, definitions):
    """The places of the definitions' clauses and of their where blocks' clauses, in the order of the text."""
    found = []

    def of(definition, top):
        for clause in definition.clauses:
            mine = [("clause", clause.equals + 1, clause.body_end, definition.under)]
            places_in(text, clause.equals + 1, clause.body_end, definition.under, mine)
            found.extend(
                Place(kind, lo, hi, under, top) for kind, lo, hi, under in mine
            )
            for helper in clause.helpers:
                of(helper, top)

    for definition in definitions:
        of(definition, definition.name)
    return sorted(found, key=lambda p: (p.lo, -p.hi))


# ---------------------------------------------------------------------------------------------------------------
# Writing a new text from an old one, and finding whose piece of it an error points at.
# ---------------------------------------------------------------------------------------------------------------


def lay(source, edits):
    """The text with each edit made, and where the pieces lie in it. An edit is (start, end, parts): the characters of
    'source' from start to end give way to the parts, each (owner, text). For each part with an owner, (first byte, byte
    after the last, owner) is returned: antt's spans count bytes."""
    out, ranges, at, size = [], [], 0, 0
    for start, end, parts in sorted(edits, key=lambda e: (e[0], e[1])):
        for owner, piece in [(None, source[at:start])] + parts:
            length = len(piece.encode("utf8"))
            if owner is not None:
                ranges.append((size, size + length, owner))
            out.append(piece)
            size += length
        at = end
    return "".join(out) + source[at:], ranges


def brought(lines):
    """What lines of the form "use M.{a, b}" or "from M use a, b" bring: {name: a line of the same form that brings that name alone}."""
    found = {}
    for line in lines or ():
        read = re.fullmatch(r"(use .*?\.\{) ?(.*?) ?(\})", line) or re.fullmatch(
            r"(from .*? use) (.*)()", line
        )
        before, names, after = read.groups()
        for name in names.split(", "):
            found[name] = f"{before} {name} {after}".rstrip()
    return found


def at_the_head(names):
    """The edits that put the lines which bring 'names', {name: line}, at the head of a text: a print supposes them."""
    lines = "".join(line + "\n" for line in names.values())
    return [(0, 0, [(None, lines)])] if lines else []


def that_agree(keys, supposed):
    """The first of 'keys' and those after it whose lines, supposed[key] = {name: line}, bring no name from two modules; and all that they bring."""
    kept, names = [], {}
    for key in keys:
        its = supposed.get(key, {})
        if all(names.get(name, line) == line for name, line in its.items()):
            kept.append(key)
            names.update(its)
    return kept, names


def owner_at(ranges, span):
    """Whose piece the span begins in, or failing that begins right after; None if nobody's."""
    byte = span["bytes"][0] if span else -1
    inside_one = (owner for first, after, owner in ranges if first <= byte < after)
    return next(
        inside_one, next((owner for _, after, owner in ranges if byte == after), None)
    )


def squeezed(printed):
    # (a quoted text keeps its blanks)
    return re.sub(
        rf"({TEXT.pattern})|\s+", lambda m: m.group(1) or " ", printed
    ).strip()


# What a print can hold that cannot mean the same when it is pasted: with one of these it cannot read back, whatever
# else it holds.
MARKS_IN_A_PRINT = (
    (
        "x@N",
        re.compile(r"(?<!\.)@[0-9]"),
    ),  # a variable that a nearer binder of its spelling hides; not f.@3, a name that antt made
    (
        "‹",
        re.compile("‹"),
    ),  # ‹hidden›: a binder that has no name to show; ‹private lib.M.f›
    (
        "…",
        re.compile("…"),
    ),  # something was left out; a print that was cut at its cap has it too
    (
        "(not shown",
        re.compile(r"^\((this goal is )?not shown: "),
    ),  # words that stand in for a term, or for a whole goal, that was not written out
)


# A blank: a metavariable as antt prints it, ?12 with its arguments or ?ℓ3. antt reads one as it reads _, so a
# print that holds one can be pasted. (The pattern also matches a hole's name, ?x. A hole made by itself shows no other hole.)
BLANK = re.compile(BEGINS + r"\?")


def leaves_a_bracket_open(printed):
    """Such a print stops the file somewhere after itself, where nothing says whose fault it is."""
    return brackets(tokens(printed)) is None


def mark_in(printed):
    return next(
        (name for name, pattern in MARKS_IN_A_PRINT if pattern.search(printed)), None
    )


def blanks_in(printed):
    return len(BLANK.findall(printed or ""))


class Group:
    """What underscores_in knows of a bracket that is open, or of the print outside every bracket."""

    def __init__(self, among_binders=False):
        self.sure = 0  # the _ that stand as terms
        # The _ since the last place where binders or a pattern can begin. They are dropped if a colon, a dot or ↦ shows that they were binders or a pattern.
        self.maybe = 0
        self.binds = None  # "λ" from a λ to its dot, "let" from a let to its colon or =
        self.among_binders = among_binders  # the bracket opens among such binders
        self.colon = False  # a colon has ended its names

    def found(self):
        """How many _ of this bracket stand as terms. A bracket among binders holds only names and patterns, unless a colon ends them:
        λ {_} (a , _) (_ : F _)."""
        names_alone = self.among_binders and not self.colon
        return 0 if names_alone else self.sure + self.maybe


def underscores_in(printed):
    """How many bare _ of a print stand as a term: an argument, a field's value, the whole print. antt's printer writes one for an argument
    that the function never uses, and antt reads it as a blank.
    Not counted: a binder, of a λ, of a let, of a group (_ : A), of a line (_. A) or of a tube's φ ↦ _. t; what stands before the ↦ of a
    case; a name that holds the character, max_len; the variable _@0; a _ right before …, most likely what a cut has left of a name (antt cuts a long print at a byte).
    The tokens are read once from the left, so a print that leaves a bracket open is counted as far as it goes."""
    toks, open_now = tokens(printed or ""), [Group()]
    for k, t in enumerate(toks):
        here = open_now[-1]
        if t.text in OPENS:
            open_now.append(Group(here.binds is not None))
        elif t.text in CLOSES:
            if len(open_now) > 1:
                open_now[-2].maybe += open_now.pop().found()
        elif t.text in ("λ", "let"):
            here.binds = t.text
        elif t.text == "." and here.binds == "λ":
            here.binds = None
        elif t.text in (":", "=") and here.binds == "let":
            here.binds = None
        elif t.text in (".", "↦", ":"):
            here.maybe, here.colon = 0, here.colon or t.text == ":"
        elif t.text in ("|", ";"):
            here.sure, here.maybe = here.sure + here.maybe, 0
        elif t.text == "_" and here.binds is None:
            after = toks[k + 1].text if k + 1 < len(toks) else ""
            here.maybe += not after.startswith(("@", "…"))
    while len(open_now) > 1:
        open_now[-2].maybe += open_now.pop().found()
    return open_now[0].found()


def shows(a_row, printed):
    """Gives a row its print, and what is read off it."""
    a_row.update(
        text=printed,
        sum=sum_of(printed),
        bytes=bytes_of(printed),
        blanks=blanks_in(printed),
        underscores=underscores_in(printed),
    )


def something_open(a_row):
    """Whether antt reads a blank in a row's print, or in the type that its probe writes beside it: ?N, or the printer's _."""
    beside = written_beside(a_row)
    return bool(
        a_row["blanks"]
        or a_row["underscores"]
        or blanks_in(beside)
        or underscores_in(beside)
    )


def by_shape(goal):
    """A goal's display by shape as antt check prints it: its lines, from the second on set four
    columns in. None if it has none."""
    return "\n    ".join((goal.get("by_shape") or {}).get("lines") or []) or None


# Three of the texts that antt check prints over lines where one line would be too wide have a row of their own for their
# lines. Each is the one-line text, which has its row too, with line breaks in it:
#   "stated-lines"   a goal's type as stated, under its computed form; its one-line text is the row "goal"
#   "context-lines"  the type of a line of the context; its one-line text is the row "context"
#   "unfolded-lines" a goal's normal form; its one-line text is the row "unfolded"
# A value and a boundary that are printed over lines have no second row: their own row has the lines.
IN_LINES = ("stated-lines", "context-lines", "unfolded-lines")


def stated_lines(goal):
    """A goal's type as stated, filled over lines, as antt check prints it after "(computed from:": its lines, from the second on set six
    columns in. None if it has none, or only one: that is the goal on one line."""
    lines = goal.get("stated_lines") or []
    return "\n      ".join(lines) if len(lines) > 1 else None


def unfolded_lines(goal):
    """stated_lines of a goal's normal form, which antt check prints after "(unfolded:"."""
    return stated_lines({"stated_lines": goal.get("unfolded_lines")})


def type_lines(entry):
    """The type of a context's line, filled over lines, as antt check prints it behind "name : ": its lines, from the second on set four
    columns in, or six under a value. None if it has none, or only one."""
    lines = entry.get("type_lines") or []
    margin = "\n      " if entry.get("value") else "\n    "
    return margin.join(lines) if len(lines) > 1 else None


def value_of(entry):
    """The value of a context's line as antt check prints it: on one line, or in lines that are set four columns in from the second on."""
    return "\n    ".join(entry.get("value_lines") or []) or shown(entry.get("value"))


# The second forms of a goal's type in the report: "computed", the type computed only where something fires,
# and "goal.normal", its normal form. antt check prints one of them after the goal, "(computed: …)" if
# there is one and else "(unfolded: …)".
SECOND_FORMS = ("computed", "unfolded")


def second_form(goal, what):
    """One of a goal's SECOND_FORMS, on one line. None if the goal shows none: it reads as the goal does, or was not computed."""
    form = (
        goal.get("computed")
        if what == "computed"
        else (goal.get("goal") or {}).get("normal")
    )
    return squeezed(form) if form else None


# What a goal's record shows beside its type and the types of its context. Each is a print of its own:
#   "value"     what a defined entry of the context stands for: the v of "n ≔ v : T"
#   "boundary"  what the goal's filling has to be on each face: "i = 0 ↦ a | i = 1 ↦ b"
#   "given"     the cofibration that is assumed at the hole: "i = 0 ∧ j = 1"
REST_OF_A_GOAL = ("value", "boundary", "given")
# What a line of a context says, as its note, where its type or its value takes too many steps to write out (crates/antt-elab/src/elab/mod.rs, 'line_not_shown').
NOT_WRITTEN_OUT = re.compile(r"its (?:type|value) (?:begins `|is not shown)")
# A "given" line begins with the symbols of the definitions that unfold at the hole, Υ f or, of a mutual block, Υ {f, g}. No face can hold
# one: its name is read on an unfolding line, and after the word unfold.
SYMBOL = "Υ"
SYMBOLS_FIRST = re.compile(r"(?:Υ ?(?:\{[^}]*\}|[^\s{}]+)(?: ∧ |$))*")


def symbols_and_faces(given):
    """Of a "given" line: the names of the symbols that it begins with, one space apart, and the rest, a cofibration. Either can be empty."""
    first = SYMBOLS_FIRST.match(given).group(0)
    names = re.sub(r"[Υ{},\s]+", " ", first.replace(" ∧ ", " ")).strip()
    return names, given[len(first) :]


def boundary_of(goal):
    """A goal's boundary, as a system's faces are written: on one line, but for a value that antt check prints in lines. None if it has none,
    or if a face shows words in the place of a term ("the function's value where ...")."""
    faces = [
        (
            f.get("face"),
            shown(f.get("term"))
            and ("\n      ".join(f.get("lines") or []) or shown(f.get("term"))),
        )
        for f in goal.get("boundary") or []
    ]
    if not faces or not all(face and term for face, term in faces):
        return None
    return " | ".join(f"{squeezed(face)} ↦ {term}" for face, term in faces)


def given_of(goal):
    """What is assumed at a goal's hole, on one line: the symbols, then the cofibration. None if there is nothing. antt
    lists the definitions that unfold apart, by their names."""
    parts = [f"{SYMBOL} {name}" for name in goal.get("unfolding") or []]
    parts += [goal["cofibration"]] if goal.get("cofibration") else []
    return squeezed(" ∧ ".join(parts)) or None


def written_beside(a_row):
    """The type that a row's probe writes beside its print. None if it writes none: the row is not of REST_OF_A_GOAL, it has no print, or
    it is a "given" line of symbols alone."""
    printed = a_row["text"]
    if a_row["what"] not in REST_OF_A_GOAL or printed is None:
        return None
    if a_row["what"] == "given" and not symbols_and_faces(printed)[1]:
        return None
    return a_row["beside"]


def in_probes(batch):
    """The rows of a batch as the probes that hold them: a probe holds one print of the goal's type, so a display by shape
    and each second form have a probe of their own. So have the boundary and the "given" line, which are pasted beside the goal's
    type, and the values, whose probe writes their types a second time. So have the texts in lines, which come last."""
    alone = ("shape", *SECOND_FORMS, *REST_OF_A_GOAL, *IN_LINES)
    apart = [[r for r in batch if r["what"] == what] for what in alone]
    rest = [r for r in batch if r["what"] not in alone]
    return [b for b in (rest, *apart) if b]


def shown(record):
    """The text of one of the report's Shown objects, on one line; None if there is none."""
    return squeezed(record["glued"]) if record and record.get("glued") else None


def short(name):
    """A declaration's name in the report, without what may stand in front of it."""
    return name if name.endswith(".") else name.split(".")[-1]


def reported(written):
    """A declaration's name as the text writes it, in the spelling that the report gives it: antt drops the « » around each atom, so «use»
    is reported as use and ◌«+»◌ as ◌+◌ (crates/antt-bytes/src/atoms.rs, 'canonical')."""
    return re.sub("[«»]", "", written)


def said(error):
    return {
        "kind": str(error.get("kind")),
        "message": str(error.get("message") or error.get("error") or "")[:300],
    }


# ---------------------------------------------------------------------------------------------------------------
# Running antt, on a copy of the tree.
# ---------------------------------------------------------------------------------------------------------------


def projects_of(tree, project):
    """The project's folder and those of all the projects that it mounts, each with its source root."""
    found, waiting = {}, [project]
    while waiting:
        at = os.path.normpath(waiting.pop(0))
        if at not in found:
            with open(
                os.path.join(tree, at, "antt-project.json"), encoding="utf8"
            ) as f:
                said = json.load(f)
            found[at] = os.path.normpath(os.path.join(at, said.get("src", "src")))
            waiting += [os.path.join(at, m) for m in said.get("mounts", {}).values()]
    return found


def library_folders(tree, project):
    return list(projects_of(tree, project).values())


def inside(folder, path):
    return folder == "." or path == folder or path.startswith(folder + os.sep)


def texts_of(tree, project, below=None):
    """The .antt files of the project's own libraries, as paths below the tree; with 'below', only those under it."""
    found = []
    for src in library_folders(tree, project):
        if inside(project, src):
            for folder, below_it, names in os.walk(os.path.join(tree, src)):
                # (a folder with a project file of its own is another project)
                below_it[:] = [
                    b
                    for b in below_it
                    if not os.path.exists(os.path.join(folder, b, "antt-project.json"))
                ]
                found += [
                    os.path.relpath(os.path.join(folder, n), tree)
                    for n in names
                    if n.endswith(".antt")
                ]
    return sorted(p for p in set(found) if below is None or inside(below, p))


def called_incorrectly(what):
    print(f"paste_back.py: {what}", file=sys.stderr)
    sys.exit(2)


def project_above(tree, folder):
    """The folder's project: the nearest folder at or above it, below the tree, that has a project file."""
    at = folder
    while not os.path.exists(os.path.join(tree, at, "antt-project.json")):
        if at in ("", "."):
            called_incorrectly(
                f"no antt-project.json stands in {folder} or above it, below {tree}"
            )
        at = os.path.dirname(at) or "."
    return at


def linked_copy(source, target):
    """A copy that shares its files with the source by hard links; a plain copy where the file system gives no links."""
    os.makedirs(os.path.dirname(target), exist_ok=True)
    if (
        subprocess.run(
            ["cp", "-al", source, target], stderr=subprocess.DEVNULL
        ).returncode
        != 0
    ):
        shutil.rmtree(target, ignore_errors=True)
        subprocess.run(["cp", "-a", source, target], check=True)
    # (a symbolic link to a file may lead out of the copy, so the file takes its place)
    for at, _, names in os.walk(target):
        for link in filter(os.path.islink, (os.path.join(at, it) for it in names)):
            real = os.path.join(source, os.path.relpath(link, target))
            if os.path.isfile(real):
                os.remove(link)
                shutil.copy(real, link)


class Farm:
    """One worker's copy of the folders that the projects need, and how it runs antt there."""

    def __init__(self, options, number):
        self.options = options
        self.root = os.path.join(options.out, "work", f"farm-{number}")
        self.cache = os.path.join(options.out, "work", f"cache-{number}")
        need = set()
        for project in options.all_projects:
            need |= {
                *projects_of(options.tree, project),
                *library_folders(options.tree, project),
            }
        for folder in sorted(need):
            # (an absolute path makes the copy its own source, and a failed cp then deletes it)
            if os.path.isabs(folder) or folder.split(os.sep)[0] == os.pardir:
                called_incorrectly(
                    f"{folder}: a project, its mounts and its src have to be relative paths inside --tree"
                )
        for folder in sorted(need):
            if not any(other != folder and inside(other, folder) for other in need):
                linked_copy(
                    os.path.join(options.tree, folder),
                    os.path.normpath(os.path.join(self.root, folder)),
                )

    def antt(self, arguments, cwd=None):
        o = self.options
        try:
            return subprocess.run(
                [o.antt, *arguments, *o.flags], cwd=cwd, capture_output=True, timeout=o.seconds,
                env=dict(os.environ, ANTT_CACHE_DIR=self.cache),
            )  # fmt: skip
        except subprocess.TimeoutExpired:
            return None

    def begin(self, path):
        """Before a file's work: a cache of its own, as the run that filled the shared one left it."""
        self.path = path
        shutil.rmtree(self.cache, ignore_errors=True)
        linked_copy(os.path.join(self.options.out, "work", "cache"), self.cache)

    def end(self):
        """After it: the file as the tree has it."""
        self.put(None)
        shutil.rmtree(self.cache, ignore_errors=True)

    def put(self, text):
        """The file gets a new text (None: the tree's own again). The old file is replaced, never written into: the
        tree shares it."""
        target = os.path.join(self.root, self.path)
        if not inside(os.path.realpath(self.root), os.path.realpath(target)):
            raise AssertionError("a symbolic link leads from the copy back to the tree")
        beside = target + ".new"
        if os.path.lexists(beside):
            os.remove(
                beside
            )  # (the tree may hold a file of that name, which the copy shares)
        if text is None:
            shutil.copyfile(os.path.join(self.options.tree, self.path), beside)
        else:
            with open(beside, "w", encoding="utf8") as f:
                f.write(text)
        os.replace(beside, target)

    def report(self, text, holes=True):
        """antt's report of the file with this text, as data; None if antt gave none."""
        self.put(text)
        began = time.monotonic()
        ran = self.antt(
            ["report"]
            + (["--allow-holes"] if holes else [])
            + [os.path.join(self.root, self.path)]
        )
        # (how long that call took, by the wall clock)
        self.took = round(time.monotonic() - began, 3)
        try:
            return json.loads(ran.stdout)
        except (AttributeError, ValueError):
            return None


def goals_by_name(report):
    """The report's goals by the names of their holes. A hole that was elaborated more than once has several."""
    found = collections.defaultdict(list)
    for declaration in report["declarations"]:
        for goal in declaration.get("goals") or []:
            if goal.get("name"):
                found[goal["name"]].append(goal)
    return found


def unnamed(goal):
    """The names under which a goal's context shows the variables that the text does not name."""
    return [
        e["name"]
        for e in goal.get("context") or []
        if not e.get("in_scope") and e["name"] != "_"
    ]


NO_REPORT = {
    "kind": "NoReport",
    "message": "antt gave no report: it crashed, or did not end in time",
}


def stop_of(report):
    """What kept antt from judging the file's declarations: the error that stopped the file, NO_REPORT, or None."""
    return report.get("stopped") if report else NO_REPORT


def pinned(stopped, ranges, prints):
    """Whose piece stops the file: the one that the error's span begins in. If the file stops after all the pieces, the
    first of the prints, (owner, text), that leaves a bracket open. None if nothing says, as after a crash."""
    if stopped is NO_REPORT:
        return None
    owner = owner_at(ranges, stopped.get("span"))
    if owner is None:
        owner = next((o for o, text in prints if leaves_a_bracket_open(text)), None)
    return owner


def not_judged(report):
    """What a probe without a record is told: antt's own note on why it did not judge one, if the report has such a note."""
    notes = [
        str(n.get("message") or n)
        for d in report["declarations"]
        for n in d.get("notes") or []
        if "probe not judged" in str(n)
    ]
    return {
        "kind": "NotJudged",
        "message": notes[0]
        if notes
        else "antt did not judge the probe, and says nothing of it",
    }


def first_fault(declaration):
    """What a declaration that is not admitted is told first, as an error's kind, message and span."""
    for error in declaration.get("errors") or []:
        return error
    for open_one in declaration.get("obligations") or []:
        return {
            "kind": "Unsolved",
            "message": shown(open_one.get("type")) or "",
            "span": open_one.get("span"),
        }
    return {"kind": str(declaration.get("status")), "message": "", "span": None}


# ---------------------------------------------------------------------------------------------------------------
# The makers. Each takes a file and gives rows, one for each print.
# ---------------------------------------------------------------------------------------------------------------


def bytes_of(printed):
    return None if printed is None else len(printed.encode("utf8"))


def sum_of(printed):
    return hashlib.sha256((printed or "").encode("utf8")).hexdigest()[:16]


def row(maker, project, path, declaration, token, what, printed, **more):
    """A row of the output. Its first eight fields name the check: 'compare' joins two runs by them."""
    return {
        "maker": maker, "project": project, "file": path, "declaration": declaration,
        "line": token.line + 1, "column": token.column + 1, "what": what, "entry": more.pop("entry", None),
        "text": printed, "sum": sum_of(printed), "bytes": bytes_of(printed),
        "verdict": None, "kind": None, "message": None, "whose": None, "at": None, "tool": VERSION,
        "blanks": blanks_in(printed), "underscores": underscores_in(printed), **more,
    }  # fmt: skip


def settle(a_row, verdict, kind=None, message=None, whose=None):
    a_row.update(verdict=verdict, kind=kind, message=message, whose=whose, at=None)


def refuse(a_row, error, whose="the print's", at=None):
    """'at' says where in a probe the refusal stands: "print", "held", "frame", or "outside" the probe."""
    settle(a_row, "refused", whose=whose, **said(error))
    a_row["at"] = at


def can_be_pasted(a_row, out_of_scope=(), beside_other_holes=False):
    """Settles a row whose print is not worth pasting, and says whether it is worth it. A print that holds a blank beside other holes is
    not: its hole is made again by itself (class Holes), and the mark ?N stands until then. The binders that a sentence's term is pasted beneath
    are looked at too: they are pasted with it."""
    printed, beneath = a_row["text"], a_row.get("beneath") or ""
    if printed is None:
        settle(a_row, "not tried", "nothing is printed")
    elif a_row["what"] == "note":
        settle(
            a_row,
            "not tried",
            "a note that a context line is too large to show: nothing to paste",
        )
    elif mark_in(printed) or mark_in(beneath):
        settle(a_row, "marked", mark_in(printed) or mark_in(beneath))
    elif beside_other_holes and blanks_in(printed):
        settle(a_row, "marked", "?N")
    # (Of the print every token counts, a label too, as in every version: "f {α = M}" is taken to mention α. That errs toward "not tried". To
    # mend it would move rows of goals, refusals and sentences, and wants a version and a count of its own.)
    elif set(out_of_scope) & (
        {
            name
            for word in {t.text for t in tokens(printed)} | names_used_in(beneath)
            for name in (word, word.split(".")[0])  # (x.f mentions x)
        }
    ):
        settle(a_row, "not tried", "it mentions a variable that the text does not name")
    return a_row["verdict"] is None


def names_used_in(printed):
    """The tokens of a text, without the labels: in "f {α = M}" and "record {α = M; β = N}" α and β name an argument or a field, and no variable.
    (A record TYPE's labels, "record {α : ℕ}", are left in: that errs toward "not tried".)"""
    toks = tokens(printed)
    return {
        t.text
        for k, t in enumerate(toks)
        if not (
            0 < k < len(toks) - 1
            and toks[k - 1].text in ("{", ";")
            and toks[k + 1].text == "="
        )
    }


def telescope(text, definition):
    """The arguments that the signature names or counts, in order: (its opening bracket if it is implicit or an instance,
    else "", its name or None). What stands between two arrows is a row of binders, (x y : A) {z : B} ⦃w : C⦄, or the type
    of one argument without a name. What stands after the last arrow is the result."""
    found = []
    for lo, hi in text.split(definition.colon + 1, definition.signature_end, "→"):
        groups = [k for k in text.level(lo, hi)]
        if all(
            text.toks[k].text in "({⦃" and text.find(k + 1, text.pairs[k], ":")
            for k in groups
        ):
            for k in groups:
                names = range(k + 1, text.find(k + 1, text.pairs[k], ":"))
                bracket = text.toks[k].text.strip("(")
                found += [(bracket, text.toks[j].text) for j in names]
        elif hi < definition.signature_end:
            found.append(("", None))
    return found


def leading_implicits(text, definition):
    """The leading implicit and instance arguments: (its opening bracket, its name)."""
    return list(
        itertools.takewhile(lambda argument: argument[0], telescope(text, definition))
    )


def bracketed(bracket, words):
    return bracket + words + OPENS[bracket]


def naming_the_implicits(text, definition, clause):
    """The edits that make the clause bind, as {x = x} or ⦃x = x⦄, each implicit or instance argument that it passes over;
    none if the clause's patterns cannot be laid beside the signature's arguments."""
    toks = text.toks
    if toks[clause.lo].text != definition.name:
        return []  # it is written with its operator between the patterns
    patterns, edits = list(text.level(clause.lo + 1, clause.equals)), []
    for implicit, name in telescope(text, definition):
        braces = bool(patterns) and toks[patterns[0]].text in ("{", "⦃")
        if implicit and braces and toks[patterns[0] + 1].text == name:
            patterns.pop(0)
        elif implicit and patterns:
            edits.append(
                (
                    toks[patterns[0]].start,
                    toks[patterns[0]].start,
                    [(None, bracketed(implicit, f"{name} = {name}") + " ")],
                )
            )
        elif implicit == "⦃" and toks[clause.equals + 1].text == "λ":
            break  # the λ may bind it
        elif implicit:
            edits.append(
                (
                    toks[clause.equals - 1].end,
                    toks[clause.equals - 1].end,
                    [(None, " " + bracketed(implicit, f"{name} = {name}"))],
                )
            )
        elif braces:
            return []
        elif not patterns:
            break
        else:
            patterns.pop(0)
    return edits


def signatures(farm, project, path, source):
    """After each definition stands a copy of its signature, pb·K, with a hole for its body. The hole's goal, with the
    leading implicit binders in front, is the print. Then pb·K gets the print for its type and the definition's name
    for its body, so it is admitted if the print reads back as a type that the definition has."""
    text = Text(source)
    definitions = [d for d in outline(text) if d.clauses]
    rows = [
        row(
            "signatures", project, path, d.name, text.toks[d.name_at], "signature", None
        )
        for d in definitions
    ]

    def texts(heads, live, names=()):
        """The file with, after each live definition K, the two lines that heads[K] = (type, left, right) gives, under the lines that bring 'names'."""
        edits = at_the_head(dict(names))
        for k in live:
            d, (its_type, left, right) = definitions[k], heads[k]
            pad, at = " " * d.column, text.toks[d.hi - 1].end
            levels = declaring(d.levels)
            lines = f"{pad}pb·{k}{levels} : {its_type}\n{pad}pb·{k}{left} = {right}"
            edits.append((at, at, [(None, "\n\n"), (k, lines)]))
        return lay(source, edits)

    def judged(heads, live, on_refusal, names=()):
        """Runs the file with those lines until it parses. Calls on_refusal(K, error) for each K that is not admitted."""
        live = set(live)
        while live:
            laid, ranges = texts(heads, sorted(live), names)
            report = farm.report(laid, holes=False)
            stopped = stop_of(report)
            if not stopped:
                listed = {short(d["name"]): d for d in report["declarations"]}
                for k in sorted(live):
                    mine = listed.get(f"pb·{k}")
                    if not mine:
                        on_refusal(
                            k,
                            {
                                "kind": "NotJudged",
                                "message": "the report does not list the check",
                            },
                        )
                    elif mine["status"] != "admitted":
                        on_refusal(k, first_fault(mine))
                return
            culprit = pinned(stopped, ranges, ((k, heads[k][0]) for k in sorted(live)))
            if culprit is None and len(live) > 1:
                # Nothing says which check it is: each is run by itself.
                for k in sorted(live):
                    judged(heads, [k], on_refusal, names)
                return
            culprit = min(live) if culprit is None else culprit
            on_refusal(culprit, stopped)
            live.discard(culprit)

    written = {
        k: text.written(d.colon + 1, d.signature_end) for k, d in enumerate(definitions)
    }
    everyone = list(range(len(definitions)))
    # For each definition's leading implicits: (its bracket, its own name, the name that the goal shows it under).
    binds = {k: [] for k in everyone}

    def by_name(triples):
        return "".join(
            " " + bracketed(bracket, f"{label} = {value}")
            for bracket, label, value in triples
        )

    found, why_none = {}, "the copy of the signature shows no goal"
    for naming in (False, True):
        heads = {
            k: (
                written[k],
                by_name(binds[k]),
                f"?pb{k}",
            )
            for k in everyone
        }
        report = farm.report(texts(heads, everyone)[0])
        if not report or report.get("stopped"):
            why_none = (
                "with the copies the file stops: " + str(report["stopped"].get("kind"))
                if report
                else "antt gave no report of the text with the copies"
            )
            break
        for k, goals in (
            (int(name[2:]), goals)
            for name, goals in goals_by_name(report).items()
            if name[:2] == "pb"
        ):
            if len(goals) == 1 and (not naming or not unnamed(goals[0])):
                found[k] = goals[0]
            if not naming and len(goals) == 1:
                own = leading_implicits(text, definitions[k])
                names = unnamed(goals[0])
                if len(own) != len(names):
                    own = [("{", name) for name in names]
                binds[k] = [
                    (bracket, label, name)
                    for (bracket, label), name in zip(own, names, strict=True)
                ]
    heads, controls = {}, {}
    for k, a_row in enumerate(rows):
        goal = found.get(k)
        if goal is None:
            settle(a_row, "not tried", why_none)
            continue
        named = not unnamed(goal)
        brackets = {name: bracket for bracket, _, name in binds[k]}
        front = [e for e in goal.get("context") or [] if e["name"] in brackets]
        pieces = [shown(e.get("type")) for e in front] + [shown(goal.get("goal"))]
        if None in pieces or any(e.get("kind") != "term" for e in front):
            settle(
                a_row, "not tried", "a leading binder is no plain variable with a type"
            )
            continue
        shows(
            a_row,
            "".join(
                bracketed(brackets[e["name"]], f"{e['name']} : {t}") + " → "
                for e, t in zip(front, pieces[:-1], strict=True)
            )
            + pieces[-1],
        )
        if can_be_pasted(a_row):
            d = definitions[k]
            call = d.name + (" {" + ", ".join(d.levels) + "}" if d.levels else "")
            bound = binds[k] if named else []
            heads[k] = (
                a_row["text"],
                by_name((b, name, name) for b, _, name in bound),
                call + by_name(bound),
            )
            as_written = by_name((b, own, own) for b, own, _ in bound)
            controls[k] = (written[k], as_written, call + as_written)
    no_answer = ("NoReport", "NotJudged")

    def refused(k, error):
        refuse(
            rows[k],
            error,
            "the harness's" if error["kind"] in no_answer else "the print's",
        )

    def control_refused(k, error):
        if error["kind"] not in no_answer:
            rows[k]["whose"] = "the harness's"

    supposed = {k: brought(found[k].get("uses")) for k in heads}
    left = sorted(heads)
    while left:
        together, names = that_agree(left, supposed)
        judged(heads, together, refused, names)
        left = [k for k in left if k not in together]
    # (another print's line can change what this one says: one that is refused is asked again under its own lines alone)
    if any(supposed.values()):
        for k in [k for k in heads if rows[k]["verdict"] == "refused"]:
            settle(rows[k], None)
            judged(heads, [k], refused, supposed[k])
    for k in heads:
        if rows[k]["verdict"] is None:
            settle(rows[k], "read back")
    # The control: the same two lines with the signature as the source writes it. If that is refused too, the fault
    # lies in the two lines or in where they stand, and not in the print.
    judged(
        controls,
        [k for k in heads if rows[k]["whose"] == "the print's"],
        control_refused,
    )
    return rows


def leading_binders(a_type):
    """What a type's leading implicit and instance binders bind, each with its bracket: A and x of "{A : T} → ⦃x : C A⦄ → B"."""
    text, names, k = Text(a_type), [], 0
    while text.pairs is not None and k < len(text.toks) and text.toks[k].text in "{⦃":
        colon = text.find(k + 1, text.pairs[k], ":")
        if not colon:
            break
        names += [(text.toks[k].text, text.toks[j].text) for j in range(k + 1, colon)]
        k = text.pairs[k] + 1
        if k < len(text.toks) and text.toks[k].text == "→":
            k += 1
    return names


def module_line_as_a_block(source):
    """A file with the line module {ℓ}, or mod M {ℓ} where, has no place outside its section, so the line becomes a block round the declarations."""
    levels = r"(\{[^:\n]*\})"
    line = re.search(rf"^(module) {levels}\n\n", source, re.M) or re.search(
        rf"^(mod) (?!_ )\S+ {levels} where\n\n", source, re.M
    )
    if not line:
        return source
    body = "".join("  " + it for it in source[line.end() :].splitlines(keepends=True))
    return f"{source[: line.start()]}{line[1]} _ {line[2]} where\n\n{body}"


def commands(farm, project, path, source):
    """What antt type prints of each definition of the file, those of its mod _ blocks too. It is printed for a reader who writes after the
    file's last line, so there it is pasted:
        pb·tK : TYPE
        pb·tK = the name
    pb·tK is admitted only if the print reads back as a type that the definition has."""
    source = module_line_as_a_block(source)
    text = Text(source)
    definitions = [d for d in outline(text) if d.clauses]
    file = os.path.join(farm.root, path)
    rows = [
        row("commands", project, path, d.name, text.toks[d.name_at], "type", None)
        for d in definitions
    ]
    farm.put(None)
    for a_row, d in zip(rows, definitions, strict=True):
        ran = farm.antt(["type", file, d.name])
        if ran is None:
            refuse(a_row, NO_REPORT, "the harness's")
        elif ran.returncode != 0:
            settle(
                a_row,
                "not tried",
                f"antt type gives no answer: exit status {ran.returncode}",
            )
        else:
            printed = squeezed(ran.stdout.decode("utf8", "replace")) or None
            shows(a_row, printed)
            can_be_pasted(a_row)

    def laid(live):
        parts = []
        for k in live:
            d = definitions[k]
            # (after the file's last line a block's level parameters are the definition's own, and come first)
            every = [*d.outer, *d.levels]
            levels = declaring(every)
            call = d.name + (" {" + ", ".join(every) + "}" if every else "")
            # (The leading implicit arguments are handed on by name. Left to antt, one that stands only under a call, A in {x : A 0}, stays open.)
            # (Under names of this tool's own: one spelled like a constructor in scope would be a pattern.)
            binders = enumerate(leading_binders(rows[k]["text"]))
            binds = "".join(
                " " + bracketed(bracket, f"{x} = a·{j}") for j, (bracket, x) in binders
            )
            parts += [
                (None, f"\n\npb·t{k}{levels} : "),
                ((k, "print"), rows[k]["text"]),
                ((k, "held"), f"\npb·t{k}{binds} = {call}{binds}"),
            ]
        return lay(source, [(len(source), len(source), parts + [(None, "\n")])])

    def whose(k, ranges, fault):
        """A refusal inside the print is the print's, and so is a mismatch at the name that is held against it: the print was read, as another
        type. Any other is laid on what this tool wrote."""
        at = owner_at(ranges, fault.get("span"))
        mine = at == (k, "print") or (
            at == (k, "held") and fault["kind"] == "TypeMismatch"
        )
        return "the print's" if mine else "the harness's"

    def judged(live):
        """Runs the file with these checks after it until it parses, and gives each its verdict."""
        live = list(live)
        while live:
            whole, ranges = laid(live)
            report = farm.report(whole, holes=False)
            stopped = stop_of(report)
            if not stopped:
                break
            # (A print that leaves a bracket open comes first: the file then stops at its end, which is where the last check ends.)
            prints = [((k, "print"), rows[k]["text"]) for k in live]
            left_open = (at for at, printed in prints if leaves_a_bracket_open(printed))
            culprit = (
                None
                if stopped is NO_REPORT
                else next(left_open, None) or pinned(stopped, ranges, prints)
            )
            if culprit is None and len(live) > 1:
                # Nothing says which check it is: each is run by itself.
                for k in live:
                    judged([k])
                return
            k = live[0] if culprit is None else culprit[0]
            in_the_print = culprit is not None and culprit[1] == "print"
            refuse(rows[k], stopped, "the print's" if in_the_print else "the harness's")
            live.remove(k)
        if not live:
            return
        listed = {short(d["name"]): d for d in report["declarations"]}
        for k in live:
            mine = listed.get(f"pb·t{k}")
            if not mine:
                said_so = "the report does not list the check"
                refuse(
                    rows[k], {"kind": "NotJudged", "message": said_so}, "the harness's"
                )
            elif mine["status"] != "admitted":
                fault = first_fault(mine)
                at = owner_at(ranges, fault.get("span"))
                refuse(rows[k], fault, whose(k, ranges, fault), at[1] if at else None)
            else:
                settle(rows[k], "read back")

    judged(k for k, a_row in enumerate(rows) if a_row["verdict"] is None)
    # The control: the same two lines with the signature as the source writes it. If antt takes those, the fault lies in the print after all.
    # (A block's definition has none: its signature leaves the block's parameters out.)
    doubted = [
        k
        for k, a_row in enumerate(rows)
        if a_row["whose"] == "the harness's"
        and a_row["kind"] not in ("NoReport", "NotJudged")
        and not definitions[k].under
    ]
    prints = {k: rows[k]["text"] for k in doubted}
    for k in doubted:
        d = definitions[k]
        rows[k]["text"] = text.written(d.colon + 1, d.signature_end)
    report = farm.report(laid(doubted)[0], holes=False) if doubted else None
    listed = {short(d["name"]): d for d in (report or {}).get("declarations") or []}
    for k in doubted:
        rows[k]["text"] = prints[k]
        mine = listed.get(f"pb·t{k}")
        taken = bool(mine) and mine["status"] == "admitted"
        rows[k]["control"] = (
            "admitted" if taken else "not admitted" if mine else "not judged"
        )
        if taken:
            rows[k]["whose"] = "the print's"
    return rows


# What the maker "advice" writes after a file's last line: a function that forgets its argument's type. So the implicit arguments of what it is
# handed are determined by nothing.
FORGETS = (
    "\n\ndata pb·U : Type 0 where\n  pb·u : pb·U\n\n"
    "pb·k {pb·ℓ} : {C : Type pb·ℓ} → C → pb·U\npb·k c = pb·u\n"
)
SLOT = "▢"


def advice(farm, project, path, source):
    """antt says of an implicit argument that nothing determines: "to decide it, write: f {A = ▢}". Is that so?
    Each name that the file's clauses write is handed, after the file's last line, to a function that forgets its type:
        pb·dK : pb·U
        pb·dK = pb·k (NAME)
    Where NAME has implicit arguments, antt cannot decide them, and its report gives for each an edit as data: the text to write, and the
    place that it is to stand at. The edit is the print. It is made in a declaration of its own, with _ for ▢ (for a level: 0). It has read back
    if its head is the name as the file writes it, antt then refuses nothing there, and its report no longer lists that argument as undetermined.
    A name that draws no edit has a row that says why."""
    text = Text(source)
    names, within = [], {}
    for clause, _, top in every_clause(outline(text)):
        for token in text.toks[clause.equals + 1 : clause.body_end]:
            if PLAIN_NAME.match(token.text) and token.text not in RESERVED:
                if token.text not in within:
                    names.append((token.text, token))
                    # (the definition of the file in which the name is first written: the row's 'declaration')
                    within[token.text] = top

    def judged(bodies):
        """The report's word on each of these declarations, {key: its right-hand side}, after the file's last line: {key: (its declaration in the
        report, where its right-hand side begins, in bytes)}. One that stops the file has {"stopped": the error} for its declaration."""
        live, found = dict(bodies), {}
        while live:
            parts = [(None, FORGETS)]
            for key, body in live.items():
                parts += [
                    (None, f"\npb·d{key} : pb·U\npb·d{key} = "),
                    (key, body),
                    (None, "\n"),
                ]
            whole, ranges = lay(source, [(len(source), len(source), parts)])
            report = farm.report(whole, holes=False)
            stopped = stop_of(report)
            if not stopped:
                listed = {short(d["name"]): d for d in report["declarations"]}
                begins = {key: first for first, _, key in ranges}
                for key in live:
                    found[key] = (listed.get(f"pb·d{key}"), begins[key])
                return found
            culprit = (
                None if stopped is NO_REPORT else owner_at(ranges, stopped.get("span"))
            )
            if culprit is None and len(live) > 1:
                # Nothing says which it is: each half is run by itself.
                keys = list(live)
                for half in (keys[: len(keys) // 2], keys[len(keys) // 2 :]):
                    found.update(judged({key: live[key] for key in half}))
                return found
            culprit = next(iter(live)) if culprit is None else culprit
            found[culprit] = ({"stopped": stopped}, 0)
            del live[culprit]
        return found

    def a_row_for(name, token, printed, **more):
        rows.append(
            row(
                "advice",
                project,
                path,
                within[name],
                token,
                "decide",
                printed,
                written=name,
                **more,
            )
        )
        return rows[-1]

    first = judged({str(k): f"pb·k ({name})" for k, (name, _) in enumerate(names)})
    rows, edited = [], {}
    for k, (name, token) in enumerate(names):
        mine, begins = first[str(k)]
        body = f"pb·k ({name})".encode()
        undetermined = (mine or {}).get("obligations") or []
        asked = [
            (o, e)
            for o in undetermined
            for e in (o.get("decided_by") or [])[:1]
            # (the forgetful function's own arguments are undetermined too: that is this tool's doing)
            if not e["edit"].startswith("pb·k")
        ]
        if not mine:
            said_so = "the report does not list the declaration"
            refuse(
                a_row_for(name, token, None),
                {"kind": "NotJudged", "message": said_so},
                "the harness's",
            )
        elif mine.get("stopped") and mine["stopped"]["kind"] == "NoReport":
            refuse(a_row_for(name, token, None), mine["stopped"], "the harness's")
        elif mine.get("stopped"):
            settle(
                a_row_for(name, token, None),
                "not tried",
                "the name by itself stops the file: a keyword",
            )
        elif mine.get("errors"):
            why = "the name by itself is refused after the file's last line: " + str(
                mine["errors"][0]["kind"]
            )
            settle(a_row_for(name, token, None), "not tried", why)
        elif not asked:
            others = [o for o in undetermined if not (o.get("decided_by") or [])]
            why = (
                "antt advises no edit for what is undetermined"
                if others
                else "nothing of it is undetermined"
            )
            settle(a_row_for(name, token, None), "not tried", why)
        for j, (o, e) in enumerate(asked):
            a_row = a_row_for(
                name, token, e["edit"], entry=j, asks=o["origin"].get("describe")
            )
            lo, hi = (at - begins for at in e["at"]["bytes"])
            if "…" in e["edit"]:
                settle(a_row, "marked", "…")
            elif SLOT not in e["edit"] or not 0 <= lo <= hi <= len(body):
                settle(
                    a_row,
                    "not tried",
                    "the edit has no slot, or its place is not in what this tool wrote",
                )
            elif e["edit"].lstrip("(").split(" {")[0].rstrip(")") != (
                body[lo:hi].decode("utf8")
            ):
                said_so = "the edit's head is not the name as the file writes it"
                refuse(a_row, {"kind": "AnotherHead", "message": said_so})
            else:
                # (A blank and no hole: beside a hole antt lists what hangs on it under the hole, and no longer as undetermined.)
                level = shown(e.get("slot_type")) == "Level"
                fills = "0" if level else "_"
                done = (
                    body[:lo]
                    + e["edit"].replace(SLOT, fills).encode("utf8")
                    + body[hi:]
                )
                edited[f"{k}·{j}"] = (a_row, done.decode("utf8"))
    second = judged({key: body for key, (_, body) in edited.items()})
    for key, (a_row, _) in edited.items():
        mine, _ = second[key]
        if not mine:
            said_so = "the report does not list the declaration"
            refuse(a_row, {"kind": "NotJudged", "message": said_so}, "the harness's")
        elif mine.get("stopped"):
            whose = (
                "the harness's"
                if mine["stopped"]["kind"] == "NoReport"
                else "the print's"
            )
            refuse(a_row, mine["stopped"], whose)
        elif mine.get("errors"):
            refuse(a_row, mine["errors"][0])
        elif any(
            (o.get("origin") or {}).get("describe") == a_row["asks"]
            for o in mine.get("obligations") or []
        ):
            said_so = (
                "with the edit made, antt still lists that argument as undetermined"
            )
            refuse(a_row, {"kind": "StillUndetermined", "message": said_so})
        else:
            settle(a_row, "read back")
    return rows


def every_clause(definitions):
    """(clause, its definition, the name of the file's definition that it belongs to), where blocks' clauses too."""
    found = []

    def of(definition, top):
        for clause in definition.clauses:
            found.append((clause, definition, top))
            for helper in clause.helpers:
                of(helper, top)

    for definition in definitions:
        of(definition, definition.name)
    return found


def not_admitted(report):
    """The declarations that are refused for a reason of their own; if there is none, those that rest on one."""
    bad = [
        d
        for d in report["declarations"]
        if d["status"] not in ("admitted", "has-holes")
    ]
    own = [
        d
        for d in bad
        if str(first_fault(d).get("kind")) != "DependsOnUnadmitted"
        and d["status"] != "skipped"
    ]
    return own or bad


def with_the_implicits_named(farm, source):
    """The text with each clause binding the implicit arguments of its signature that it passes over. A goal shows a
    variable that the clause does not name as "(not in scope)", and a print that mentions it cannot be pasted. The
    clauses of a definition that antt does not admit with the new binders stay as they are; if the file stops with
    them, or antt gives no report, all the file's clauses do."""
    text = Text(source)
    binders = collections.defaultdict(list)  # by the file's definition
    for clause, definition, top in every_clause(outline(text)):
        binders[top] += naming_the_implicits(text, definition, clause)
    while binders:
        laid = lay(source, [edit for edits in binders.values() for edit in edits])[0]
        report = farm.report(laid, holes=False)
        if not report or report.get("stopped"):
            return source
        named = {short(d["name"]) for d in not_admitted(report)}
        refused = {top for top in binders if reported(top) in named}
        if not refused:
            return laid
        for top in refused:
            del binders[top]
    return source


def spread(all_places, most):
    """At most 'most' places of each definition, spread evenly over its places: {its number among all: the place}."""
    by_definition = collections.defaultdict(list)
    for n, place in enumerate(all_places):
        by_definition[place.definition].append(n)
    kept = []
    for mine in by_definition.values():
        kept += (
            [mine[i * len(mine) // most] for i in range(most)]
            if most and len(mine) > most
            else mine
        )
    return {n: all_places[n] for n in sorted(kept)}


def outermost(some_places):
    """Those of the places that stand inside no other of them."""
    found, end = {}, 0
    for n, place in sorted(
        some_places.items(), key=lambda item: (item[1].lo, -item[1].hi)
    ):
        if place.lo >= end:
            found[n], end = place, place.hi
    return found


def one_alone(some_places):
    """The first of the places, by itself."""
    return dict(sorted(some_places.items())[:1])


def one_of_each_definition(some_places):
    """One place of each definition: {its number: the place}. A where-bound function counts with its definition, and each
    member of a mutual block is a definition of its own."""
    found = {}
    for n, place in some_places.items():
        found.setdefault(place.definition, (n, place))
    return dict(found.values())


class Holes:
    """The maker "goals" on one file. Holes are made in the clauses, as many at a time as do not stand inside one
    another. Each hole's goal and the lines of its context are the prints. Then the hole becomes a probe,
        {! let c·0 : LINE 0 = x0 in ... let hh : GOAL = ?q in hh !}
    so antt reads each print where it was printed, compares each line's type with the variable's, and the goal with
    the type that is expected there. antt judges each probe of a declaration alone, and its refusal has a span, which
    says whose print it is about. That print is taken out and the rest is asked again.
    A GOAL LAID OUT BY SHAPE is a print more, in a probe of its own, pasted over its lines.
    A TEXT FILLED OVER LINES, a goal's stated type or a line's type, is a print more beside the same text on one line,
    pasted over its lines where that is pasted and held as that is. Its row says how the one line fared ('on_one_line').
    A HOLE BY ITSELF. Beside another hole a hole can show a blank, ?N, that it would not show alone. So each hole with
    a print that holds ?N is made once more with no other hole in its definition, and what it shows replaces those
    prints.
    THE SECOND HEARING. A print can be refused only because of the holes: a definition with a hole does not compute,
    and something that the term at the hole decided stays open. So in the end the refused prints of each
    place, and every print that holds a blank, are asked once more, in a text without a hole: round brackets for the probe's, the term that stood there
    for ?q, and no other change to the file. The definition is then admitted or not, and that verdict counts.
    A BLANK THAT STAYS. What a hole shows by itself is pasted also where it still holds ?N, which antt reads as _
    (a blank). Beside ?q such a blank may stay open without harm. So every print that holds one gets the
    second hearing, whatever the first said: there an open blank keeps the definition from being admitted.
    THE PRINTER'S OWN BLANK. For an argument that a function never uses antt prints _. The other holes do not cause
    it, so no hole is made again for it. A print that holds one is pasted as it stands and gets the second hearing too.
    EACH HOLE ALONE (--alone). A definition with a hole does not compute, so beside holes in other definitions a goal's second forms
    can stop early. With this option each hole is its file's only hole from the first, none is made again, and its rows say so
    ('only_hole')."""

    def __init__(self, farm, project, path, source, listed=None):
        self.farm, self.project, self.path = farm, project, path
        # The rows give lines and columns of the tree's own text.
        self.original = Text(source)
        self.where = places(self.original, outline(self.original))
        # (the clauses keep their own left-hand sides)
        self.as_written = getattr(farm.options, "as_written", False)
        self.source = (
            source if self.as_written else with_the_implicits_named(farm, source)
        )
        self.text = Text(self.source)
        self.places = places(self.text, outline(self.text))
        if [p.kind for p in self.places] != [p.kind for p in self.where]:
            raise AssertionError("naming the implicits moved the places")
        self.pending = spread(self.places, farm.options.most)
        if listed is not None:
            # (the holes of a list are known by where they stand in the tree's own text, and by their definitions)
            self.pending = {
                n: place
                for n, place in enumerate(self.places)
                if listed.get(self.span(n)) == place.definition
            }
            if len(self.pending) != len(listed):
                raise AssertionError(
                    f"{len(listed) - len(self.pending)} of the list's {len(listed)} holes here stand at no place of this text: "
                    "the list was made for another text"
                )
        # (each hole is made as the file's only hole)
        self.only = farm.options.alone
        # {a hole's number: (how long antt took for its report of the text with that one hole, by the wall clock; the steps of elaborating the hole's definition)}
        self.cost = {}
        # {a hole's number: what the 'use' lines bring that its prints suppose}
        self.supposed = {}
        self.rows, self.asked, self.contexts_done, self.second_hearing = (
            [],
            [],
            set(),
            False,
        )
        # {a hole's number: its rows whose prints held ?N when it was first made}
        self.blank = {}
        # (the holes whose display by shape has a row; and each hole with a second form of it that has one)
        self.shaped = set()
        self.second_forms = set()
        # (the holes whose stated type in lines has a row; and each hole with the number of a line of its context whose type in lines has one)
        self.stated = set()
        self.lined = set()
        # (the holes that are made again by itself for a row of REST_OF_A_GOAL alone; and the contexts whose values have rows)
        self.for_the_rest = set()
        self.values_done = set()

    def span(self, n):
        """Where place n stands in the tree's own text, in characters: its first, and the one after its last."""
        toks, place = self.original.toks, self.where[n]
        return toks[place.lo].start, toks[place.hi - 1].end

    def row(self, n, place, what, printed, **more):
        token = self.original.toks[self.where[n].lo]
        more.update(
            place=place.kind,
            under=" ".join(place.under),
            alone=False,
            span=list(self.span(n)),
        )
        if self.only:
            more.update(only_hole=True)
            more.update(
                zip(("seconds", "steps"), self.cost.get(n, (None, None)), strict=True)
            )
        if self.as_written:
            more.update(as_written=True)
        self.rows.append(
            row(
                "goals",
                self.project,
                self.path,
                place.definition,
                token,
                what,
                printed,
                **more,
            )
        )
        return self.rows[-1]

    @staticmethod
    def shows_by_itself(a_row, printed):
        shows(a_row, printed)
        a_row["alone"] = True
        settle(a_row, None)

    def give_up(self, live, ns, why):
        for n in list(ns):
            place = live.pop(n)
            del self.pending[n]
            for r in self.blank.get(n, ()):
                self.shows_by_itself(r, None)
            for r in self.blank.get(n) or [self.row(n, place, "goal", None)]:
                settle(r, "not tried", why)

    def laid(self, parts_of, names=()):
        """The text with each of these places giving way to its parts, under the lines that bring 'names'."""
        toks = self.text.toks
        return lay(
            self.source,
            at_the_head(dict(names))
            + [(toks[p.lo].start, toks[p.hi - 1].end, parts) for p, parts in parts_of],
        )

    def begin_turn(self, choose):
        """Makes holes at the pending places that 'choose' picks. Returns those places and antt's report."""
        live = choose(self.pending)
        return live, self.bare(live)

    def end_turn(self, live, report):
        """Asks what the holes of a turn show. The texts in lines are asked when all else has its verdict, so what is asked before them is
        what it would be without them."""
        waiting = self.prints(live, report)
        first, then = (
            {
                n: [b for b in probes if (b[0]["what"] in IN_LINES) == in_lines]
                for n, probes in waiting.items()
            }
            for in_lines in (False, True)
        )
        self.ask(live, first)
        self.ask(live, then)
        for n in live:
            del self.pending[n]

    def turns(self, choose):
        """Until no place is pending, makes holes at the places that 'choose' picks, and asks what they show."""
        while self.pending:
            self.end_turn(*self.begin_turn(choose))

    def all(self):
        # (a hole that is the file's only one shows at once what it shows by itself, so none is made again)
        self.turns(one_alone if self.only else outermost)
        return self.rest()

    def rest(self):
        """What follows the first turns: the holes that are made again by themselves, and the second hearing. Returns the rows."""
        # (The holes that only a row of REST_OF_A_GOAL has made again come in later turns of their own: which holes share a turn can move what
        # they show, and the other rows are to be what they were before those kinds were looked at.)
        self.for_the_rest = {
            n
            for n, held in self.blank.items()
            if all(r["what"] in REST_OF_A_GOAL for r in held)
        }
        for later in (False, True):
            self.pending = {
                n: self.places[n]
                for n in self.blank
                if (n in self.for_the_rest) == later
            }
            self.turns(one_of_each_definition)
        self.second_hearing = True
        again = collections.defaultdict(list)
        for r, n, place in self.asked:
            # (A print with a blank, ?N or the printer's _, is heard a second time whatever the first hearing said. Beside ?q a blank may stay
            # open. With the term put back and no hole left, the definition is admitted only if every blank is decided.)
            # (So is every value and every boundary. Beside ?q a face that the place does not require is held to nothing: with the term put back it
            # is held to the term.)
            if (
                r["verdict"] == "refused"
                or something_open(r)
                or r["what"] in ("value", "boundary")
            ):
                settle(r, None)
                again[n, place].append(r)
        for (n, place), batch in again.items():
            self.ask({n: place}, {n: in_probes(batch)})
        self.not_beside_a_refused_type()
        self.beside_the_one_line()
        return self.rows

    def beside_the_one_line(self):
        """Tells each row of IN_LINES how the same text stands on one line, in the goal's row or the line's. Where that has read back and the
        lines have not, the line breaks are at fault."""
        one_line = {
            (tuple(r["span"]), r["entry"], r["what"] == "unfolded"): standing(r)
            for r in self.rows
            if r["what"] in ("goal", "context", "unfolded")
        }
        for r in self.rows:
            if r["what"] in IN_LINES:
                unfolded = r["what"] == "unfolded-lines"
                r["on_one_line"] = one_line[tuple(r["span"]), r["entry"], unfolded]

    def not_beside_a_refused_type(self):
        """The type that a probe writes beside its print has a row of its own, the goal's or the line's. Where that print is refused, a refusal of
        the probe says nothing of the print beside it."""
        refused = {
            (r["declaration"], r["text"])
            for r in self.rows
            if r["what"] in ("goal", "context")
            and r["verdict"] == "refused"
            and r["whose"] == "the print's"
        }
        for r in self.rows:
            beside = (r["declaration"], written_beside(r))
            if r["verdict"] == "refused" and beside in refused:
                settle(r, "not tried", "the type beside it does not read back")

    def bare(self, live):
        """Makes bare holes at the live places and gives antt's report of that text. A hole that antt refuses is given
        up. A definition can also be refused because another one, which it unfolds, has a hole for its body now: its
        places leave 'live' and wait for a later turn, when that other one has its own text again. If every definition
        is refused, nothing is left to wait for: those with a fault of their own are given up, and the rest is tried
        again; if none has one, all are given up."""
        while live:
            laid, ranges = self.laid((p, [(n, f"?pb{n}")]) for n, p in live.items())
            report = self.farm.report(laid)
            if self.only and report:
                for n, p in live.items():
                    steps = [
                        (d.get("steps") or {}).get("elaboration")
                        for d in report.get("declarations") or []
                        if short(d["name"]) == reported(p.definition)
                    ]
                    self.cost.setdefault(
                        n, (self.farm.took, steps[0] if steps else None)
                    )
            if not report:
                self.give_up(
                    live, live, "antt gave no report of the text with the holes"
                )
                continue
            if report.get("stopped"):
                culprit = owner_at(ranges, report["stopped"].get("span"))
                self.give_up(
                    live,
                    [culprit] if culprit in live else live,
                    "with a hole here the file stops: "
                    + str(report["stopped"].get("kind")),
                )
                continue
            refused = {
                short(d["name"]): first_fault(d)
                for d in report["declarations"]
                if d["status"] not in ("admitted", "has-holes")
            }
            culprits = {}
            for first, after, n in ranges:
                fault = refused.get(reported(live[n].definition))
                span = (fault or {}).get("span") or {"bytes": (0, 0)}
                # Is the refused text the hole, or does it hold the hole?
                if span["bytes"][0] <= first and after <= span["bytes"][1]:
                    culprits[n] = "a hole is refused here: " + str(fault["kind"])
            if not culprits and all(
                reported(p.definition) in refused for p in live.values()
            ):
                kinds = {
                    n: str(refused[reported(p.definition)]["kind"])
                    for n, p in live.items()
                }
                own = {
                    n: kind
                    for n, kind in kinds.items()
                    if kind != "DependsOnUnadmitted"
                }
                culprits = {
                    n: "with the holes the definition is refused: " + kind
                    for n, kind in (own or kinds).items()
                }
            for n, why in culprits.items():
                self.give_up(live, [n], why)
            if not culprits:
                for n in [
                    n for n, p in live.items() if reported(p.definition) in refused
                ]:
                    del live[n]
                return report
        return None

    def first_rows(self, n, place, goal):
        """A row for the goal of hole n; one for its display by shape, one for each of its second forms and one for its stated type in
        lines, if it has them; and, if no hole of the definition has shown this context, one for each of its lines that can be asked, and
        one more for each of those that is printed over lines."""
        context = goal.get("context") or []
        faces = bool(given_of(goal) or goal.get("boundary"))
        made = [self.row(n, place, "goal", shown(goal.get("goal")), faces=faces)]
        if goal.get("by_shape"):
            made.append(self.shape_row(n, place, goal))
        made += self.second_form_rows(n, place, goal)
        made += self.stated_lines_rows(n, place, goal)
        whole = (
            place.definition,
            tuple((e["name"], shown(e.get("type"))) for e in context),
        )
        # (Two holes under the same binders have the same lines, read the same way.)
        if whole not in self.contexts_done:
            self.contexts_done.add(whole)
            for at, entry in enumerate(context):
                if (
                    entry.get("in_scope")
                    and entry["name"] != "_"
                    and entry.get("kind") in ("term", "def")
                ):
                    made.append(
                        self.row(
                            n,
                            place,
                            "context",
                            shown(entry.get("type")),
                            entry=at,
                            name=entry["name"],
                            faces=faces,
                        )
                    )
                    made += self.type_lines_rows(n, place, goal, at)
                if NOT_WRITTEN_OUT.search(entry.get("note") or ""):
                    made.append(
                        self.row(
                            n,
                            place,
                            "note",
                            squeezed(entry["note"]),
                            entry=at,
                            name=entry["name"],
                            faces=faces,
                            # (what a note quotes is not pasted, so a ?N in it makes no hole again)
                            blanks=0,
                            underscores=0,
                        )
                    )
        with_values = (*whole, tuple(shown(e.get("value")) for e in context))
        if with_values not in self.values_done:
            self.values_done.add(with_values)
            for at, entry in enumerate(context):
                if (
                    entry.get("in_scope")
                    and entry["name"] != "_"
                    and entry.get("kind") == "def"
                    and entry.get("value")
                ):
                    made.append(
                        self.row(
                            n,
                            place,
                            "value",
                            value_of(entry),
                            entry=at,
                            name=entry["name"],
                            beside=shown(entry.get("type")),
                            faces=faces,
                        )
                    )
        return made + self.rows_of_the_faces(n, place, goal)

    def rows_of_the_faces(self, n, place, goal):
        """A row for the boundary of hole n and one for its "given" line, if it has them. 'beside' is the goal's type, which the probe
        writes beside the print."""
        made = []
        for what, printed, there in (
            ("boundary", boundary_of(goal), goal.get("boundary")),
            ("given", given_of(goal), given_of(goal)),
        ):
            if there:
                made.append(
                    self.row(
                        n,
                        place,
                        what,
                        printed,
                        beside=shown(goal.get("goal")),
                        faces=True,
                    )
                )
        return made

    def shape_row(self, n, place, goal):
        """A row for the display by shape of hole n."""
        self.shaped.add(n)
        return self.row(
            n,
            place,
            "shape",
            by_shape(goal),
            faces=bool(given_of(goal) or goal.get("boundary")),
            whole=goal["by_shape"]["whole"],
        )

    def second_form_rows(self, n, place, goal):
        """A row for each second form of hole n that has none yet."""
        faces = bool(given_of(goal) or goal.get("boundary"))
        made = []
        for what in SECOND_FORMS:
            if second_form(goal, what) and (n, what) not in self.second_forms:
                self.second_forms.add((n, what))
                made.append(
                    self.row(n, place, what, second_form(goal, what), faces=faces)
                )
        return made

    def stated_lines_rows(self, n, place, goal):
        """A row for the stated type of hole n in lines, and one for its normal form, if it has that and no such row yet."""
        faces = bool(given_of(goal) or goal.get("boundary"))
        made = []
        for what, lines in (
            ("stated-lines", stated_lines(goal)),
            ("unfolded-lines", unfolded_lines(goal)),
        ):
            if lines and (n, what) not in self.stated:
                self.stated.add((n, what))
                made.append(self.row(n, place, what, lines, faces=faces))
        return made

    def type_lines_rows(self, n, place, goal, at):
        """A row for the type in lines of line 'at' of the context of hole n, if it has that and no such row yet."""
        entry = goal["context"][at]
        if not type_lines(entry) or (n, at) in self.lined:
            return []
        self.lined.add((n, at))
        return [
            self.row(
                n,
                place,
                "context-lines",
                type_lines(entry),
                entry=at,
                name=entry["name"],
                faces=bool(given_of(goal) or goal.get("boundary")),
            )
        ]

    def rows_by_itself(self, n, place, goal):
        """The rows of hole n whose prints held ?N. Each gets the print that the hole shows in its place now that it is made
        by itself. A display by shape, a second form, or a text in lines, that it shows only now gets its row."""
        lines = {
            (at, entry["name"]): entry.get("type")
            for at, entry in enumerate(goal.get("context") or [])
        }
        values = {
            (at, entry["name"]): value_of(entry)
            for at, entry in enumerate(goal.get("context") or [])
        }
        in_lines = {
            (at, entry["name"]): type_lines(entry)
            for at, entry in enumerate(goal.get("context") or [])
        }
        for r in self.blank[n]:
            r["faces"] = bool(given_of(goal) or goal.get("boundary"))
            line = (r["entry"], r.get("name"))
            if r["what"] in REST_OF_A_GOAL:
                r["beside"] = shown(
                    lines.get(line) if r["what"] == "value" else goal.get("goal")
                )
            self.shows_by_itself(
                r,
                by_shape(goal)
                if r["what"] == "shape"
                else second_form(goal, r["what"])
                if r["what"] in SECOND_FORMS
                else stated_lines(goal)
                if r["what"] == "stated-lines"
                else unfolded_lines(goal)
                if r["what"] == "unfolded-lines"
                else in_lines.get(line)
                if r["what"] == "context-lines"
                else boundary_of(goal)
                if r["what"] == "boundary"
                else given_of(goal)
                if r["what"] == "given"
                else values.get(line)
                if r["what"] == "value"
                else shown(
                    goal.get("goal") if r["what"] == "goal" else lines.get(line)
                ),
            )
            if r["what"] == "shape":
                r["whole"] = (goal.get("by_shape") or {}).get("whole")
        if n in self.for_the_rest:
            return self.blank[n]
        if goal.get("by_shape") and n not in self.shaped:
            self.blank[n].append(self.shape_row(n, place, goal))
            self.blank[n][-1]["alone"] = True
        more = self.second_form_rows(n, place, goal)
        more += self.stated_lines_rows(n, place, goal)
        for r in self.blank[n]:
            if r["what"] == "context" and in_lines.get((r["entry"], r["name"])):
                more += self.type_lines_rows(n, place, goal, r["entry"])
        for r in more:
            r["alone"] = True
            self.blank[n].append(r)
        return self.blank[n]

    def prints(self, live, report):
        """Gives each live hole's prints their rows, and returns for each hole the rows to be asked, as a list of batches:
        the rows of a batch go into one probe."""
        waiting = {}
        shown_goals = goals_by_name(report) if report else {}
        for n, place in list(live.items()):
            mine = shown_goals.get(f"pb{n}", [])
            if len(mine) != 1:
                self.give_up(
                    live,
                    [n],
                    "the hole shows several goals"
                    if mine
                    else "the hole shows no goal",
                )
                continue
            goal, by_itself = mine[0], n in self.blank
            self.supposed.setdefault(n, {}).update(brought(goal.get("uses")))
            made = (
                self.rows_by_itself(n, place, goal)
                if by_itself
                else self.first_rows(n, place, goal)
            )
            beside_others = not by_itself and not self.only
            batch = [
                r
                for r in made
                if can_be_pasted(r, unnamed(goal), beside_others)
                and self.can_stand_beside(r, unnamed(goal), beside_others)
            ]
            blank = [r for r in made if r["blanks"] or blanks_in(written_beside(r))]
            if beside_others and blank:
                self.blank[n] = blank
            self.asked += [(r, n, place) for r in batch]
            waiting[n] = in_probes(batch)
        return waiting

    @staticmethod
    def can_stand_beside(a_row, out_of_scope, beside_other_holes):
        """Settles a row of REST_OF_A_GOAL whose probe cannot be written, and says whether it can. The probe writes a type beside
        the print, the entry's or the goal's: if that type is not worth pasting, nothing would be learned of the print."""
        if a_row["what"] not in REST_OF_A_GOAL:
            return True
        if a_row["what"] == "given":
            faces = symbols_and_faces(a_row["text"])[1]
            if SYMBOL in faces:
                settle(a_row, "not tried", "a symbol Υ stands inside its cofibration")
                return False
            if not faces:
                # (no type is written beside the names)
                return True
        beside = dict(a_row, text=a_row["beside"], verdict=None)
        if not can_be_pasted(beside, out_of_scope, beside_other_holes):
            if beside["kind"] == "?N":
                # (the hole is made again by itself, as for a blank of the print's own)
                settle(a_row, "marked", "?N")
            else:
                settle(a_row, "not tried", "the type beside it is not worth pasting")
            return False
        return True

    def stood(self, place):
        """The term that stood at the place, in brackets. It is put on one line, because a closing bracket at its block's
        indentation is refused inside another bracket. A term with a comment, a quoted text or a do block keeps its
        lines."""
        written = self.text.written(place.lo, place.hi)
        plain = not re.search(r'--|\{-|"', written) and all(
            t.text != "do" for t in self.text.toks[place.lo : place.hi]
        )
        return "(" + (squeezed(written) if plain else written) + ")"

    def probe(self, n, place, batch):
        """A probe's parts, each owned by (n, k, what it is): the k-th print of the batch, what is held against it (the
        variable of a context line; for the goal, what fills it and hh), or (k is None) the rest."""
        frame = (n, None, "frame")
        opens, fills, closes = (
            ("(", self.stood(place), ")")
            if self.second_hearing
            else ("{! ", "?q", " !}")
        )
        # (Lines are pasted as an author pastes them: each set further in than the text around the place.)
        start = self.text.toks[place.lo].start
        margin = "\n" + " " * (start - (self.source.rfind("\n", 0, start) + 1))
        parts = [(frame, opens)]
        for k, r in enumerate(batch):
            if r["what"] in ("context", "context-lines"):
                parts += [
                    (frame, f"let c·{k} : "),
                    ((n, k, "print"), r["text"].replace("\n", margin)),
                    ((n, k, "held"), f" = {r['name']}"),
                    (frame, " in "),
                ]
        # A value is held to its variable: the constant path at the variable has the value for its other end only if the two convert.
        # ('plainly': its type is a pretype, in which no path runs, so it is held to that type alone.)
        for k, r in enumerate(batch):
            if r["what"] == "value" and r.get("plainly"):
                parts += [
                    (frame, f"let v·{k} : ({r['beside']}) = "),
                    ((n, k, "print"), r["text"].replace("\n", margin)),
                    (frame, " in "),
                ]
            elif r["what"] == "value":
                parts += [
                    (
                        frame,
                        f"let v·{k} : (i· : 𝕀) → ({r['beside']}) [ i· = 0 ↦ {r['name']} | i· = 1 ↦ ",
                    ),
                    ((n, k, "print"), r["text"].replace("\n", margin)),
                    (frame, " ] "),
                    ((n, k, "held"), f"= λ _. {r['name']}"),
                    (frame, " in "),
                ]
        for k, r in enumerate(batch):
            # The boundary is pasted as the faces of a subtype of the goal's type. What has that type is, on each face, what the print
            # says, and antt compares that with what the place requires.
            if r["what"] == "boundary":
                return parts + [
                    (frame, f"let hh : ({r['beside']}) [ "),
                    ((n, k, "print"), r["text"].replace("\n", margin)),
                    (frame, " ] "),
                    ((n, k, "held"), f"= {fills} in hh"),
                    (frame, closes),
                ]
            # Of the "given" line the symbols' names are pasted after the word unfold. Its cofibration is pasted as the face of a partial
            # element, which can be used at the place only if the face holds there.
            if r["what"] == "given":
                names, faces = symbols_and_faces(r["text"])
                if names:
                    parts += [
                        (frame, "unfold "),
                        ((n, k, "print"), names),
                        (frame, " in "),
                    ]
                if not faces:
                    return parts + [(frame, fills + closes)]
                return parts + [
                    (frame, "let gg : [ "),
                    ((n, k, "print"), faces),
                    (frame, f" ] → ({r['beside']}) = [ {faces} ↦ {fills} ] "),
                    ((n, k, "held"), "in gg"),
                    (frame, closes),
                ]
        for k, r in enumerate(batch):
            if r["what"] in (
                "goal",
                "shape",
                "stated-lines",
                "unfolded-lines",
                *SECOND_FORMS,
            ):
                return parts + [
                    (frame, "let hh : "),
                    ((n, k, "print"), r["text"].replace("\n", margin)),
                    ((n, k, "held"), f" = {fills} in hh"),
                    (frame, closes),
                ]
        return parts + [(frame, fills + closes)]

    def faults(self, report, ranges, asked, live):
        """For each hole that was asked about, what antt says of its probe: None if it fits, else the fault. At the second
        hearing: of its definition."""
        if self.second_hearing:
            listed = {short(d["name"]): d for d in report["declarations"]}
            found = {}
            for n in asked:
                mine = listed.get(reported(live[n].definition))
                if not mine:
                    found[n] = {
                        "kind": "NotJudged",
                        "message": "the report does not list the definition",
                    }
                else:
                    found[n] = (
                        None if mine["status"] == "admitted" else first_fault(mine)
                    )
            return found
        begins = {owner[0]: first for first, _, owner in reversed(ranges)}
        probes = {
            g["span"]["bytes"][0]: g.get("probe")
            for d in report["declarations"]
            for g in d.get("goals") or []
        }
        found = {}
        for n in asked:
            probe = probes.get(begins[n])
            if not probe:
                found[n] = not_judged(report)
            elif probe["fits"] and not probe.get("unchecked"):
                found[n] = None
            else:
                # ("Undetermined" is no kind of antt's, and stays in no row: the second hearing gives antt's own.)
                found[n] = dict(
                    probe.get("refusal") or {"kind": "Undetermined"},
                    message=probe.get("error") or probe.get("unchecked"),
                )
        return found

    def whose(self, culprit, fault, place, what=None):
        """Whose fault a refusal is that stands at 'culprit', a piece of a probe, or (None) at none.
        Where antt gave no answer, the harness's: nothing was learned of the print.
        Inside a print, the print's.
        An error that stops the file is the print's wherever it stands: the file parsed with a bare hole there, and
        the words around the prints are this tool's own, or a type that has a row of its own, so a print ended too soon or too late. (Not so at the second
        hearing, if the term that stood there keeps its own lines: the brackets around it can upset those.)
        At what is held against a print, two kinds are the print's: a mismatch, since the print was read, as another
        type; and a name that is not in scope, since that is the name under which the context shows the variable.
        A boundary that does not agree is the print's too, at what is held against a value, and wherever it stands for a goal's
        boundary: the print was read, as something else.
        Any other refusal is laid on what the harness wrote around the prints."""
        if fault["kind"] == "NoReport":
            return "the harness's"
        if fault["kind"] == "BoundaryMismatch" and (
            what == "boundary" or (what == "value" and culprit and culprit[2] == "held")
        ):
            return "the print's"
        if culprit and culprit[2] == "print":
            return "the print's"
        if fault.get("stops"):
            on_its_lines = self.second_hearing and "\n" in self.stood(place)
            return "the harness's" if on_its_lines else "the print's"
        at_the_held = culprit and culprit[2] == "held"
        of_the_print = at_the_held and fault["kind"] in ("TypeMismatch", "Scope")
        return "the print's" if of_the_print else "the harness's"

    def ask(self, live, waiting):
        """Probes, until every row that waits has its verdict."""

        def lay_on(r, n, culprit, fault):
            at = culprit[2] if culprit else "outside" if fault.get("span") else None
            refuse(r, fault, self.whose(culprit, fault, live[n], r["what"]), at)

        def blame(n, batch, culprit, fault):
            """The probe at hole n, which held the batch, is refused."""
            if culprit and culprit[0] != n:
                culprit = None
            if culprit and culprit[1] is not None:
                lay_on(batch.pop(culprit[1]), n, culprit, fault)
                rest = [batch]
            elif len(batch) > 1:
                # Nothing says for which print: each is asked by itself.
                rest = [[r] for r in batch]
            elif (
                batch[0]["what"] == "value"
                and fault["kind"] == "ExpectedType"
                and not batch[0].get("plainly")
            ):
                # (No path runs in a pretype. Such a value is held to its type alone.)
                batch[0]["plainly"] = True
                rest = [batch]
            else:
                lay_on(batch[0], n, culprit, fault)
                rest = []
            waiting[n] = [b for b in rest if b] + waiting[n]

        while any(waiting.values()):
            together, names = that_agree([n for n in live if waiting[n]], self.supposed)
            asked = {n: waiting[n].pop(0) for n in together}
            laid, ranges = self.laid(
                (
                    (p, self.probe(n, p, asked[n]) if n in asked else [(None, "?")])
                    for n, p in live.items()
                ),
                names,
            )
            report = self.farm.report(laid, holes=not self.second_hearing)
            stopped = stop_of(report)
            if stopped:
                prints = (
                    ((n, k, "print"), r["text"])
                    for n, batch in asked.items()
                    for k, r in enumerate(batch)
                )
                culprit = pinned(stopped, ranges, prints)
                for n, batch in asked.items():
                    if culprit and n != culprit[0]:
                        waiting[n].insert(0, batch)
                    elif culprit or len(asked) == 1:
                        blame(n, batch, culprit, dict(stopped, stops=True))
                    else:
                        # Nothing says which probe it is. The second hearing takes each place by itself.
                        for r in batch + [r for later in waiting[n] for r in later]:
                            refuse(r, stopped, "the harness's")
                        waiting[n] = []
                continue
            faults = self.faults(report, ranges, asked, live)
            for n, batch in asked.items():
                if faults[n] is None:
                    for r in batch:
                        settle(r, "read back")
                elif faults[n]["kind"] == "NotJudged":
                    for r in batch:
                        refuse(r, faults[n], "the harness's")
                else:
                    blame(n, batch, owner_at(ranges, faults[n].get("span")), faults[n])


def goals(farm, project, path, source):
    return Holes(farm, project, path, source).all()


def file_row(maker, project, path, why, message=None):
    """The one row of a file of which nothing was learned."""
    lost = row(maker, project, path, "", Token("", 0, 0, 0, 0, True), "file", None)
    settle(lost, "not tried", why, message)
    return lost


def with_its_brackets(source, first, after):
    """The span from 'first' to 'after', widened by the brackets that it cuts off. An application's span ends with its last argument's own text, "f (g x"
    of "f (g x)" (docs/elaborator/s7-report-and-formatter.md), and a projection's begins with what is projected from, "d x).f" of "(d x).f". A text
    with such a span taken out no longer pairs its brackets. A bracket is taken in only if nothing but white space stands between it and the
    span. (A comment between stops the widening. One that itself ends in the bracket looked for is taken for it: the text then stays unpaired, and the
    caller's control finds that out.)"""
    owed, owing = [], []
    for t in tokens(source[first:after]):
        if t.text in OPENS:
            owed.append(OPENS[t.text])
        elif t.text in CLOSES and owed:
            owed.pop()
        elif t.text in CLOSES:
            owing.append(next(o for o, c in OPENS.items() if c == t.text))
    for opener in owing:
        kept = source[:first].rstrip()
        if not kept.endswith(opener):
            break
        first = len(kept) - len(opener)
    while owed:
        blank = len(source) - after - len(source[after:].lstrip())
        if not source.startswith(owed[-1], after + blank):
            break
        after += blank + len(owed.pop())
    return first, after


# What antt says of a label that names nothing: an implicit argument's, "f {zq = a}", or a field's, "x.zq". It is the reader of names' business, but antt
# finds it out only when it has the type, and tells it as a TypeMismatch. The report has no data for it, so it is known by these words.
NO_SUCH_LABEL = re.compile(
    "no implicit argument `[^`]*` is expected here|names no implicit|is not a field of|has no field `"
    "|projects from a record|the components of a .* type are projected with"
)


def pasted_at_an_error(farm, maker, project, path, source, declaration, error, prints, taken_out=None):  # fmt: skip
    """The rows of 'prints', [(what, entry, text, more)], which antt shows in 'error', an error of 'declaration' in its report. The text at the error's
    span, with the brackets that the span cuts off, gives way to a probe that holds the print. The print is refused if it does not parse, if a name
    in it is not in scope there (Scope), or if a label in it names nothing (NoSuchLabel, this tool's kind). Any other refusal leaves
    the verdict "read back": the term is most often a type, and stands where a term of that type was. So "read back" does not say that the term fits. That is
    kept beside it: 'fits', antt's own answer to the probe, and where it is False 'misfit', the kind of the probe's refusal (BoundaryMismatch: most often the
    term has the place's type and misses a face), or "unchecked" where something stays undetermined. One that does not fit is tried again on the faces that the
    error names ('on_a_face', below).
    Not pasted: a print with a variable of which the error itself says that the text does not name it there. An error that has no place in this file
    gets one row, "not tried".
    'source' is the text that the probe is put into. The report is of that text or, with 'taken_out' = (start, end), of it without those characters."""
    name, kind = short(declaration["name"]), str(error.get("kind"))
    span = error.get("span") or {}
    if os.path.basename(str(span.get("file"))) != os.path.basename(path):
        nowhere = row(maker, project, path, name, Token("", 0, 0, 0, 0, True), "error", None, refused_as=kind)  # fmt: skip
        settle(nowhere, "not tried", "the error has no place in this file")
        return [nowhere]
    cut, cut_end = taken_out or (0, 0)
    raw = (source[:cut] + source[cut_end:]).encode("utf8")
    starts = [0] + [k + 1 for k, c in enumerate(source) if c == "\n"]
    first, after = (len(raw[:b].decode("utf8")) for b in span["bytes"])
    # (a span that begins where the characters were taken out begins after them; one that ends there ends before them)
    first += cut_end - cut if first >= cut else 0
    after += cut_end - cut if after > cut else 0
    first, after = with_its_brackets(source, first, after)
    line = bisect.bisect_right(starts, first) - 1
    token = Token("", first, after, line, first - starts[line], False)
    head = at_the_head(
        brought(
            its["line"]
            for added in (error.get("matter") or {}).get("added") or []
            if added.get("form") == "names-as-with-these-lines"
            for its in added["lines"]
        )
    )

    def probed(r):
        """Settles the row of a print by the probe that holds it."""
        # (what antt prints beneath binders which the place does not bind is pasted beneath them)
        under = f"λ {r['beneath']}. " if r.get("beneath") else ""
        held = r["text"]
        # (A formula stands in no term's place, and "{! i = 0 !}" does not parse. It is pasted as the face of a partial type, as the maker "goals" pastes a
        # cofibration: that holds it to the same things, that it parses and its names are in scope. An end of the interval would be read as a numeral, and is
        # pasted as one side of such a face. A line, "(i. A)", stands only as an argument of coe and its kin, and is pasted as coe's.)
        around = {"formula": ("[ ", " ] → Type 0"), "point": ("[ ", " = 0 ] → Type 0"), "line": ("coe 0 1 ", " _")}  # fmt: skip
        opens, closes = around.get(r.get("sort"), ("", ""))
        parts = [("probe", "{! "), ("print", under + opens + held), ("print", closes + " !}")]  # fmt: skip
        laid, ranges = lay(source, head + [(first, after, parts)])
        again = farm.report(laid)
        stopped = stop_of(again)
        if stopped:
            mine = pinned(stopped, ranges, [("print", under + opens + held)]) == "print"
            return refuse(r, stopped, "the print's" if mine else "the harness's")
        goals_there = (g for d in again["declarations"] for g in d.get("goals") or [])
        probe = next(
            (
                g.get("probe")
                for g in goals_there
                if g["span"]["bytes"][0] == ranges[0][0]
            ),
            None,
        )
        if not probe:
            refuse(r, not_judged(again), "the harness's")
        elif not probe["fits"] and probe["refusal"]["kind"] == "Scope":
            refuse(r, dict(probe["refusal"], message=probe.get("error")))
        elif not probe["fits"] and NO_SUCH_LABEL.search(str(probe.get("error"))):
            refuse(r, {"kind": "NoSuchLabel", "message": probe.get("error")})
        else:
            settle(r, "read back")
            # (not asked of a formula, a point or a line, which is pasted as a part of something else)
            if not r.get("sort"):
                r["fits"] = bool(probe["fits"]) and not probe.get("unchecked")
                if not r["fits"]:
                    r["misfit"] = "unchecked" if probe["fits"] else probe["refusal"]["kind"]  # fmt: skip
                    on_a_face(r, under, held)

    def framed(under, face, term):
        """antt's report of the text with 'hcom 0 0 ?q [ FACE ↦ _. TERM ]' in a probe at the place, after 'under', "λ BINDERS. " or nothing; and whether the probe fits
        with nothing left undetermined. (None, False) if antt gave no report, or the file stopped."""
        opens = f"{{! {under}hcom 0 0 ?q [ {face} ↦ _. "
        parts = [("probe", opens), ("print", term), ("print", " ] !}")]
        laid, ranges = lay(source, head + [(first, after, parts)])
        again = farm.report(laid)
        if stop_of(again):
            return None, False
        goals_there = [g for d in again["declarations"] for g in d.get("goals") or []]
        fits = any(
            g["probe"]["fits"]
            for g in goals_there
            if g["span"]["bytes"][0] == ranges[0][0] and g.get("probe")
        )
        # (beside ?q antt does not call the probe unchecked: what stays undetermined is listed at that hole, as what its filling decides)
        return again, fits and not any(g.get("decides") for g in goals_there if g.get("name") == "q")  # fmt: skip

    def serving(under):
        """Of 'faces', those on which a term can be asked beneath 'under': with a hole in the term's place the probe fits, and the hole shows a goal. If not, the
        face does not read back there, or it cannot hold there, where a tube may be anything and the hole shows no goal."""
        if under not in kept:
            kept[under] = []
            for entry, face in faces:
                again, fits = framed(under, face, "?zz")
                if fits and any(
                    g.get("goal") for g in goals_by_name(again).get("zz", [])
                ):
                    kept[under].append((entry, face))
        return kept[under]

    def on_a_face(r, under, held):
        """Asks a term that does not fit on each face that the error names, until it fits on one ('framed'). Sets 'on_a_face', and 'face', the number in the
        error's list of the formula, or of the point at which a tube starts. 'on_a_face' is None where it could not be asked: no face serves, or antt gave
        no report."""
        if not faces:
            return
        answers = []
        for entry, face in serving(under):
            again, fits = framed(under, face, held)
            if fits:
                r["on_a_face"], r["face"] = True, entry
                return
            answers.append(again)
        r["on_a_face"] = False if answers and all(answers) else None

    faces, kept = [], {}
    rows = [
        row(maker, project, path, name, token, what, printed, entry=entry, refused_as=kind, **more)
        for what, entry, printed, more in prints
    ]  # fmt: skip
    # (antt says itself of these that the text does not name them there)
    unnamed_there = [
        x.get("name") for x in error.get("related") or [] if x.get("kind") == "not-in-scope"
    ]  # fmt: skip
    to_paste = [r for r in rows if can_be_pasted(r, unnamed_there)]
    if not to_paste:
        return rows
    # The control: a bare hole there. Where that shows no goal, no term stands at the span, or the declaration is
    # refused for something else too, and antt judges no probe.
    bare = farm.report(lay(source, [(first, after, [(None, "?pb")])])[0])
    if not bare:
        why_not = "antt gave no report of the text with a hole at the error's place"
    elif bare.get("stopped") or len(goals_by_name(bare).get("pb", [])) != 1:
        why_not = "a hole at the error's place shows no goal"
    else:
        why_not = None
    if not why_not:
        faces = [
            (r["entry"], r["text"]) for r in to_paste if r.get("sort") == "formula"
        ]
        # ("this tube starts with `a` (at `1`)" quotes terms that stand at the start of the tube's binder, which the place leaves free)
        binder = re.search(r"↦\s*([^\s.()_]+)\.\s*$", source[:first])
        starts = [(r["entry"], f"{binder.group(1)} = {r['text']}") for r in to_paste if binder and r.get("sort") == "point"]  # fmt: skip
        faces += [(entry, f"({face}) ∧ ({start})") for _, face in faces for entry, start in starts] + starts  # fmt: skip
    for r in to_paste:
        settle(r, "not tried", why_not) if why_not else probed(r)
    return rows


def refusals(farm, project, path, source):
    """For each error of the text that shows a term as data, 'expected' or 'actual': the term is pasted at the error's place
    (pasted_at_an_error)."""
    report = farm.report(source)
    if not report:
        return [file_row("refusals", project, path, "antt gave no report of the text")]
    if report.get("stopped"):
        return []  # (an error that stops a file shows no term as data)
    rows = []
    for declaration in report["declarations"]:
        for error in declaration.get("errors") or []:
            sides = [
                (side, None, shown(error[side]), {})
                for side in ("expected", "actual")
                if error.get(side)
            ]
            if sides:
                rows += pasted_at_an_error(
                    farm, "refusals", project, path, source, declaration, error, sides
                )
    return rows


def terms_in(error):
    """The terms that an error's message holds as terms, which the report lists, and after them those that only its data hold
    ("in": "matter"), which are prints for the same place and should read back as well; as prints for pasted_at_an_error: what: the
    part of the message that a term stands in, or "matter"; entry: its number in the list. One that antt cut gets " …" at its end, which makes its row "marked".
    One that antt says is printed beneath binders has them in its row's 'beneath'. One of which antt says that it is a formula, a point of the interval or a
    line has that in its row's 'sort'."""
    return [
        (
            str(t.get("in")),
            k,
            squeezed(t["text"]) + (" …" if t.get("cut") and "…" not in t["text"] else ""),
            {
                **({"beneath": squeezed(t["beneath"])} if t.get("beneath") else {}),
                **({"sort": str(t["sort"])} if t.get("sort") else {}),
            },
        )
        for k, t in enumerate(error.get("terms") or [])
        if t.get("text")
    ]  # fmt: skip


def sentences(farm, project, path, source):
    """A refusal's sentences quote terms, and its reader pastes those too. The report lists the terms that a message holds as terms. Each is
    pasted at the error's place (pasted_at_an_error says what that holds it to).
    A text under --rejects is taken as it is: every error of every declaration. A file of a project is admitted, so refusals are made of it as the
    maker "lines" makes them: each definition that has an unfolding line loses it, one at a time, and the first error of that definition
    is taken. Its terms are pasted into the file as it was, with the line: there nothing else is refused, and the line changes neither what parses
    nor what is in scope."""
    if inside(farm.options.rejects, path):
        report = farm.report(source)
        if not report:
            return [file_row("sentences", project, path, "antt gave no report of the text")]  # fmt: skip
        if report.get("stopped"):
            return []  # (its place is where the file stops being read: no probe can stand there)
        return [
            r
            for declaration in report["declarations"]
            for error in declaration.get("errors") or []
            for r in pasted_at_an_error(
                farm, "sentences", project, path, source, declaration, error, terms_in(error)
            )
        ]  # fmt: skip
    text = Text(source)
    toks, rows = text.toks, []
    for d in outline(text):
        if not (
            d.clauses
            and d.signature_end < d.clauses[0].lo
            and toks[d.signature_end].text == "unfolding"
        ):
            continue
        # (the line goes with the break before it)
        first, after = toks[d.signature_end - 1].end, toks[d.clauses[0].lo - 1].end
        laid = lay(source, [(first, after, [(None, "")])])[0]
        report = farm.report(laid, holes=False)
        if stop_of(report):
            lost = row("sentences", project, path, d.name, toks[d.signature_end], "error", None)  # fmt: skip
            refuse(lost, stop_of(report), "the harness's")
            rows.append(lost)
            continue
        for mine in report["declarations"]:
            if short(mine["name"]) == reported(d.name) and mine.get("errors"):
                error = mine["errors"][0]
                rows += pasted_at_an_error(
                    farm, "sentences", project, path, source, mine, error, terms_in(error), (first, after)
                )  # fmt: skip
    return rows


def unfolding_lines(farm, project, path, source):
    """A definition that is refused because something does not unfold is told the unfolding line that helps: antt has run it again with that line, and
    its report gives the line as data (unfolding_help.line). Can the file write that line?
    Each definition of the file that has an unfolding line loses it, one at a time, with the rest of the file as it is. Where antt then refuses
    the definition and advises a line with which it has seen it admitted, that line is the print. It is written where the old one stood. It has
    read back if the definition is admitted again. A line that is the old one letter for letter gives the file as it was, and is not run.
    That antt admits the definition with those definitions unfolded is antt's own run over again. What this adds is the text: whether the names
    as antt spells them are read there, and as something that the definition may unfold."""
    text = Text(source)
    toks = text.toks
    with_a_line = [
        d
        for d in outline(text)
        if d.clauses
        and d.signature_end < d.clauses[0].lo
        and toks[d.signature_end].text == "unfolding"
    ]

    def told(d, line):
        """antt's word on the file with 'line', or nothing, in the place of d's line: the error that stops it or None, d's declaration in the report, and
        how many other declarations are not admitted."""
        # (the line goes with the break before it)
        first, after = toks[d.signature_end - 1].end, toks[d.clauses[0].lo - 1].end
        indent = " " * toks[d.signature_end].column
        written = f"\n{indent}{line}" if line else ""
        report = farm.report(
            lay(source, [(first, after, [(None, written)])])[0], holes=False
        )
        stopped = stop_of(report)
        if stopped:
            return stopped, None, 0
        mine = [
            x for x in report["declarations"] if short(x["name"]) == reported(d.name)
        ]
        others = sum(x["status"] != "admitted" for x in report["declarations"]) - sum(
            x["status"] != "admitted" for x in mine
        )
        return None, (mine[0] if mine else None), others

    not_listed = {
        "kind": "NotJudged",
        "message": "the report does not list the definition",
    }
    rows = []
    for d in with_a_line:
        stood = squeezed(text.written(d.signature_end, d.clauses[0].lo))
        a_row = row(
            "lines",
            project,
            path,
            d.name,
            toks[d.signature_end],
            "unfolding",
            None,
            stood=stood,
        )
        rows.append(a_row)
        stopped, mine, _ = told(d, None)
        help_given = (mine or {}).get("unfolding_help") or {}
        if stopped:
            refuse(a_row, stopped, "the harness's")
        elif not mine:
            refuse(a_row, not_listed, "the harness's")
        elif mine["status"] == "admitted":
            settle(
                a_row,
                "not tried",
                "without its line the definition is admitted all the same",
            )
        elif not help_given:
            why = "without its line the definition is refused, and antt tries no line: "
            settle(a_row, "not tried", why + str(first_fault(mine)["kind"]))
        elif help_given.get("outcome") != "admitted":
            why = f"the line that antt tried did not help: {help_given.get('outcome')}"
            # (antt's own words on why go where --no-texts takes them away: they can quote the text)
            settle(a_row, "not tried", why, help_given.get("why"))
        elif not help_given.get("line"):
            settle(
                a_row,
                "not tried",
                "antt has seen the definition admitted, and knows no way to write the line",
            )
        else:
            printed = squeezed(help_given["line"])
            shows(a_row, printed)
            if printed == stood:
                a_row["as_it_stood"] = True
                settle(a_row, "read back")
                continue
            stopped, mine, others = told(d, printed)
            # (Unfolding goes on through a definition's line: one that names less can leave another, which unfolds this one, refused.)
            a_row["others_refused"] = others
            if stopped:
                whose = (
                    "the harness's" if stopped["kind"] == "NoReport" else "the print's"
                )
                refuse(a_row, stopped, whose)
            elif not mine:
                refuse(a_row, not_listed, "the harness's")
            elif mine["status"] != "admitted":
                refuse(a_row, first_fault(mine))
            else:
                settle(a_row, "read back")
    return rows


# ---------------------------------------------------------------------------------------------------------------
# A run: every file of every project through every maker, several files at a time.
# ---------------------------------------------------------------------------------------------------------------

FARM, BESIDE = None, None
HOLES_IN_A_LOT = 8


def take_a_farm(options, numbers):
    global FARM, BESIDE
    number = numbers.get()
    FARM = Farm(options, number)
    BESIDE = Farm(options.second, number) if options.second else None


def listed_goals(farms, project, path, source, spans):
    """The listed holes of one file ({where a hole stands: its definition}), each as the file's only hole, under each farm's program. Returns each program's rows.
    The programs are given a hole one right after the other, so that their seconds are taken under one load, and they go first by turns. (Which has the first
    turn of all hangs on the first hole's place, so that over many lots with an odd number of holes neither has it more often.)"""
    each = [Holes(farm, project, path, source, spans) for farm in farms]
    for turn in itertools.count(min(spans)[0]):
        if not any(holes.pending for holes in each):
            return [holes.rest() for holes in each]
        begun = [
            (holes, holes.begin_turn(one_alone))
            for holes in (each if turn % 2 == 0 else each[::-1])
            if holes.pending
        ]
        for holes, its_turn in begun:
            holes.end_turn(*its_turn)


def work(job):
    """One file through one maker, or some listed holes of it: PROGRAM's rows, and those of the program beside it, if there is one. If something went wrong
    in this tool, one row for each program says what."""
    maker, project, path, spans = job
    farms = [FARM, BESIDE] if BESIDE else [FARM]
    with open(os.path.join(FARM.options.tree, path), encoding="utf8") as f:
        source = f.read()
    try:
        for farm in farms:
            farm.begin(path)
        if Text(source).pairs is None:
            raise AssertionError("this tool cannot pair the file's brackets")
        if spans is not None:
            return (*listed_goals(farms, project, path, source, spans), [])[:2]
        makers = (signatures, goals, refusals, commands, advice, unfolding_lines, sentences)  # fmt: skip
        return dict(zip(MAKERS, makers, strict=True))[maker](
            FARM, project, path, source
        ), []
    except Exception as e:
        # A file that this tool trips over is counted, and the run goes on.
        why = f"this tool failed on the file: {type(e).__name__}"
        lost = [[file_row(maker, project, path, why, str(e)[:300])] for _ in farms]
        for (a_row,) in lost:
            # (of a lot of listed holes: where its first hole stands, so that two lots' rows have two names)
            a_row["entry"] = min(spans)[0] if spans else None
        return (*lost, [])[:2]
    finally:
        for farm in farms:
            farm.end()


def made_ready(options):
    """Clears what an earlier run left (OUT/work, OUT/beside, the rows, the summary), so that a run that dies leaves no rows to be taken for its own. Then fills
    the cache once, by a check of each project, so that a file's imports are not elaborated again each time."""
    work_folder = os.path.join(options.out, "work")
    for earlier in (work_folder, os.path.join(options.out, "beside")):
        if os.path.exists(earlier):
            shutil.rmtree(earlier)
    os.makedirs(work_folder)
    for earlier in ("rows.jsonl", "summary.txt"):
        if os.path.exists(os.path.join(options.out, earlier)):
            os.remove(os.path.join(options.out, earlier))
    first = Farm(options, "fill")
    first.cache = os.path.join(work_folder, "cache")
    os.makedirs(first.cache)
    for project in options.all_projects:
        ran = first.antt(
            ["check", "-j", str(options.jobs), "."],
            cwd=os.path.join(first.root, project),
        )
        last = (
            ran.stderr.decode("utf8", "replace").strip().split("\n")[-1]
            if ran
            else "it did not end in time"
        )
        print(
            f"filling the cache of {options.antt}, {project}: {last[:200]}", flush=True
        )


def run(options):
    jobs = []
    for maker in options.makers:
        if maker == "refusals":
            jobs += [
                (maker, options.rejects_project, p)
                for p in texts_of(
                    options.tree, options.rejects_project, options.rejects
                )
            ]
        else:
            jobs += [
                (maker, project, p)
                for project in options.projects
                for p in texts_of(options.tree, project)
            ]
        if maker == "sentences":
            jobs += [
                (maker, options.rejects_project, p)
                for p in texts_of(
                    options.tree, options.rejects_project, options.rejects
                )
            ]
    if options.places is not None:
        strangers = sorted(set(options.places) - {path for _, _, path in jobs})
        if strangers:
            called_incorrectly(
                f"--places lists holes in {len(strangers)} file(s) that the projects do not have, such as {strangers[0]}: the list was made for another text, or for other projects"
            )
    jobs = [
        (*j, None)
        for j in jobs
        if (not options.only or options.only in j[2])
        and not any(part in j[2] for part in options.excepted)
    ]
    if options.places is not None:
        # (a file's listed holes go in lots, so that a file with many does not keep one worker to the end)
        jobs = [
            (maker, project, path, dict(spans[at : at + HOLES_IN_A_LOT]))
            for maker, project, path, _ in jobs
            for spans in [sorted(options.places.get(path, {}).items())]
            for at in range(0, len(spans), HOLES_IN_A_LOT)
        ]
    if not jobs:
        called_incorrectly(
            "no file is left to work on: see --project, --only and --except"
            + (" and --places" if options.places is not None else "")
        )
    made_ready(options)
    if options.second:
        made_ready(options.second)
    numbers = multiprocessing.Manager().Queue()
    for number in range(options.jobs):
        numbers.put(number)
    # (the largest files first, so that none of them is begun last)
    order = sorted(
        range(len(jobs)),
        key=lambda k: -os.path.getsize(os.path.join(options.tree, jobs[k][2])),
    )
    rows_of, beside_of = {}, {}
    with concurrent.futures.ProcessPoolExecutor(
        options.jobs, initializer=take_a_farm, initargs=(options, numbers)
    ) as pool:
        for done, (k, rows) in enumerate(
            zip(order, pool.map(work, [jobs[k] for k in order]), strict=True), start=1
        ):
            rows_of[k], beside_of[k] = rows
            if done % 50 == 0:
                print(
                    f"{done} of {len(jobs)} jobs (a file through a maker)", flush=True
                )
    whole = True
    for o, its in [(options, rows_of)] + (
        [(options.second, beside_of)] if options.second else []
    ):
        rows = [r for k in range(len(jobs)) for r in its[k]]
        with open(os.path.join(o.out, "rows.jsonl"), "w", encoding="utf8") as f:
            for r in rows:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
        shutil.rmtree(os.path.join(o.out, "work"))
        text = summary(rows)
        with open(os.path.join(o.out, "summary.txt"), "w", encoding="utf8") as f:
            f.write(text)
        if o is options:
            print(text, end="")
        elif unanswered(rows):
            print(
                f"THE RUN OF THE PROGRAM BESIDE IS NOT WHOLE: see {os.path.join(o.out, 'summary.txt')}"
            )
        whole = whole and not unanswered(rows)
    return 0 if whole else 3


# ---------------------------------------------------------------------------------------------------------------
# Reading a run's rows.
# ---------------------------------------------------------------------------------------------------------------


def tally(rows):
    """One line of counts. A check is a print that was pasted and that antt judged, the harness's own faults left out."""
    c = collections.Counter(r["verdict"] for r in rows)
    harness = [
        r for r in rows if r["verdict"] == "refused" and r["whose"] == "the harness's"
    ]
    refused = [
        r for r in rows if r["verdict"] == "refused" and r["whose"] != "the harness's"
    ]
    kinds = collections.Counter(r["kind"] for r in refused)
    by_kind = ", ".join(f"{kind} {n}" for kind, n in kinds.most_common())
    marks = collections.Counter(r["kind"] for r in rows if r["verdict"] == "marked")
    by_mark = ", ".join(f"{mark} {n}" for mark, n in marks.most_common())
    return (
        f"checks {c['read back'] + len(refused)}, read back {c['read back']}, refused {len(refused)}"
        + (f" (for a name {kinds['Scope']}; by kind: {by_kind})" if refused else "")
        + f"; marked {c['marked']}" + (f" ({by_mark})" if marks else "")
        + f"; the harness's own {len(harness)}; not tried {c['not tried']}"
    )  # fmt: skip


def unanswered(rows):
    """How many rows say that antt gave no report (it crashed, or did not end in time) or that this tool failed."""
    return sum(
        r["what"] == "file"
        or (r["kind"] or "").startswith(("NoReport", "antt gave no report"))
        for r in rows
    )


WHERE_IN_A_PROBE = {
    "held": ", at what is held against the print",
    "frame": ", in the words around the prints",
    "outside": ", outside the probe",
}


def summary(rows):
    lines = []
    for maker in MAKERS:
        mine = [r for r in rows if r["maker"] == maker]
        if not mine:
            continue
        lines.append(f"{maker}: {tally(mine)}")
        for project in sorted({r["project"] for r in mine}):
            lines.append(
                f"  {project}: {tally([r for r in mine if r['project'] == project])}"
            )
        if maker == "goals":
            only_holes = [r for r in mine if r.get("only_hole")]
            if only_holes:
                lines.append(
                    "  each hole was made as its file's only hole (--alone): "
                    + tally(only_holes)
                )
            if any(r.get("as_written") for r in mine):
                lines.append(
                    "  the clauses kept their own left-hand sides (--as-written): no implicit argument was named for them"
                )
            for what, title in (
                ("goal", "goal"),
                ("shape", "shape (a goal's display in lines)"),
                (
                    "stated-lines",
                    "stated-lines (a goal as stated, over lines under its computed form)",
                ),
                ("computed", "computed (a goal computed only where something fires)"),
                ("unfolded", "unfolded (a goal's normal form)"),
                ("unfolded-lines", "unfolded-lines (a goal's normal form over lines)"),
                ("context", "context"),
                ("context-lines", "context-lines (a context line's type over lines)"),
                ("value", "value (what a defined entry of the context stands for)"),
                ("boundary", "boundary (what the filling has to be on each face)"),
                ("given", "given (what is assumed at the hole)"),
            ):
                lines.append(
                    f"  of these, {title}: {tally([r for r in mine if r['what'] == what])}"
                )
            broken = collections.Counter(
                r["what"]
                for r in mine
                if r["what"] in IN_LINES
                and r["verdict"] == "refused"
                and r["on_one_line"] == "read back"
            )
            lines.append(
                "    texts in lines that are refused, the harness's own among them, where the same text on one line read back (the line breaks' fault): "
                + ", ".join(f"{what} {broken[what]}" for what in IN_LINES)
            )
            matched = sum(
                r["what"] == "context" and r["kind"] == "ScrutineeInCase" for r in mine
            )
            lines.append(
                f"    context lines refused as ScrutineeInCase (an enclosing elim matches the variable; the harness's own): {matched}"
            )
            plainly = [r for r in mine if r.get("plainly")]
            lines.append(
                "    of the values, held to their type alone, a pretype, and not to their variable: "
                + tally(plainly)
            )
            faced = [r for r in mine if r["what"] == "given" and written_beside(r)]
            lines.append(
                "    of the given lines, with a cofibration, which is held to the place (of the others only symbols' names are read): "
                + tally(faced)
            )
            for title, binders in (
                ("under a λ, a let or a case of an elim", {"λ", "let", "elim"}),
                ("in a where-bound function", {"where"}),
                ("in a mod _ block", {"module"}),
            ):
                under = [r for r in mine if binders & set(r.get("under", "").split())]
                lines.append(f"  {title}: {tally(under)}")
            if only_holes:
                lines.append(
                    "  prints that hold a blank (?N): "
                    + tally([r for r in only_holes if r.get("blanks")])
                )
            elif any("alone" in r for r in mine):
                alone = [r for r in mine if r.get("alone")]
                lines.append(
                    "  prints that held a blank (?N) beside other holes, asked again with the hole by itself: "
                    + tally(alone)
                )
                # (rows of a version before 4 do not say)
                if any("blanks" in r for r in alone):
                    lines.append(
                        "  of those, prints that still hold a blank: "
                        + tally([r for r in alone if r.get("blanks")])
                    )
            # (rows of a version before 12 do not say)
            if any("underscores" in r for r in mine):
                lines.append(
                    "  prints that hold a _ of the printer's, for an argument that the function never uses: "
                    + tally([r for r in mine if r.get("underscores")])
                )
        # (rows of a version before 16 do not say)
        asked = [r for r in mine if "fits" in r]
        if asked:
            misfits = collections.Counter(r["misfit"] for r in asked if not r["fits"])
            faces = misfits.pop("BoundaryMismatch", 0)
            by_kind = ", ".join(f"{kind} {n}" for kind, n in misfits.most_common())
            lines.append(
                f"  of those that read back, {len(asked)} were asked whether they fit: {sum(r['fits'] for r in asked)} fit, "
                f"{faces} miss a face (BoundaryMismatch), {sum(misfits.values())} do not fit otherwise"
                + (f" (by kind: {by_kind})" if misfits else "")
            )
            # (rows of a version before 19 do not say)
            named = [r for r in asked if "on_a_face" in r]
            if named:
                again = [r for r in named if r["on_a_face"] is not None]
                there = [r for r in again if r["on_a_face"]]
                lines.append(
                    f"  of those that do not fit, {len(again)} were tried again on a face that their refusal names: {len(there)} have the place's type on one, "
                    f"{sum(r['misfit'] == 'BoundaryMismatch' for r in there)} of them among those that miss a face; {len(named) - len(again)} could not be "
                    "tried: no face could be asked at that place"
                )
        if maker == "lines":
            same = [r for r in mine if r.get("as_it_stood")]
            lines.append(
                f"  of these, the line that stood, letter for letter, which gives the file as it was and is not run: {len(same)}"
            )
            breaks = [r for r in mine if r.get("others_refused")]
            lines.append(
                "  lines with which the definition is admitted and other declarations of the file are not: "
                f"{len(breaks)}, which leave {sum(r['others_refused'] for r in breaks)} refused"
            )
        for verdict, title in (
            ("not tried", "not tried, why"),
            ("refused", "the harness's own, by kind"),
        ):
            why = collections.Counter(
                r["kind"] + WHERE_IN_A_PROBE.get(r.get("at"), "")
                for r in mine
                if r["verdict"] == verdict
                and (verdict == "not tried" or r["whose"] == "the harness's")
            )
            for reason, n in why.most_common(12):
                lines.append(f"  {title}: {n} {reason}")
            if len(why) > 12:
                rest = sum(n for _, n in why.most_common()[12:])
                lines.append(f"  {title}: {rest} for {len(why) - 12} other reasons")
    if unanswered(rows):
        lines.append(
            f"THE RUN IS NOT WHOLE: for {unanswered(rows)} row(s) antt gave no report, or this tool failed on the file."
        )
    lines += [
        "A check: a print that was pasted, and read back or refused for a fault of its own. For a name: the kind Scope.",
        "Marked: it holds something that cannot mean the same when pasted, and was not pasted.",
        "The harness's own: refused for what this tool wrote around the print, or antt gave no answer.",
        "The lines on where a goal's hole stands, and the lines on blanks, overlap with the others.",
        "tools/paste-back/README.md says more.",
    ]
    return "\n".join(lines) + "\n"


def read_rows(path):
    with open(path, encoding="utf8") as f:
        return [json.loads(line) for line in f if line.strip()]


KEY = ("maker", "project", "file", "declaration", "line", "column", "what", "entry")


def where_it_is(r):
    entry = f" line {r['entry']} ({r.get('name')})" if r["entry"] is not None else ""
    if r["maker"] == "sentences" and entry:
        entry = f", term {r['entry']}"
    return f"{r['maker']} {r['file']}:{r['line']}:{r['column']} {r['declaration']} {r['what']}{entry}"


def standing(r):
    """How a print stands in a run: "read back"; "not read back" (refused for a fault of its own, or marked); or "not
    judged" (the run has no such row, the print was not tried, or the refusal is the harness's own)."""
    if r is not None and r["verdict"] == "read back":
        return "read back"
    own = (
        r is not None
        and r["verdict"] in ("refused", "marked")
        and r["whose"] != "the harness's"
    )
    return "not read back" if own else "not judged"


def version_of(r):
    """Which VERSION of this tool made the row; None if the row cannot tell."""
    if "tool" in r:
        return r["tool"]
    return (2 if "alone" in r else 1) if r["what"] in ("goal", "context") else None


# (past this many bytes a message's term is cut: crates/antt-elab/src/report.rs, SHOWN_CAP; a goal's record has sixteen times as many, GOAL_CAP)
LONG = 4096


def lengths_and_costs(a, b, both):
    """Lines on how long the prints of two runs are, and, where both runs made each hole as its file's only one, on what a hole costs. 'a', 'b': the runs' rows
    by their keys; 'both': the keys that both have."""
    if not any("bytes" in a[k] and "bytes" in b[k] for k in both):
        return []
    lines = ["BYTES OF THE PRINTS, rows of both runs"]
    for what in sorted({a[k]["what"] for k in both}):
        mine = [
            (a[k].get("bytes"), b[k].get("bytes")) for k in both if a[k]["what"] == what
        ]
        printed = [(x, y) for x, y in mine if None not in (x, y)]
        long = [(x, y) for x, y in printed if max(x, y) > LONG]
        lines.append(
            f"  {what}: {len(printed)} rows with a print in both runs ({sum(y is None for x, y in mine if x is not None)} have one then alone, "
            f"{sum(x is None for x, y in mine if y is not None)} now alone); over {LONG} bytes: {sum(x > LONG for x, _ in printed)} then, "
            f"{sum(y > LONG for _, y in printed)} now"
            + (
                f"; of those: {sum(y < x for x, y in long)} shorter, {sum(y > x for x, y in long)} longer, {sum(y == x for x, y in long)} the same; "
                f"median {statistics.median(x for x, _ in long):.0f} then, {statistics.median(y for _, y in long):.0f} now"
                if long
                else ""
            )
        )
    # (a hole's rows all have its cost: its first row with a print in both runs stands for it; a hole that a run gave up has none)
    holes, alone = {}, set()
    for k in both:
        if a[k].get("only_hole") and b[k].get("only_hole"):
            alone.add((a[k]["file"], tuple(a[k]["span"])))
            if None not in (
                a[k].get("seconds"),
                b[k].get("seconds"),
                a[k].get("bytes"),
                b[k].get("bytes"),
            ):
                holes.setdefault((a[k]["file"], tuple(a[k]["span"])), k)
    if len(holes) > 1:
        steps = [
            (a[k]["steps"], b[k]["steps"])
            for k in holes.values()
            if None not in (a[k]["steps"], b[k]["steps"])
        ]
        if steps:
            lines.append(
                f"STEPS of elaborating the definition with the one hole in it, {len(steps)} holes: sum {sum(x for x, _ in steps)} then, "
                f"{sum(y for _, y in steps)} now; more now in {sum(y > x for x, y in steps)}, fewer in {sum(y < x for x, y in steps)}"
            )
        more = [b[k]["seconds"] - a[k]["seconds"] for k in holes.values()]
        lines.append(
            f"SECONDS that antt took for its report of the text with the one hole in it, {len(more)} holes ({len(alone) - len(holes)} left out: a run shows "
            f"nothing for them): median {statistics.median(a[k]['seconds'] for k in holes.values()):.2f} then, "
            f"{statistics.median(b[k]['seconds'] for k in holes.values()):.2f} now; a hole takes {statistics.mean(more):+.4f} s against then "
            f"(standard error {statistics.stdev(more) / len(more) ** 0.5:.4f} s). Seconds can be compared only between the two programs of one run with --beside."
        )
    return lines


def compare(before, after):
    """Two whole runs over the same texts, joined check by check. Rows come and go between runs (a hole that one run
    gave up shows its goal and its context in the other), so a row that only one run has is "not judged" in the other."""
    a = {tuple(r[k] for k in KEY): r for r in before}
    b = {tuple(r[k] for k in KEY): r for r in after}
    both = [k for k in a if k in b]
    moved = collections.defaultdict(list)
    for k in list(a) + [k for k in b if k not in a]:
        then, now = standing(a.get(k)), standing(b.get(k))
        if then != now:
            moved[then, now].append(k)
        elif then == "not read back" and (a[k]["verdict"], a[k]["kind"]) != (
            b[k]["verdict"],
            b[k]["kind"],
        ):
            moved["another reason"].append(k)
    lines = [
        f"rows: {len(before)} then, {len(after)} now, {len(both)} in both, "
        f"{len(a) - len(both)} only then, {len(b) - len(both)} only now",
        f"prints that differ: {sum(1 for k in both if a[k]['sum'] != b[k]['sum'])}",
    ]
    versions = {version_of(r) for r in before + after} - {None}
    if len(versions) > 1:
        lines.append(
            f"THE RUNS WERE MADE BY DIFFERENT VERSIONS OF THIS TOOL ({', '.join(map(str, sorted(versions)))}). A later one judges "
            "prints that an earlier one marked. So a print that the earlier run marked can count below as "
            '"cured", "for another reason now" or "out of sight" though antt is the same. Make the earlier run again with '
            "this version before you lay a move on antt."
        )
    lost = moved["read back", "not read back"]
    if versions and min(versions) < 12 <= max(versions) and lost:
        hold_one = sum(bool(b[k].get("underscores")) for k in lost)
        lines.append(
            "A version before 12 tried a print that holds the printer's _ only beside a hole, where a blank may stay open. So such a "
            f"print can count below as LOST though antt is the same: {hold_one} of the {len(lost)} hold one."
        )
    if any(r.get("only_hole") for r in before) != any(
        r.get("only_hole") for r in after
    ):
        lines.append(
            "ONE RUN WAS MADE WITH --alone AND THE OTHER WITHOUT IT. With antt the same, goals and their second forms differ "
            "between the two, so a print can count below as LOST or cured. Make both runs the same way before you lay a move "
            "on antt."
        )
    if any(r.get("as_written") for r in before) != any(
        r.get("as_written") for r in after
    ):
        lines.append(
            "ONE RUN WAS MADE WITH --as-written AND THE OTHER WITHOUT IT. With antt the same, more prints of the first mention a variable "
            "that the text does not name, so a print can count below as LOST FROM SIGHT or new in sight. Make both runs the same way "
            "before you lay a move on antt."
        )
    twice = len(before) - len(a) + len(after) - len(b)
    if twice:
        lines.append(
            f"ROWS WITH ONE NAME: {twice}. Each has the maker, file, place and entry of an earlier row of its run, and "
            "was left out. That is a fault of this tool's."
        )

    def verdict(r):
        return f"{r['verdict']} {r['kind'] or ''}".strip() if r else "no such row"

    for title, key in (
        ("LOST: read back then, not read back now", ("read back", "not read back")),
        (
            "LOST FROM SIGHT: read back then, not judged now",
            ("read back", "not judged"),
        ),
        ("cured: not read back then, read back now", ("not read back", "read back")),
        ("not read back in either, for another reason now", "another reason"),
        (
            "new in sight, and not read back: not judged then",
            ("not judged", "not read back"),
        ),
        ("new in sight, and read back: not judged then", ("not judged", "read back")),
        (
            "out of sight: not read back then, not judged now",
            ("not read back", "not judged"),
        ),
    ):
        lines.append(f"{title}: {len(moved[key])}")
        for k in moved[key][:40]:
            lines.append(
                f"  {where_it_is(b.get(k) or a[k])}: {verdict(a.get(k))} -> {verdict(b.get(k))}"
            )
        if len(moved[key]) > 40:
            lines.append(f"  and {len(moved[key]) - 40} more")
    lines.append(
        '"Not judged": no such row, not tried, or the harness\'s own fault. The two LOST lines are to be 0, or explained.'
    )
    return "\n".join(lines + lengths_and_costs(a, b, both)) + "\n"


def chosen(rows, refused_only, texts):
    """The rows, or those that were refused, the harness's own faults among them. Without texts: no print, no message
    and no variable's name, for a consumer whose texts may not leave the machine. Files' and definitions' names stay,
    and 'kind', which holds this tool's words and the names of antt's kinds alone."""
    found = [dict(r) for r in rows if r["verdict"] == "refused" or not refused_only]
    if not texts:
        for r in found:
            r.update(text=None, message=None, name=None)
            for more in ("beside", "asks", "written", "stood", "beneath"):
                if more in r:
                    r[more] = None
    return found


# ---------------------------------------------------------------------------------------------------------------
# This tool's own cases, which --cases runs. They need no antt: where a maker asks antt, a stand-in answers.
# ---------------------------------------------------------------------------------------------------------------

CASE = """-- a made-up text: every kind of place
use std.Nat.{ℕ, suc} -- and a comment (with a bracket
{- a block {- in a block -} with f = ( -}
data Two : Type 0 where
  a b : Two

pub const′ {ℓ κ} : {A : Type ℓ} {B : Type κ}
  → A → B → A
const′ x y = x

module _ (A : Type 0) (a₀ : A) where
  rec : R
  unfolding R
  rec = record {
    f = λ x. g (h x) a₀;
    s = "a ) text"
  }

  two : Vec A 2
  two = go (suc zero)
    where
      go : (k : ℕ) → Vec A (suc k)
      go k = let y : A = a₀ in cons y (rep k)

      up : A
      up = coe 0 1 (i. L i) (λ z. k z) a₀

mutual
  ev : ℕ → Two
  ev n = elim n [ zero ↦ a | suc (m → ih) ↦ flip ih ]

  od : ℕ → Two
  od n = (ev n , b).0

x + y = plus x y
"""


class StandIn:
    """Answers for antt's report, by the words in the text. Hole N shows the N-th of 'goals' and all of 'context'.
    What a print does that holds one of these words, at the first hearing (in a probe) and at the second (no hole left):
      BAD     a name that is not in scope, at both
      OTHER   it is read, as another type, at both
      OPEN(   it leaves a bracket open, so the file stops at its end
      HALT    the file stops at its end, and nothing says why
      CRASH   antt gives no report
      LATER   something stays undetermined beside the hole; then it is taken
      NEVER   something stays undetermined beside the hole; then it is refused
