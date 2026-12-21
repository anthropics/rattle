#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Plants small slips in admitted texts to get long type mismatches, and measures whether antt's refusal shows where the two sides differ.

A refusal's quoted terms can lose their middles just where its two sides differ (a known fault). Whether a new way
of wording or cutting is better can only be judged on long refusals, and admitted text has none. This tool takes admitted
texts, plants ONE small slip in a proof or a statement, keeps what antt then says, and holds that against what it knows: the
slip, and the two sides written out whole. README.md beside this file says what each figure means and where it fails.

  long_mismatches.py --antt PROGRAM --tree DIR --out OUT [options] plant     plant slips, run antt, write OUT/rows.jsonl and OUT/table.txt
  long_mismatches.py --antt PROGRAM --tree DIR --out OUT again ROWS.jsonl    plant the slips of an earlier run's rows, or of a list, under another PROGRAM
  long_mismatches.py list ROWS.jsonl OUT.jsonl                               a run's slips as a list for 'again': the slips, which were kept whole, the truth
  long_mismatches.py measure ROWS.jsonl OUT.jsonl                            measure an earlier run's rows again, from what they hold
  long_mismatches.py table ROWS.jsonl                                        print a run's tables again
  long_mismatches.py corpus ROWS.jsonl... OUT.jsonl                          of the rows kept whole, one of each kind, place and length in each definition
  long_mismatches.py compare A.jsonl B.jsonl                                 join two runs slip by slip: which class each refusal had and has
  long_mismatches.py slips --tree DIR [options]                              count the slips that would be planted; runs no antt
  long_mismatches.py --cases                                                 run this tool's own cases, which need no antt

Options:
  --project P      a project's folder below DIR, once for each (default: lib port/cubical port/collections port/seplogic)
  --seed N         every choice among places goes by it (default 1): the same texts, options and seed give the same first slips;
                   what --deep adds depends on PROGRAM's refusals
  --per-kind N     at most N slips of one kind in one definition's statement, and N in its proof (default 1)
  --kinds "a b:4 c/3"  only these kinds of slip (default: all; see KINDS); b:4: four times as many of kind b as --per-kind and --deep say;
                   c/3: kind c in one definition of three, by the seed (in a definition that gave a long refusal, all the same)
  --long BYTES     a refusal is kept as long if a side of it has more bytes than this (default 1224, past which antt takes a middle out);
                   the tables' LONG ONES stay at 1,224
  --whole-antt P   a build of the same antt whose caps on a message's terms are raised: what it tells of a refusal's two sides is the truth
  --hole           ask for the two sides by a hole at the error's place too (under 'plant' without --whole-antt that is done anyway)
  --beside P       under 'again': give each slip to P too, right after PROGRAM or right before it, by turns, so that the two programs' seconds are
                   taken under one load; P's rows go to OUT/beside/rows.jsonl
  --deep N         in a definition that gave a long refusal, N slips of each kind in its statement, and N in its proof, in all (default 4)
  --one-in N       of the refusals that are not long, one in N is kept whole, by its name's hash (default 10)
  --chunk N        how many definitions of a file make one job (default 12)
  --jobs N         how many jobs run at a time (default 8)
  --only PART      only the files whose path below DIR holds PART (this, --except and --kinds: not under 'again')
  --except PART    not the files whose path below DIR holds PART, once for each
  --flags "F"      flags that every call of PROGRAM gets, such as a consumer's own limits
  --seconds N      how long one call of PROGRAM may take (default 300)

DIR is never written to: the tool works in copies under OUT, as tools/paste-back does, whose reader of texts and whose copies it uses.
Exit status: 0 the run ended, or the cases pass; 1 a case fails; 2 the tool was called incorrectly; 3 antt gave no report for some slip, this
tool failed on a file, or a file is no longer the one that a slip of 'again' was made for.
"""

import argparse
import bisect
import collections
import concurrent.futures
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import multiprocessing
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import typing

HERE = os.path.dirname(os.path.abspath(__file__))


def _paste_back():
    path = os.path.join(HERE, "..", "paste-back", "paste_back.py")
    spec = importlib.util.spec_from_file_location("paste_back", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["paste_back"] = module
    spec.loader.exec_module(module)
    return module


pb = _paste_back()  # (it puts tools/ on the path)
try:
    from ..antt_words import ALONE, RESERVED
except ImportError:  # run by its path
    from antt_words import ALONE, RESERVED


def called_incorrectly(what):
    print(f"long_mismatches.py: {what}", file=sys.stderr)
    sys.exit(2)


# Raised whenever this tool changes which slips it plants or how it measures: two runs' rows can then differ though antt is the same.
VERSION = 7
KINDS = (
    "swap", "variable", "sibling", "numeral", "constructor", "field", "step-dropped", "step-doubled",
    "argument-dropped", "argument-doubled", "signature-gains", "unfolding-dropped", "refl",
)  # fmt: skip

# Reading a term by tokens: its calls and its chains. (Tokens, brackets and the outline are tools/paste-back's.)

WORDS = RESERVED - {"[", "]"} | {"←", "≔", ",", ";", ".", "@", "?"}
CHAINS = ("$", "∙", "∘")


def operator_parts(sources):
    """The parts of each operator's name anywhere in the texts: ≡ of ◌≡◌, if, then and else of if◌then◌else◌.
    A token that is one of them is taken for an operator wherever it stands, and ends a call."""
    found = set()
    for source in sources:
        for word in re.findall(f'[^\\s{ALONE}"]*◌[^\\s{ALONE}"]*', source):
            word = word.split(".")[-1]
            # (only names that begin or end with a place count)
            if "«" not in word and (word.startswith("◌") or word.endswith("◌")):
                found.update(p for p in word.split("◌") if p)
    return found


class Unit(typing.NamedTuple):
    lo: int  # its tokens: lo to hi
    hi: int
    kind: str  # "name", "numeral", "string", "group" (round brackets), "implicit" (braces)


class Read:
    """What a range of tokens holds: its calls (a head and its arguments, each a Unit) and its chains (the members between the $ of one level)."""

    def __init__(self, text, ops):
        self.text, self.ops = text, ops
        self.calls, self.chains = [], []

    def atom(self, word):
        return (
            word not in WORDS
            and word not in self.ops
            and word not in pb.OPENS
            and word not in pb.CLOSES
        )

    def term(self, lo, hi):
        text, toks, pairs = self.text, self.text.toks, self.text.pairs
        if lo >= hi:
            return
        for op in CHAINS:
            members = text.split(lo, hi, op)
            if (
                len(members) > 1
                and sum(b - a for a, b in members) + len(members) - 1 == hi - lo
            ):
                self.chains.append((op, members))
        call = []

        def close():
            nonlocal call
            if call:
                self.calls.append(call)
            call = []

        k = lo
        while k < hi:
            word = toks[k].text
            if k in pairs:
                c = pairs[k]
                if word == "(":
                    sign = text.find(k + 1, c, ":", ".", "λ")
                    mark = toks[sign].text if sign is not None else None
                    if mark == ":":  # a binder, (x : A)
                        close()
                        self.term(sign + 1, c)
                    else:
                        call.append(Unit(k, c + 1, "group"))
                        if mark == ".":  # a line, (i. A)
                            self.term(sign + 1, c)
                        else:
                            for a, b in text.split(k + 1, c, ","):
                                self.term(a, b)
                elif word == "{":
                    for a, b in text.split(k + 1, c, ";"):
                        sign = text.find(a, b, "=", ":")
                        if sign is not None:
                            self.term(sign + 1, b)
                    if k > lo and toks[k - 1].text == "record":
                        close()
                    else:
                        call.append(Unit(k, c + 1, "implicit"))
                elif word == "[":
                    close()
                    for a, b in text.split(k + 1, c, "|"):
                        arrow = text.find(a, b, "↦")
                        self.term(a if arrow is None else arrow + 1, b)
                else:
                    close()
                k = c + 1
            elif word == "λ":
                close()
                dot = text.find(k, hi, ".")
                if dot is not None:
                    self.term(dot + 1, hi)
                return
            elif word == "let":
                close()
                depth, end = 0, None
                for j in text.level(k, hi):
                    depth += (toks[j].text == "let") - (toks[j].text == "in")
                    if depth == 0:
                        end = j
                        break
                if end is None:
                    return
                colon, equals = text.find(k, end, ":"), text.find(k, end, "=")
                if equals is not None:
                    if colon is not None and colon < equals:
                        self.term(colon + 1, equals)
                    self.term(equals + 1, end)
                self.term(end + 1, hi)
                return
            else:
                if word.startswith(".") and len(word) > 1 and call:
                    call[-1] = call[-1]._replace(
                        hi=k + 1
                    )  # a projection belongs to what it is taken of
                elif self.atom(word):
                    kind = (
                        "numeral"
                        if word.isdigit()
                        else "string"
                        if word[0] == '"'
                        else "name"
                    )
                    call.append(Unit(k, k + 1, kind))
                else:
                    close()
                k += 1
        close()


# What the texts declare: each name's shape, the constructors of each data type, the fields of each record.


def positions(text, lo, hi):
    """The types, as written, of the explicit arguments of the type that the tokens from lo to hi write, and the first word of its result."""
    toks, found = text.toks, []
    parts = text.split(lo, hi, "→")
    for n, (a, b) in enumerate(parts):
        groups = list(text.level(a, b))
        binders = all(
            k in text.pairs
            and toks[k].text in "({"
            and text.find(k + 1, text.pairs[k], ":") is not None
            for k in groups
        )
        if binders and n + 1 < len(parts):
            for k in groups:
                colon = text.find(k + 1, text.pairs[k], ":")
                if toks[k].text == "(":
                    found += [pb.squeezed(text.written(colon + 1, text.pairs[k]))] * (
                        colon - k - 1
                    )
        elif n + 1 < len(parts):
            found.append(pb.squeezed(text.written(a, b)))
        else:
            return found, toks[a].text
    return found, ""


class Index:
    """By a name's last part: the shapes that definitions of that name have, and its fellows, if it is a constructor or a field."""

    def __init__(self):
        self.shapes = collections.defaultdict(
            set
        )  # name -> {(how many explicit arguments, the result's first word)}
        self.types = collections.defaultdict(
            list
        )  # name -> [the explicit arguments' types as written]
        self.fellows = collections.defaultdict(
            set
        )  # ("constructor" | "field", name) -> the other constructors of its data type with as many explicit arguments, or the other fields of its record

    def add(self, source):
        text = pb.Text(source)
        if text.pairs is None:
            return

        def of(definitions):
            for d in definitions:
                types, head = positions(text, d.colon + 1, d.signature_end)
                self.shapes[d.name].add((len(types), head))
                self.types[d.name].append(types)
                for clause in d.clauses:
                    of(clause.helpers)

        of(pb.outline(text))
        self.blocks(text, 0, len(text.toks))

    def blocks(self, text, lo, hi):
        toks = text.toks
        for a, b in pb.items(text, lo, hi):
            head = pb.past_marks(toks, a, b)
            word = pb.first_word(text, head, b)
            if word in ("module", "mutual"):
                body = (
                    head + 1
                    if word == "mutual"
                    else (text.find(head, b, "where") or b - 1) + 1
                )
                self.blocks(text, body, b)
            elif word in ("data", "record"):
                where = text.find(head, b, "where")
                if where is None:
                    continue
                members = collections.defaultdict(list)
                for x, y in pb.items(text, where + 1, b):
                    colon = text.find(x, y, ":")
                    if colon is None:
                        continue
                    names = [
                        toks[k].text
                        for k in range(x, colon)
                        if toks[k].text not in RESERVED
                    ]
                    types, result = positions(text, colon + 1, y)
                    for name in names:
                        members[len(types) if word == "data" else 0].append(name)
                        self.shapes[name].add((len(types), result))
                        self.types[name].append(types)
                what = "constructor" if word == "data" else "field"
                for names in members.values():
                    for name in names:
                        self.fellows[what, name] |= set(names) - {name}


def in_scope(text):
    """The items that the file's use and from lines bring, each with the name that it has where it is declared."""
    toks, found = text.toks, {}
    for a, b in pb.items(text, 0, len(toks)):
        head = pb.past_marks(toks, a, b)
        if pb.first_word(text, head, b) != "use":
            continue
        # (the list begins behind the dot of a.b.{c}, or behind the use of a from line; a line with no list brings a module)
        before = text.find(head + 1, b, ".", "use")
        words = [t.text for t in toks[before + 1 : b]] if before else []
        if words[:1] == ["*"]:
            continue  # a glob
        for k, word in enumerate(words):
            if word in WORDS | {"{", "}"} or words[k + 1 : k + 2] in (["."], ["as"]):
                continue
            declared = words[k - 2] if k > 1 and words[k - 1] == "as" else word
            found[word.split(".")[-1]] = declared.split(".")[-1]
    return found


# The slips. Each is one small change by tokens, with what stood there and what stands there now.


def other_fields(field, index):
    """The labels that a slip may put for the label 'field'."""
    if field.isdigit():
        return [str(int(field) + 1)] + ([str(int(field) - 1)] if int(field) else [])
    return close_to(field, index.fellows.get(("field", field), ()))[:2]


class Slip(typing.NamedTuple):
    kind: str
    where: str  # "statement", "proof", or "line" (a definition's unfolding line)
    definition: (
        str  # the definition of the file, or of a mod _ block, that it stands in
    )
    edits: tuple  # ((start, end, new text), ...): the characters of the source from start to end give way to the new text
    was: str  # what an author would say stood there
    now: str  # and what stands there now
    pair: tuple  # the words by which the slip may show in a refusal: (those of the one side, those of the other)
    like_typed: bool  # by the signatures as written, what was put there looks like what stood there: such slips are chosen first


def distinct(was, now):
    """The words that the one text has and the other lacks, each way; brackets, commas and the like are no words."""
    dull = WORDS | set(pb.OPENS) | pb.CLOSES
    a = collections.Counter(t.text for t in pb.tokens(was) if t.text not in dull)
    b = collections.Counter(t.text for t in pb.tokens(now) if t.text not in dull)
    return tuple(sorted((a - b).keys())), tuple(sorted((b - a).keys()))


def close_to(name, others):
    """The others, those that are spelled most like the name first."""

    def apart(other):
        front = len(os.path.commonprefix([name, other]))
        back = len(os.path.commonprefix([name[::-1], other[::-1]]))
        return max(len(name), len(other)) - min(front + back, len(name), len(other))

    return sorted(others, key=lambda o: (apart(o), o))


class Maker:
    """The slips that can be planted in one file."""

    def __init__(self, source, index, ops):
        self.source, self.index, self.ops = source, index, ops
        self.text = pb.Text(source)
        self.toks = self.text.toks
        if self.text.pairs is None:
            raise ValueError("this tool cannot pair the file's brackets")
        self.definitions = pb.outline(self.text)
        self.brought = in_scope(self.text)
        own = Index()
        own.blocks(self.text, 0, len(self.toks))
        self.brought.update(
            {name: name for what, name in own.fellows if what == "constructor"}
        )

    def written(self, unit):
        return self.text.written(unit.lo, unit.hi)

    def span(self, lo, hi):
        return self.toks[lo].start, self.toks[hi - 1].end

    def one(self, kind, where, d, lo, hi, now, like_typed=False, pair=None):
        start, end = self.span(lo, hi)
        was = self.source[start:end]
        return Slip(
            kind,
            where,
            d.name,
            ((start, end, now),),
            was,
            now,
            pair or distinct(was, now),
            like_typed,
        )

    def gone(self, kind, where, d, lo, hi):
        """The tokens from lo to hi go, with the spaces before them."""
        start, end = self.span(lo, hi)
        was = self.source[start:end]
        while start > 0 and self.source[start - 1] == " ":
            start -= 1
        return Slip(
            kind, where, d.name, ((start, end, ""),), was, "", distinct(was, ""), False
        )

    def names_here(self, d):
        """The names that can be written in d: what the use lines bring, the file's constructors, and the file's definitions that begin before d."""
        found = dict(self.brought)
        for other in self.definitions:
            if other.lo < d.lo:
                found[other.name] = other.name
        return found

    def ranges(self, d):
        """(where, lo, hi, the variables that the clause's left-hand side names) for d's statement and for each right-hand side of d and its helpers."""
        found = [("statement", d.colon + 1, d.signature_end, ())]
        known = self.names_here(d)

        def of(definition):
            for clause in definition.clauses:
                left = tuple(
                    dict.fromkeys(
                        t.text
                        for t in self.toks[clause.lo + 1 : clause.equals]
                        if pb.PLAIN_NAME.match(t.text)
                        and t.text not in known
                        and t.text not in WORDS
                    )
                )
                found.append(("proof", clause.equals + 1, clause.body_end, left))
                for helper in clause.helpers:
                    of(helper)

        of(d)
        return found

    def of(self, d):
        """Every slip that this tool knows to plant in d, by kind and by where it stands."""
        found = collections.defaultdict(list)
        toks, index = self.toks, self.index
        names = self.names_here(d)
        declared = {
            written: index.shapes.get(real, set()) for written, real in names.items()
        }
        for where, lo, hi, variables in self.ranges(d):
            read = Read(self.text, self.ops)
            read.term(lo, hi)
            for call in read.calls:
                explicit = [u for u in call[1:] if u.kind != "implicit"]
                head = self.written(call[0]) if call[0].kind == "name" else None
                types = next(
                    (
                        t
                        for t in index.types.get(names.get(head, head), [])
                        if len(t) >= len(explicit)
                    ),
                    None,
                )
                # two arguments change places: of one type by the head's signature, or failing that two neighbors
                pairs = [
                    (a, b, True)
                    for i, a in enumerate(explicit)
                    for j, b in enumerate(explicit)
                    if i < j and types and types[i] == types[j]
                ] or [(a, b, False) for a, b in itertools.pairwise(explicit)]
                for a, b, alike in pairs:
                    x, y = self.written(a), self.written(b)
                    if x != y:
                        edits = (
                            (*self.span(a.lo, a.hi), y),
                            (*self.span(b.lo, b.hi), x),
                        )
                        found["swap", where].append(
                            Slip(
                                "swap",
                                where,
                                d.name,
                                edits,
                                f"{x} … {y}",
                                f"{y} … {x}",
                                distinct(x, y),
                                alike,
                            )
                        )
                for n, u in enumerate(explicit):
                    found["argument-dropped", where].append(
                        self.gone("argument-dropped", where, d, u.lo, u.hi)
                    )
                    text = self.written(u)
                    found["argument-doubled", where].append(
                        self.one(
                            "argument-doubled",
                            where,
                            d,
                            u.lo,
                            u.hi,
                            f"{text} {text}",
                            pair=(tuple(distinct(text, "")[0]), ()),
                        )
                    )
                for u in call:
                    if u.kind == "implicit":
                        continue
                    word = toks[u.lo].text
                    if (
                        u.kind == "numeral"
                        and u.hi == u.lo + 1
                        and toks[u.lo - 1].text != "Type"
                    ):
                        n = int(word)
                        for other in (n + 1, n - 1):
                            if other >= 0:
                                found["numeral", where].append(
                                    self.one(
                                        "numeral",
                                        where,
                                        d,
                                        u.lo,
                                        u.hi,
                                        str(other),
                                        True,
                                    )
                                )
                    if u.kind == "name":
                        real = names.get(word, word)
                        first, *labels = word.split(".")  # (x.f.g)
                        if first in variables:
                            for other in variables:
                                if other != first:
                                    now = ".".join([other, *labels])
                                    found["variable", where].append(
                                        self.one(
                                            "variable", where, d, u.lo, u.lo + 1, now
                                        )
                                    )
                        for n, field in enumerate(labels):
                            for other in other_fields(field, index):
                                now = [first, *labels[:n], other, *labels[n + 1 :]]
                                found["field", where].append(
                                    self.one(
                                        "field", where, d, u.lo, u.lo + 1, ".".join(now)
                                    )
                                )
                        fellows = [
                            w
                            for w, r in names.items()
                            if r in index.fellows.get(("constructor", real), ())
                        ]
                        for other in close_to(word, fellows)[:3]:
                            found["constructor", where].append(
                                self.one(
                                    "constructor", where, d, u.lo, u.lo + 1, other, True
                                )
                            )
                        if not fellows and word in declared and word not in variables:
                            alike = [
                                w
                                for w, s in declared.items()
                                if w != word and s & declared[word] and w != d.name
                            ]
                            for other in close_to(word, alike)[:3]:
                                found["sibling", where].append(
                                    self.one(
                                        "sibling", where, d, u.lo, u.lo + 1, other, True
                                    )
                                )
                    for k in range(u.lo + 1, u.hi):
                        if u.kind != "group" or k >= self.text.pairs[u.lo] + 1:
                            before, _, last = toks[k].text.rpartition(".")
                            for other in other_fields(last, index):
                                now = f"{before}.{other}"
                                found["field", where].append(
                                    self.one("field", where, d, k, k + 1, now)
                                )
            if where == "proof":
                for op, members in read.chains:
                    for n, (a, b) in enumerate(members):
                        if toks[a].text in ("λ", "let") or (
                            op == "$" and n + 1 == len(members)
                        ):
                            continue
                        # (qed W [] ∵ a $ b $ c: the chain's first member is a; a member with another operator in it is left alone)
                        others = [
                            k
                            for k in self.text.level(a, b)
                            if toks[k].text in self.ops or toks[k].text in WORDS
                        ]
                        if others and n == 0:
                            a = others[-1] + 1
                        elif others:
                            continue
                        if a >= b:
                            continue
                        # (a member goes with the operator after it; the last one with the operator before it)
                        if n + 1 < len(members):
                            start, end = (
                                toks[a].start,
                                toks[members[n + 1][0]].start,
                            )  # (a may have moved: see above)
                        else:
                            start, end = (
                                toks[members[n - 1][1] - 1].end,
                                toks[b - 1].end,
                            )
                        was = self.text.written(a, b)
                        found["step-dropped", where].append(
                            Slip(
                                "step-dropped",
                                where,
                                d.name,
                                ((start, end, ""),),
                                was,
                                "",
                                ((toks[a].text,), ()),
                                False,
                            )
                        )
                        found["step-doubled", where].append(
                            Slip(
                                "step-doubled",
                                where,
                                d.name,
                                ((toks[a].start, toks[a].start, f"{was} {op} "),),
                                was,
                                f"{was} {op} {was}",
                                ((toks[a].text,), ()),
                                False,
                            )  # fmt: skip
                        )
                found["refl", where].append(self.one("refl", where, d, lo, hi, "refl"))
        self.line(d, found)
        self.gains(d, found)
        return found

    def line(self, d, found):
        """d's unfolding line goes, or one of its names."""
        toks = self.toks
        if not (
            d.clauses
            and d.signature_end < d.clauses[0].lo
            and toks[d.signature_end].text == "unfolding"
        ):
            return
        first, last = d.signature_end, d.clauses[0].lo
        start, end = toks[first - 1].end, toks[last - 1].end
        was = pb.squeezed(self.text.written(first, last))
        found["unfolding-dropped", "line"].append(
            Slip(
                "unfolding-dropped",
                "line",
                d.name,
                ((start, end, ""),),
                was,
                "",
                distinct(was, ""),
                False,
            )
        )
        if last - first > 2:
            for k in range(first + 1, last):
                found["unfolding-dropped", "line"].append(
                    self.gone("unfolding-dropped", "line", d, k, k + 1)
                )

    def gains(self, d, found):
        """d's signature gets one more explicit argument, a second one of a type that it has, and each clause a _ for it: what d's users then meet."""
        toks, text = self.toks, self.text
        used_later = any(t.text == d.name for t in toks[d.hi :])
        itself = any(t.text == d.name for c in d.clauses for t in toks[c.equals : c.hi])
        if not used_later or itself or not d.clauses:
            return
        # the signature's leading binders: (where it opens, its colon, where it closes, how many explicit arguments stand up to its end)
        leading, k, so_far = [], d.colon + 1, 0
        while k < d.signature_end and k in text.pairs and toks[k].text in "({":
            colon = text.find(k + 1, text.pairs[k], ":")
            if colon is None:
                break
            if toks[k].text == "(":
                so_far += colon - k - 1
                leading.append((k, colon, text.pairs[k], so_far))
            k = text.pairs[k] + 1
            if k < d.signature_end and toks[k].text == "→":
                k += 1
        for opened, colon, closed, so_far in leading:
            edits = [
                (
                    toks[closed].end,
                    toks[closed].end,
                    f" (lm· : {text.written(colon + 1, closed)})",
                )
            ]
            for clause in d.clauses:
                if toks[clause.lo].text != d.name:
                    return
                patterns = [
                    j
                    for j in text.level(clause.lo + 1, clause.equals)
                    if toks[j].text != "{"
                ]
                if len(patterns) < so_far:
                    break
                last = patterns[so_far - 1]
                at = toks[text.pairs.get(last, last)].end
                edits.append((at, at, " _"))
            else:
                was = pb.squeezed(text.written(opened, closed + 1))
                found["signature-gains", "statement"].append(
                    Slip(
                        "signature-gains",
                        "statement",
                        d.name,
                        tuple(edits),
                        was,
                        was + edits[0][2],
                        ((), ()),
                        True,
                    )
                )


def chosen(found, seed, path, per_kind, kinds, taken=()):
    """At most per_kind * times slips of each kind and place, by the seed; those that are like_typed go first. 'kinds': kind -> (times, one_in): the
    kind is planted in one definition of one_in. 'taken': leave these out, and ignore one_in."""
    out = []
    for (kind, where), slips in sorted(found.items()):
        if kind not in kinds:
            continue
        times, one_in = kinds[kind]
        lot = hashlib.sha256(
            f"{seed}:{path}:{slips[0].definition}:{kind}".encode()
        ).digest()
        if one_in > 1 and not taken and int.from_bytes(lot[:4], "big") % one_in:
            continue
        most = per_kind * times
        fresh = [s for s in dict.fromkeys(slips) if s not in taken]
        order = random.Random(
            f"{seed}:{path}:{fresh[0].definition}:{kind}:{where}" if fresh else ""
        )
        order.shuffle(fresh)
        fresh.sort(key=lambda s: not s.like_typed)
        out += fresh[:most]
    return out


def planted(source, slip):
    """The text with the slip in it, and the first byte of the slip's first edit there."""
    text, ranges = pb.lay(source, [(a, b, [("slip", new)]) for a, b, new in slip.edits])
    return text, ranges[0][0]


def name_of(path, slip):
    return hashlib.sha256(
        json.dumps([path, slip.kind, slip.edits], ensure_ascii=False).encode("utf8")
    ).hexdigest()[:16]


# Planting a slip, alone in its file, and keeping what antt says.

MIDDLE = re.compile(r"…\[(\d+) bytes\]…")
MARK = re.compile(
    r"…\[\d+ bytes\]…|…\[\+\d+ bytes\]|…\[cut: [^\]]*\]|…\[not reached\]|\((?:this type is )?not shown: [^)]*\)"
)
HOLE = "lm"
LET = "lm·"


def size(text):
    return len(text.encode("utf8"))


def told_size(quoted):
    """How long a quoted text says that it is: its bytes, with what its marks say was taken out. And whether that is a floor: the text's end is cut."""
    if quoted is None:
        return None, False
    out = sum(int(n) - size(f"…[{n} bytes]…") for n in MIDDLE.findall(quoted))
    return size(quoted) + out, bool(
        re.search(r"…\[cut: |…\[\+\d+ bytes\]|not shown: ", quoted)
    )


def glued(shown):
    return shown.get("glued") if isinstance(shown, dict) else None


def block_of(output, error):
    """What antt check prints of the error: its line, and the lines under it that are indented."""
    span = error.get("span") or {}
    if not span.get("start"):
        return None
    head = f":{span['start'][0]}:{span['start'][1]}: {error.get('kind')}"
    lines = output.split("\n")
    for n, line in enumerate(lines):
        if head in line and not line.startswith(" "):
            m = n + 1
            while m < len(lines) and lines[m].startswith("  "):
                m += 1
            return "\n".join(lines[n:m])
    return None


def whole_sides(farm, text, error):
    """The two sides written out whole, by a second text: what stands at the error's place, T, gives way to (let lm· = (T) in ?lm). The hole's goal
    is the type that is expected there and lm·'s line has the type that was found, each up to the 64 KiB of a goal's record."""
    span = (error.get("span") or {}).get("bytes")
    if not span or span[0] >= span[1]:
        return {"why_not": "the error has no place"}
    raw = text.encode("utf8")
    # (antt's spans count bytes, and leave out the brackets that close an application's last argument)
    first, after = pb.with_its_brackets(
        text, len(raw[: span[0]].decode("utf8")), len(raw[: span[1]].decode("utf8"))
    )
    why = "antt gave no report"
    for form in ("(let {} = ({}) in ?{})", "(let {} : _ = ({}) in ?{})"):
        new = text[:first] + form.format(LET, text[first:after], HOLE) + text[after:]
        report = farm.report(new, holes=True)
        if pb.stop_of(report):
            why = "the file stops: " + str(pb.stop_of(report).get("kind"))
            continue
        goals = pb.goals_by_name(report).get(HOLE)
        if not goals:
            why = "the hole is not reached"
            continue
        goal = goals[0]
        line = next(
            (e for e in goal.get("context") or [] if e.get("name") == LET), None
        )
        return {
            "expected": glued(goal.get("goal")),
            "found": glued((line or {}).get("type")),
            "expected_unfolded": (goal.get("goal") or {}).get("normal"),
            "form": form.format(LET, "T", HOLE),
        }
    return {"why_not": why}


def uncapped(farm, path, text, name, error):
    """The same error as a build of antt tells it whose caps on a message's terms are raised (README.md, "The uncapped build"): its two sides and its message."""
    o = farm.options
    cache = farm.cache + "-whole"
    if not os.path.exists(cache):
        pb.linked_copy(os.path.join(o.out, "work", "cache-whole"), cache)
    farm.put(text)
    try:
        ran = subprocess.run(
            [o.whole_antt, "report", os.path.join(farm.root, path), *o.flags], capture_output=True, timeout=o.seconds,
            env=dict(os.environ, ANTT_CACHE_DIR=cache),
        )  # fmt: skip
        report = json.loads(ran.stdout)
    except (subprocess.TimeoutExpired, ValueError):
        return {"why_not": "no report"}
    mine = next(
        (d for d in report.get("declarations") or [] if d["name"] == name), None
    )
    if (
        pb.stop_of(report)
        or not mine
        or mine["status"] in ("admitted", "axiom", "skipped")
    ):
        return {"why_not": "not refused there"}
    its = pb.first_fault(mine)
    if (its.get("kind"), (its.get("span") or {}).get("bytes")) != (
        error.get("kind"),
        (error.get("span") or {}).get("bytes"),
    ):
        return {"why_not": "another error"}
    expected, found = sides_of(its)
    return {
        "expected": expected,
        "found": found,
        "message": str(its.get("message") or ""),
    }


def tried(farm, project, path, source, slip, options, keep=False):
    """The slip's row: what antt says of the file with that one slip in it. 'keep': if the refusal tells two sides it is kept whole, however short."""
    text, at = planted(source, slip)
    before = source[: slip.edits[0][0]]
    a_row = {
        "tool": VERSION, "id": name_of(path, slip), "seed": options.seed, "project": project, "file": path,
        "source": hashlib.sha256(source.encode("utf8")).hexdigest()[:16], "definition": slip.definition, "kind": slip.kind,
        "where": slip.where, "edits": [list(e) for e in slip.edits], "was": slip.was, "now": slip.now, "pair": [list(p) for p in slip.pair],
        "like_typed": slip.like_typed, "line": before.count("\n") + 1, "column": len(before) - before.rfind("\n"), "byte": at,
    }  # fmt: skip
    began = time.monotonic()
    report = farm.report(text, holes=False)
    # (wall clock, of the one call of 'antt report' that every slip gets: for what a way of printing costs, on two builds run alike)
    a_row["seconds"] = round(time.monotonic() - began, 3)
    stopped = pb.stop_of(report)
    if stopped:
        a_row.update(
            outcome="no report" if stopped is pb.NO_REPORT else "the file stops",
            error_kind=str(stopped.get("kind")),
        )
        return a_row
    unadmitted = [
        d for d in report["declarations"] if d["status"] not in ("admitted", "axiom")
    ]
    refused = [d for d in unadmitted if d["status"] != "skipped"]
    if not refused:
        a_row.update(outcome="admitted")
        return a_row
    error = pb.first_fault(refused[0])
    sides = sides_of(error)
    told = [told_size(s) for s in sides]
    kin = None not in sides
    long = kin and any(n > options.long or floor for n, floor in told)
    a_row.update(
        outcome="refused", declaration=pb.short(refused[0]["name"]), refused=len(refused), skipped=len(unadmitted) - len(refused),
        own=pb.short(refused[0]["name"]) == pb.reported(slip.definition), error_kind=str(error.get("kind")), kin=kin, long=bool(long),
        message_bytes=size(str(error.get("message") or "")), told=[n for n, _ in told], floor=[f for _, f in told],
        form=None if not kin else "expected and found" if None not in (error.get("expected"), error.get("actual")) else FROM_THE_SENTENCE,
    )  # fmt: skip
    if not kin or not (long or keep or int(a_row["id"], 16) % options.one_in == 0):
        return a_row
    a_row["error"] = error
    a_row["help"] = (refused[0].get("unfolding_help") or {}).get("outcome")
    # (as an author calls it: in the project's folder, so that the lines begin with the path below it)
    ran = farm.antt(
        ["check", os.path.relpath(path, project)], cwd=os.path.join(farm.root, project)
    )
    output = ran.stdout.decode("utf8", "replace") if ran else ""
    a_row["check"] = block_of(output, error)
    a_row["check_before"] = (
        size(output.split(a_row["check"])[0]) if a_row["check"] else None
    )
    if options.whole_antt:
        a_row["uncapped"] = uncapped(farm, path, text, refused[0]["name"], error)
    # (a hole shows the types that meet at a place, not the two sides of a comparison that had to wait)
    if options.hole and a_row["form"] == "expected and found":
        a_row["whole"] = whole_sides(farm, text, error)
    return a_row


INDEX, OPS, FARM, BESIDE = None, None, None, None


def take_a_farm(options, numbers, index, ops):
    global INDEX, OPS, FARM, BESIDE
    INDEX, OPS = index, ops
    number = numbers.get()
    FARM = pb.Farm(options, number)
    BESIDE = pb.Farm(options.second, number) if options.second else None


def as_slip(r):
    return Slip(
        r["kind"], r["where"], r["definition"], tuple(tuple(e) for e in r["edits"]), r["was"], r["now"],
        tuple(tuple(p) for p in r["pair"]), r["like_typed"],
    )  # fmt: skip


def tripped(path, e):
    return {
        "file": path,
        "outcome": "this tool failed",
        "why": f"{type(e).__name__}: {e}"[:300],
    }


def work(job):
    """Some definitions of one file, or some slips of an earlier run: their rows, and if this tool trips, one more row that says what went wrong."""
    project, path, first, after, again = job
    options = FARM.options
    rows = []
    try:
        with open(os.path.join(options.tree, path), encoding="utf8") as f:
            source = f.read()
        FARM.begin(path)
        if BESIDE:
            BESIDE.begin(path)
        if again is not None:
            for r in again:
                if (
                    r["source"]
                    != hashlib.sha256(source.encode("utf8")).hexdigest()[:16]
                ):
                    rows.append(
                        {
                            **{k: r[k] for k in ("id", "file", "kind", "where")},
                            "outcome": "the file has changed",
                        }
                    )
                else:
                    # (which of two programs goes first hangs on the slip's name, so neither has the first turn more often)
                    both = [FARM, BESIDE] if BESIDE else [FARM]
                    made = {
                        farm: tried(farm, project, path, source, as_slip(r), farm.options, bool(r.get("measure") or r.get("kept")))
                        for farm in (both if int(r["id"], 16) % 2 == 0 else both[::-1])
                    }  # fmt: skip
                    for farm in both:
                        # (the two whole sides depend on the slip and the text, not on how a build words its message: what this run's first
                        # program or an earlier run was told of them holds for every program)
                        for truth in ("uncapped", "whole"):
                            known = made[FARM].get(truth) or r.get(truth)
                            if (
                                made[farm].get("error")
                                and known
                                and not made[farm].get(truth)
                            ):
                                made[farm][truth] = known
                        if farm is BESIDE:
                            made[farm]["beside"] = True
                        rows.append(made[farm])
            return rows
        maker = Maker(source, INDEX, OPS)
        for d in maker.definitions[first:after]:
            found = maker.of(d)
            taken = chosen(found, options.seed, path, options.per_kind, options.kinds)
            mine = [tried(FARM, project, path, source, s, options) for s in taken]
            # where a definition gives a long refusal, more slips of every kind are planted in it
            if options.deep > options.per_kind and any(r.get("long") for r in mine):
                more = chosen(
                    found,
                    options.seed,
                    path,
                    options.deep - options.per_kind,
                    options.kinds,
                    set(taken),
                )
                mine += [tried(FARM, project, path, source, s, options) for s in more]
            rows += mine
        return rows
    except Exception as e:
        # a file that this tool trips over is counted, and the run goes on
        return rows + [tripped(path, e)]
    finally:
        shutil.rmtree(FARM.cache + "-whole", ignore_errors=True)
        for farm in (FARM, BESIDE):
            try:
                if farm:
                    farm.end()
            except Exception as e:
                rows.append(tripped(path, e))


def sources_of(options):
    found = {}
    # (in one order whatever the run: of two definitions of one name the first that is met is asked for its arguments' types)
    for project in options.all_projects:
        for folder in sorted({project, *pb.library_folders(options.tree, project)}):
            for at, below, names in os.walk(os.path.join(options.tree, folder)):
                below.sort()
                for n in sorted(names):
                    if n.endswith(".antt"):
                        p = os.path.join(at, n)
                        if p not in found:
                            with open(p, encoding="utf8") as f:
                                found[p] = f.read()
    return found


def files_of(options):
    return [
        (project, p)
        for project in options.projects
        for p in pb.texts_of(options.tree, project)
        if (not options.only or options.only in p)
        and not any(part in p for part in options.excepted)
    ]


def made_ready(options):
    """OUT/work made anew, an earlier run's rows and table gone, and the cache filled by a check of each project. Gives the Farm that filled it."""
    work_folder = os.path.join(options.out, "work")
    for earlier in (work_folder, os.path.join(options.out, "beside")):
        if os.path.exists(earlier):
            shutil.rmtree(earlier)
    os.makedirs(work_folder)
    for earlier in ("rows.jsonl", "table.txt"):
        if os.path.exists(os.path.join(options.out, earlier)):
            os.remove(os.path.join(options.out, earlier))
    first = pb.Farm(options, "fill")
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
            f"filling the cache of {os.path.basename(options.antt)}, {project}: {last[:200]}",
            flush=True,
        )
    return first


def run(options, again=None):
    work_folder = os.path.join(options.out, "work")
    sources = sources_of(options)
    ops, index = operator_parts(sources.values()), Index()
    for source in sources.values():
        index.add(source)
    jobs = []
    if again is None:
        for project, p in files_of(options):
            text = pb.Text(sources[os.path.join(options.tree, p)])
            # (a file whose brackets this tool cannot pair gets one job, which trips over it and says so)
            n = len(pb.outline(text)) if text.pairs is not None else 1
            jobs += [
                (project, p, a, min(a + options.chunk, n), None)
                for a in range(0, n, options.chunk)
            ]
    else:
        by_file = collections.defaultdict(list)
        for r in again:
            by_file[r["project"], r["file"]].append(r)
        for (project, p), rows in sorted(by_file.items()):
            jobs += [
                (project, p, 0, 0, rows[a : a + 4 * options.chunk])
                for a in range(0, len(rows), 4 * options.chunk)
            ]
    if not jobs:
        called_incorrectly(
            "no file is left to work on: see --project, --only and --except"
        )
    first = made_ready(options)
    if options.second:
        made_ready(options.second)
    if options.whole_antt:
        os.makedirs(os.path.join(work_folder, "cache-whole"))
        for project in options.all_projects:
            subprocess.run(
                [options.whole_antt, "check", "-j", str(options.jobs), ".", *options.flags], cwd=os.path.join(first.root, project),
                capture_output=True, env=dict(os.environ, ANTT_CACHE_DIR=os.path.join(work_folder, "cache-whole")),
            )  # fmt: skip
    numbers = multiprocessing.Manager().Queue()
    for number in range(options.jobs):
        numbers.put(number)
    random.Random(options.seed).shuffle(
        jobs
    )  # (so that one long file's parts do not all come last)
    done = 0
    second_rows = (
        os.path.join(options.second.out, "rows.jsonl") if options.second else os.devnull
    )
    with (
        open(os.path.join(options.out, "rows.jsonl"), "w", encoding="utf8") as f,
        open(second_rows, "w", encoding="utf8") as g,
    ):
        with concurrent.futures.ProcessPoolExecutor(
            options.jobs,
            initializer=take_a_farm,
            initargs=(options, numbers, index, ops),
        ) as pool:
            for rows in pool.map(work, jobs):
                for r in rows:
                    if r.get("error"):
                        r["measure"] = measure(r)
                    (g if r.pop("beside", False) else f).write(
                        json.dumps(r, ensure_ascii=False) + "\n"
                    )
                done += 1
                if done % 100 == 0:
                    f.flush()
                    print(f"{done} of {len(jobs)} jobs", flush=True)
    shutil.rmtree(work_folder)
    if options.second:
        shutil.rmtree(os.path.join(options.second.out, "work"))
    rows = read_rows(os.path.join(options.out, "rows.jsonl"))
    text = table(rows)
    with open(os.path.join(options.out, "table.txt"), "w", encoding="utf8") as f:
        f.write(text)
    print(text, end="")
    if options.second:
        rows += read_rows(second_rows)
    not_whole = ("no report", "this tool failed", "the file has changed")
    return 3 if any(r["outcome"] in not_whole for r in rows) else 0


def write_rows(path, rows):
    """(The rows are all made before the file is opened: it may be one that they were read from.)"""
    with open(path, "w", encoding="utf8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")


def read_rows(path):
    with open(path, encoding="utf8") as f:
        return [json.loads(line) for line in f if line.strip()]


# The measure: does the refusal show the place where its two sides differ? It reads a row's texts alone, so it can be run again.

LEADS = (
    ("as printed, the", "as printed"),
    ("computed as far as they go, the", "computed"),
    ("compared part by part", "part by part"),
)
CLASSES = (
    "POINTED",
    "IN VIEW",
    "COMPUTED PAIR",
    "CUT AWAY",
    "ALIKE",
    "NOTHING",
    "NOT KNOWN",
)
# (a mismatch of types tells what is expected and found; of values, found and required; of an equation's sides, left and right)
ROLES = {"expected": 0, "required": 0, "left": 0, "found": 1, "right": 1}
# (a comparison that had to wait is told as its two sides with this sign between them, and its report has no 'expected' and 'actual')
HELD_TO = "≟"
FROM_THE_SENTENCE = "L ≟ R"
AFTER = re.compile(r"^\((" + "|".join(ROLES) + r")\)")
BETWEEN = re.compile(r"^\((?:" + "|".join(ROLES) + r")\) and$")


def plain(text):
    """A text with the numbers taken off its unsolved ?N: ?774 of one run is ?12 of another."""
    return re.sub(r"\?(ℓ?)\d+", r"?\1", text)


class Quoted(typing.NamedTuple):
    clause: str  # "sentence", "as printed", "computed", "part by part", or None
    shape: str  # "pair": the two parts that differ; "sides": the two sides
    role: int  # 0: of the expected side; 1: of the found one; None: of neither
    text: str
    start: int  # where the text begins in the message, in characters


def quoted_in(message):
    """What stands between backticks in a message, and what the words around it say that it is."""
    parts, found, at, clause = message.split("\x60"), [], 0, None
    for n, part in enumerate(parts):
        if n % 2 == 0:
            place, label = max((part.rfind(lead), label) for lead, label in LEADS)
            if place >= 0:
                clause = label
        else:
            before = pb.squeezed(parts[n - 1])
            following = pb.squeezed(parts[n + 1]) if n + 1 < len(parts) else ""
            after = AFTER.match(following)
            role, where, shape = None, clause, "pair"
            if before.endswith("expected type") or following.startswith(HELD_TO):
                role, where, shape, clause = 0, "sentence", "sides", None
            elif before.endswith(("but this has type", HELD_TO)):
                role, where, shape, clause = 1, "sentence", "sides", None
            elif after and not before.endswith("right after"):
                role = ROLES[after.group(1)]
                shape = (
                    "sides"
                    if before.endswith(" are") or BETWEEN.match(before)
                    else "pair"
                )
            found.append(Quoted(where, shape, role, part, at))
        at += len(part) + 1
    return found


def told_together(message, sides=(None, None)):
    """The places of a message that quote something of the expected side and something of the found one: (clause, shape, the one, the other).
    'sides': the two sides as the report's data has them, by which a sentence in other words than a type mismatch's is known."""
    found, waiting = [], None
    spans = quoted_in(message)
    for q in spans:
        if q.role is None:
            continue
        if (
            waiting
            and waiting.role != q.role
            and (waiting.clause, waiting.shape) == (q.clause, q.shape)
        ):
            found.append(
                (q.clause, q.shape, *sorted((waiting, q), key=lambda x: x.role))
            )
            waiting = None
        else:
            waiting = q
    if not any(c == "sentence" for c, *_ in found) and None not in sides:
        one = next((q for q in spans if q.text == sides[0]), None)
        other = next((q for q in spans if q.text == sides[1] and q is not one), None)
        if one and other:
            found.append(("sentence", "sides", one, other))
    return found


def sides_of(error):
    """The two sides of a refusal: the report's 'expected' and 'actual'; if one is missing, what its message's sentence quotes; if there is no such
    sentence either, None for what is missing."""
    sides = [glued(error.get("expected")), glued(error.get("actual"))]
    if None in sides:
        told = [
            (a.text, b.text)
            for clause, _, a, b in told_together(str(error.get("message") or ""))
            if clause == "sentence"
        ]
        sides = list(told[0]) if told else sides
    return sides


def pieces(text):
    """What a quoted text shows: (where it begins in the text, the piece), for each piece between its marks."""
    found, at = [], 0
    for mark in MARK.finditer(text):
        found.append((at, text[at : mark.start()]))
        at = mark.end()
    found.append((at, text[at:]))
    return [(a, p) for a, p in found if p.strip()]


# A text that antt's printer cuts is written in full, ◌∷◌ {A = ℕ} 1 [] for 1 ∷ []; the uncapped build writes the short form of the same
# term. Both have the same WORDS: the tokens in order, without brackets, what stands in braces (but a record's) and operators, each name by its last part.
DULL = set(pb.OPENS) | pb.CLOSES | {",", ";", "record"}


def operators_in(*texts):
    """The parts of an operator's name which some text writes in front: ∷ of ◌∷◌."""
    found = set()
    for text in texts:
        for word in re.findall(f"[^\\s{ALONE}]*◌[^\\s{ALONE}]*", text or ""):
            word = word.split(".")[-1]
            if word.startswith("◌") or word.endswith("◌"):
                found.update(p for p in word.split("◌") if p)
    return found


class Words:
    """A printed text as its words, each with the characters of the text that it stands at."""

    def __init__(self, text, operators):
        found, braces = [], []
        toks = pb.tokens(text)
        for n, t in enumerate(toks):
            if t.text == "{":
                braces.append(n > 0 and toks[n - 1].text == "record")
            elif t.text == "}":
                if braces:
                    braces.pop()
                else:
                    found = []  # (the text begins inside braces)
            elif all(braces) and t.text not in DULL:
                word = (
                    t.text
                    if t.text.startswith(".") or t.text.endswith(".")
                    else t.text.split(".")[-1]
                )
                if word not in operators and not (
                    word.startswith("◌") or word.endswith("◌")
                ):
                    found.append((word, t.start, t.end))
        self.all = found
        self.line = "\0" + "".join(w + "\0" for w, _, _ in self.all)
        self.at, place = [], 1
        for w, _, _ in self.all:
            self.at.append(place)
            place += len(w) + 1

    def places_of(self, other):
        """At which of these words the other's words stand, as one run."""
        if not other.all:
            return
        k = self.line.find(other.line)
        while k >= 0:
            yield bisect.bisect_left(self.at, k + 1)
            k = self.line.find(other.line, k + 1)


def pieces_as_words(text, operators):
    """(where it begins in the text, its words, whether the text ends with it) for each piece of a quoted text. What stands at a cut, up to the next
    space, may be what is left of a name: it is no word."""
    found = []
    for at, piece in pieces(text):
        last = at + len(piece) == len(text)
        if at > 0:
            spaces = len(piece) - len(piece.lstrip())
            skip = piece.find(" ", spaces) + 1 or len(piece)
            at, piece = at + skip, piece[skip:]
        if not last:
            # (the printer's own mark stands after a space, whatever it has cut)
            piece = piece.rstrip()
            piece = piece[: max(piece.rfind(" "), 0)]
        found.append((at, Words(piece, operators), last))
    return found


def shows(text, whole, span, operators, part=False):
    """Where in a quoted text the words of 'whole' (a Words) from span[0] up to span[1] end, if some piece of it stands in 'whole' over them; else None.
    'part': the text is a part of 'whole', may stand anywhere in it, and may end right before those words: of f (a ++ b) c against f a d the parts that
    differ are a ++ b and a, while word by word the second text first differs at d. Else it is 'whole' with something taken out: its first piece is held
    to the beginning and its last to the end, since of T ≡ T the head stands again after the ≡."""
    for at, piece, last in pieces_as_words(text, operators):
        for k in whole.places_of(piece):
            if not part and (
                (at == 0 and k > 0) or (last and k + len(piece.all) < len(whole.all))
            ):
                continue
            if k <= span[0] and span[1] <= k + len(piece.all):
                return at + piece.all[span[1] - 1 - k][2]
            if part and last and span[0] == k + len(piece.all):
                return at + piece.all[-1][2]
    return None


def parting_of_the_heads(one, other, operators):
    """The offset in each of two quoted sides where the first word that differs between their heads ends. None if a side has no head or the heads agree as
    far as both go. A head is the text before the first mark, less the chunk cut at the mark."""
    heads = [
        [p for at, p, _ in pieces_as_words(text, operators) if at == 0]
        for text in (one, other)
    ]
    if not all(h and h[0].all for h in heads):
        return None
    # (a lone quote is what a cut has left of a string: nothing from there on is compared)
    a, b = (list(itertools.takewhile(lambda w: w[0] != '"', h[0].all)) for h in heads)
    k = next((n for n in range(min(len(a), len(b))) if a[n][0] != b[n][0]), None)
    return None if k is None else (a[k][2], b[k][2])


def stands_in(text, whole, operators):
    """Whether each piece of a quoted text stands in 'whole' (a Words). A piece of fewer than three words says nothing."""
    return all(
        len(p.all) < 3 or next(whole.places_of(p), None) is not None
        for _, p, _ in pieces_as_words(text, operators)
    )


def difference(one, other):
    """Where two texts (each a Words) differ: for each, (the first word that differs, the word after it) and (the first word that differs, the word after
    the last that does). Where a text has nothing in the place of the other's words, the two words around the place stand for the first."""
    a, b = [w for w, _, _ in one.all], [w for w, _, _ in other.all]
    most = min(len(a), len(b))
    p = next((k for k in range(most) if a[k] != b[k]), most)
    s = next((k for k in range(most - p) if a[-1 - k] != b[-1 - k]), most - p)
    found = []
    for words in (a, b):
        if p < len(words) - s:
            found.append(((p, p + 1), (p, len(words) - s)))
        else:
            around = (max(p - 1, 0), min(p + 1, len(words)))
            found.append((around, around))
    return found


def reached(message, quotes, ends):
    """How far a reader reads to the later of two offsets, one in each of two quotes: in bytes of the message, and in characters of its line."""
    at = [q.start + e for q, e in zip(quotes, ends, strict=True)]
    return max(size(message[:k]) for k in at), max(
        k - message.rfind("\n", 0, k) - 1 for k in at
    )


def verdicts(message, sides, whole, whole_message=None):
    """For each place of the message that quotes both sides, whether it shows where the two differ (README.md, "The measure", says what it is held to).
    'whole': the two sides written out whole, as the report's data has them. 'whole_message': the message of a build that cuts nothing.
    'serves': it shows the first word that differs, on both sides; None: no truth fits it, and its heads tell nothing. 'all': all from that word to the last
    that differs. 'by_the_heads': no truth fits two quoted sides, and 'serves' is known by their heads alone ('all' is then None).
    'reach', in bytes of the message, and 'column', in characters of its line: where that first word ends, on the side where that is later.
    'in_the_sentences_print', of a part as printed: it stands over the first difference of the sides as the uncapped sentence prints them; None: no such part or sentence."""
    operators = operators_in(message, whole_message, *(whole or ()))
    elsewhere = {}
    for clause, shape, one, other in told_together(whole_message or ""):
        elsewhere.setdefault((clause, shape), (one.text, other.text))
    found = []
    for clause, shape, one, other in told_together(message, sides):
        cut = bool(MARK.search(one.text + other.text))
        part = shape == "pair"
        if clause in ("computed", "part by part"):
            held_to = [
                elsewhere.get((clause, shape)),
                None if cut else (one.text, other.text),
            ]
        elif part:
            # (a part of the sides as printed may be of either print)
            held_to = [whole, elsewhere.get(("sentence", "sides"))]
        elif not cut:
            # (a sentence that quotes both sides whole is its own truth, whatever print another build has of them)
            held_to = [(one.text, other.text)]
        else:
            held_to = [elsewhere.get(("sentence", "sides")), whole]
        serves, reach, all_of_it, column = None, None, None, None
        empty = not pieces(one.text) or not pieces(other.text)
        # whether a part as printed stands over the first difference of the sides as the SENTENCE prints them, which are what a reader sees
        seen = None
        if (
            part
            and clause == "as printed"
            and not empty
            and elsewhere.get(("sentence", "sides"))
        ):
            shown_sides = [Words(t, operators) for t in elsewhere["sentence", "sides"]]
            seen = shown_sides[0].line != shown_sides[1].line and None not in [
                shows(q.text, t, first, operators, True)
                for q, t, (first, _) in zip(
                    (one, other), shown_sides, difference(*shown_sides), strict=True
                )
            ]
        for texts in [] if empty else held_to:
            if not texts or serves:
                continue
            truth = [Words(t, operators) for t in texts]
            if not all(
                stands_in(q.text, t, operators)
                for q, t in zip((one, other), truth, strict=True)
            ):
                continue
            if truth[0].line == truth[1].line:
                serves = False
                continue
            places = difference(*truth)
            ends = [
                shows(q.text, t, first, operators, part)
                for q, t, (first, _) in zip((one, other), truth, places, strict=True)
            ]
            serves = None not in ends
            if serves:
                reach, column = reached(message, (one, other), ends)
                all_of_it = all(
                    shows(q.text, t, stretch, operators, part) is not None
                    for q, t, (_, stretch) in zip(
                        (one, other), truth, places, strict=True
                    )
                )
            elif not part:
                break  # (a side's pieces stand in this print: it is the one that the message quotes)
        by_the_heads = False
        if serves is None and not part:
            # No truth fits these sides. A head is the start of its whole side, so the first word at which two heads differ is the first difference.
            ends = parting_of_the_heads(one.text, other.text, operators)
            if ends:
                serves = by_the_heads = True
                reach, column = reached(message, (one, other), ends)
        found.append(
            {
                "clause": clause,
                "shape": shape,
                "cut": cut,
                "serves": False if empty else serves,
                "all": all_of_it,
                "reach": reach,
                "column": column,
                "empty": empty,
                "in_the_sentences_print": seen,
                "by_the_heads": by_the_heads,
                "bytes": [size(one.text), size(other.text)],
            }  # fmt: skip
        )
    return found


def alike(whole):
    operators = operators_in(*whole)
    return Words(whole[0], operators).line == Words(whole[1], operators).line


def classed(found, whole):
    """One word for a message, from its places' verdicts, and how many of its bytes a reader reads to the end of the first place that serves."""
    serving = [v for v in found if v["serves"]]
    reach = min((v["reach"] for v in serving), default=None)
    printed = [v for v in serving if v["clause"] not in ("computed", "part by part")]
    if any(v["shape"] == "pair" for v in printed):
        return "POINTED", reach
    if printed or any(v["shape"] == "sides" for v in serving):
        return "IN VIEW", reach
    if serving:
        return "COMPUTED PAIR", reach
    quoting = [v for v in found if not v["empty"]]
    if not quoting:
        return "NOTHING", None
    # (a sentence that quotes both sides whole, and does not serve, quotes two sides that have the same words, or one that has none)
    if (whole and alike(whole)) or any(
        (v["clause"], v["cut"], v["serves"]) == ("sentence", False, False)
        for v in quoting
    ):
        return "ALIKE", None
    return (
        "NOT KNOWN" if all(v["serves"] is None for v in quoting) else "CUT AWAY"
    ), None


def by_the_slips_words(message, pair):
    """Whether some pair that the message quotes holds the slip's own words: those of the one side in one half, those of the other in the other.
    None if the slip has no words of its own."""
    a, b = (set(p) for p in pair)
    if not a and not b:
        return None
    for _, shape, one, other in told_together(message):
        if shape == "pair":
            x, y = (
                {t.text for _, p in pieces(q.text) for t in pb.tokens(p)}
                for q in (one, other)
            )
            if (a <= x and b <= y) or (a <= y and b <= x):
                return True
    return False


TWO = r"two (?:types|sides|values|indices)"
SAID = {
    "the sentence: expected type … but this has type": "but this has type",
    "as printed: differ only where": f"as printed, the {TWO} differ only where",
    "as printed: first differ where": f"as printed, the {TWO} first differ where",
    "as printed: identical": f"as printed, the {TWO} are identical",
    "as printed: the first 4096 bytes identical": f"as printed, the first \\d+ bytes of the {TWO} are identical",
    "computed: differ only where": f"computed as far as they go, the {TWO} differ only where",
    "computed: first differ where": f"computed as far as they go, the {TWO} first differ where",
    "computed: the two are … and …": f"computed as far as they go, the {TWO} are \x60",
    "computed: identical, or its first 4096 bytes": f"computed as far as they go, the (?:first \\d+ bytes of the )?{TWO} are identical",
    "too long to quote": "is too long to quote",
    "could not be computed": r"compute to is not shown, because",
    "part by part: a pair": f"compared part by part, the {TWO} first differ where",
    "part by part: waits": f"compared part by part, the {TWO} first differ at a computation",
    "…[N bytes]…": r"…\[\d+ bytes\]…",
    "…[+N bytes]": r"…\[\+\d+ bytes\]",
    "[cut: …": r"…\[cut: ",
    "(not shown: … 65536 steps": "not shown: writing it out takes",
    "…[not reached]": r"…\[not reached\]",
    "‹private …›": "‹private ",
}


