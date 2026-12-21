#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Lists the recursions of a crate that neither check the stack budget nor are excused with a bound.

README.md says what it reads, what it prints and what it cannot see. Below, a function that checks the
stack budget "asks".

usage: recursion_audit.py [--allowed FILE] [--list-allowed-unused] [--list-excused] CRATE.ll ...
status: 0 nothing to report; 1 something; 2 it could not tell
"""

import os
import re
import subprocess
import sys
import traceback

DEFINE = re.compile(r'^define .*?@"?([A-Za-z0-9_.$]+)"?\(')
SYMBOL = re.compile(r'@"?([A-Za-z0-9_.$]+)"?')
CALL = re.compile(r'\b(?:call|invoke)\b[^@%\n]*?@"?([A-Za-z0-9_.$]+)"?\(')
LABEL = re.compile(r'^"?([A-Za-z0-9_.$-]+)"?:')
TARGET = re.compile(r'label %"?([A-Za-z0-9_.$-]+)"?')
ASKS = re.compile(r"::stack_address\b|::probe_stack\b")
HELPER = re.compile(r"::(probe|gives_out|descend)(::<.*>)?$|termmap::Steps>::step$")
CLOSURE = re.compile(r"^(.*)::\{closure#\d+\}$")
OURS = re.compile(
    r"^<?[&(\[]*(?:mut )?antt_| as antt_|^core::ptr::drop_in_place::<antt_"
)


def fail(why):
    """It could not tell: status 2, where 1 says that something is open."""
    print(why, file=sys.stderr)
    sys.exit(2)


def read(paths):
    """For every function and every constant that the files define: the symbols that it names

    Not only what a body calls: a function whose address is taken (a function pointer, a slot of a
    vtable, a table in a static, what 'write!' puts into its arguments) may be called by whoever is
    handed it. A constant is a node, so that a body that names a vtable reaches the vtable's slots.
    """
    graph = {}
    for i, path in enumerate(paths):
        # (a constant's name, '@vtable.3', is the file's own)
        with open(path, errors="replace") as f:
            constants = {m.group(1) for m in map(SYMBOL.match, f) if m}

        def named(text, i=i, constants=constants):
            return {
                f"{i}:{s}" if s in constants else s
                for s in SYMBOL.findall(text)
                if not s.startswith("llvm.")
            }

        here = None
        with open(path, errors="replace") as f:
            for line in f:
                if here is None:
                    if line.startswith("define "):
                        m = DEFINE.match(line)
                        if m:
                            here = graph.setdefault(m.group(1), set())
                    elif line.startswith("@"):
                        m = SYMBOL.match(line)
                        graph.setdefault(f"{i}:{m.group(1)}", set()).update(
                            named(line[m.end() :])
                        )
                elif line.startswith("}"):
                    here = None
                elif "@" in line:
                    here |= named(line)
    return graph


def plain(n):
    """A demangled name without its type arguments, and a closure's as the function's that it is written in."""

    def level(
        s,
    ):  # for each character, how many '<' are open before it ('->' closes none)
        depth, out = 0, []
        for i, c in enumerate(s):
            if c == ">" and s[i - 1] != "-":
                depth -= 1
            out.append(depth)
            if c == "<":
                depth += 1
        return out

    # '<F as Trait>::method': F stands for it if F is a closure
    if n.startswith("<"):
        at = level(n)
        i = next(
            (i for i in range(len(n)) if at[i] == 1 and n.startswith(" as ", i)), None
        )
        if i is not None and "::{closure#" in plain_args(n[1:i], level):
            n = re.sub(r"^&(mut )?", "", n[1:i])
    return re.sub(r"::\{closure#\d+\}.*$", "", plain_args(n, level))


def plain_args(n, level):
    """'n' without each '::<..>' or '<..>' that stands outside every other, but for one that it begins with."""
    at, out, i = level(n), [], 0
    while i < len(n):
        if i and at[i] == 0 and (n.startswith("::<", i) or n[i] == "<"):
            i = n.index("<", i) + 1
            while i < len(n) and at[i] > 0:
                i += 1
            i += 1
        else:
            out.append(n[i])
            i += 1
    return "".join(out)


def demangled(symbols):
    # ('-i': without it binutils prints each crate's disambiguator, as in 'antt_elab[846817f741e279d3]::')
    for tool in (["rustfilt"], ["llvm-cxxfilt"], ["c++filt", "-i"]):
        try:
            out = subprocess.run(
                tool,
                input="\n".join(symbols),
                capture_output=True,
                text=True,
                check=True,
            )
        except (FileNotFoundError, subprocess.CalledProcessError):
            continue
        # (Rust 1.99 names the compiler's drop code 'drop_glue'; the list goes by the older name)
        names = out.stdout.replace(
            "core::ptr::drop_glue::", "core::ptr::drop_in_place::"
        ).split("\n")
        # (an older c++filt leaves many v0 symbols as they are)
        if sum(n.startswith("_R") for n in names) * 100 < len(symbols):
            return dict(zip(symbols, names, strict=False))
    fail(
        "recursion-audit: needs a rustfilt, llvm-cxxfilt or c++filt that reads Rust's v0 symbols"
    )


def cycles(nodes, out):
    """the strongly connected components that hold a cycle (Tarjan's, by a loop)"""
    index, low, on, stack, found = {}, {}, set(), [], []
    for root in nodes:
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        work = [(root, iter(out(root)))]
        while work:
            v, rest = work[-1]
            for w in rest:
                if w not in index:
                    index[w] = low[w] = len(index)
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(out(w))))
                    break
                if w in on:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    part = []
                    while True:
                        w = stack.pop()
                        on.discard(w)
                        part.append(w)
                        if w == v:
                            break
                    if len(part) > 1 or v in out(v):
                        found.append(part)
    return found


def asks_late(paths, wanted, is_ask, same_cycle):
    """For each function of 'wanted': what it may call of its own cycle before it has asked, if anything

    Over the function's basic blocks: "has asked on every path to here", by the usual forward fixpoint.
    A call asks; whatever the body NAMES before that, called or handed on, counts as called.
    """
    bodies, file_of = {}, {}
    for path in paths:
        here = None
        with open(path, errors="replace") as f:
            for line in f:
                if here is None:
                    m = DEFINE.match(line) if line.startswith("define ") else None
                    if m and m.group(1) in wanted and m.group(1) not in bodies:
                        here = bodies.setdefault(m.group(1), [])
                        file_of[m.group(1)] = paths.index(path)
                elif line.startswith("}"):
                    here = None
                else:
                    here.append(line)
    late = {}
    for f, lines in bodies.items():
        blocks, order = {}, []
        for line in lines:
            m = LABEL.match(line)
            if m or not order:
                order.append(m.group(1) if m else "")
                blocks[order[-1]] = []
            if not m:
                blocks[order[-1]].append(line)
        calls = {
            b: [m.group(1) for m in map(CALL.search, ls) if m]
            for b, ls in blocks.items()
        }
        names = {
            b: [(CALL.search(l), SYMBOL.findall(l)) for l in ls if "@" in l]
            for b, ls in blocks.items()
        }
        before = {b: set() for b in blocks}
        for b, ls in blocks.items():
            for t in TARGET.findall("".join(ls)):
                if t in before:
                    before[t].add(b)
        asked_in = {b: any(map(is_ask, cs)) for b, cs in calls.items()}
        # (a block that nothing reaches counts as asked)
        asked_at = {b: b != order[0] for b in blocks}
        moved = True
        while moved:
            moved = False
            for b in order[1:]:
                v = all(asked_at[p] or asked_in[p] for p in before[b])
                moved, asked_at[b] = moved or v != asked_at[b], v
