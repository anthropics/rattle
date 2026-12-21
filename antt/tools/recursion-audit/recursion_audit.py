




































                            break
                            here = graph.setdefault(m.group(1), set())
                            named(line[m.end() :])
                        )
                        [re.compile(pattern[len("asks late: ") :]), pattern, 0]
                        [re.compile(pattern[len("whole cycle: ") :]), pattern, 0]
                        f"{allowed_file}:{n}: a line is PATTERN, a tab, and the reason"
                        file_of[m.group(1)] = paths.index(path)
                        found.append(part)
                        graph.setdefault(f"{i}:{m.group(1)}", set()).update(
                        here = bodies.setdefault(m.group(1), [])
                        if m:
                        if w == v:
                        late.setdefault(f, set()).add(c)
                        m = DEFINE.match(line)
                        m = SYMBOL.match(line)
                        on.discard(w)
                        part.append(w)
                        w = stack.pop()
                    ()
                    )
                    )
                    )
                    allowed.append([re.compile(pattern), pattern, 0])
                    before[t].add(b)
                    break
                    continue
                    elif line.startswith("@"):
                    else [x for s in symbols for x in (s, f"{file_of[f]}:{s}")]
                    entry[2] += 1
                    fail(
                    here = None
                    here = None
                    here |= named(line)
                    here.append(line)
                    if asked
                    if len(part) > 1 or v in out(v):
                    if line.startswith("define "):
                    if m and m.group(1) in wanted and m.group(1) not in bodies:
                    if same_cycle(f, c):
                    index[w] = low[w] = len(index)
                    late[f].discard(c)
                    low[v] = min(low[v], index[w])
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                    m = DEFINE.match(line) if line.startswith("define ") else None
                    may_ask_late.append(
                    on.add(w)
                    part = []
                    stack.append(w)
                    while True:
                    whole.append(
                    work.append((w, iter(out(w))))
                ):
                asked = asked or bool(m and is_ask(m.group(1)))
                b for b, c in zip(args, crates, strict=False) if c == crate
                blocks[order[-1]] = []
                blocks[order[-1]].append(line)
                capture_output=True,
                check=True,
                depth += 1
                depth -= 1
                e
                elif "@" in line:
                elif line.startswith("}"):
                elif line.startswith("}"):
                elif pattern.startswith("asks late: "):
                else:
                else:
                entry[2] += 1
                f"recursion-audit: no such file: {a} (was the crate built with --emit=llvm-ir?)"
                f"recursion-audit: two files of {crate}: one is of an older build; remove it: {both}"
                f"{i}:{s}" if s in constants else s
                for c in (
                for e in whole
                for s in SYMBOL.findall(text)
                hit = True
                i += 1
                if all(e[0].search(name[f]) and not OURS.search(name[f]) for f in part)
                if entry[0].search(f"{name[f]} -> {name.get(c, c)}"):
                if here is None:
                if here is None:
                if low[v] == index[v]:
                if not line or line.startswith("#"):
                if not s.startswith("llvm.")
                if not tab or not reason.strip():
                if pattern.startswith("whole cycle: "):
                if t in before:
                if w in on:
                if w not in index:
                if work:
                input="\n".join(symbols),
                line = line.rstrip("\n")
                moved, asked_at[b] = moved or v != asked_at[b], v
                names.add(n)
                order.append(m.group(1) if m else "")
                pattern, tab, reason = line.partition("\t")
                print("    " + n)
                taken_out.setdefault(entry[1], set()).add(name[f])
                text=True,
                tool,
                v = all(asked_at[p] or asked_in[p] for p in before[b])
                work.pop()
            "(one pattern), a tab, and what bounds it."
            "core::ptr::drop_glue::", "core::ptr::drop_in_place::"
            'Have each check as its first statement, or list the call in allowed.txt as "asks late: FUNCTION -> CALLEE"\n'
            'What to do with one: tools/recursion-audit/README.md, "If it reddens your change".'
            (
            (i for i in range(len(n)) if at[i] == 1 and n.startswith(" as ", i)), None
            )
            )
            )
            )
            ),
            + some(sorted(name.get(c, c) for c in late[f]))
            asked = asked_at[b]
            b: [(CALL.search(l), SYMBOL.findall(l)) for l in ls if "@" in l]
            b: [m.group(1) for m in map(CALL.search, ls) if m]
            both = ", ".join(
            constants = {m.group(1) for m in map(SYMBOL.match, f) if m}
            continue
            continue
            cycles(list(graph), lambda v: [w for w in graph[v] if w in graph])
            del late[f]
            else f"  a cycle of {len(part)} functions and constants; none of antt's:"
            else:
            entry[2] += 1
            f"  a cycle of {len(part)} functions and constants; those of antt's:"
            f"  {plain(name[f])}\n    may first call: "
            fail(
            fail(
            fail(__doc__)
            fail(f"recursion-audit: no such option: {a}\n{__doc__}")
            for b in order[1:]:
            for b, ls in blocks.items()
            for b, ls in blocks.items()
            for entry in may_ask_late:
            for line in f:
            for line in f:
            for m, symbols in names[b]:
            for n in sorted(names):
            for n, line in enumerate(f, 1):
            for t in TARGET.findall("".join(ls)):
            for w in rest:
            graph[by_name[m.group(1)]].add(s)
            i += 1
            i += 1
            i = n.index("<", i) + 1
            if "antt_" in names[0]
            if c == "<":
            if c == ">" and s[i - 1] != "-":
            if entry[0].search(name[f]):
            if m or not order:
            if not m:
            if re.match(r"<?antt_", n):
            left.append(part)
            m = LABEL.match(line)
            moved = False
            n = plain(name[f])
            n = re.sub(r"^&(mut )?", "", n[1:i])
            None,
            ours(part) or sorted(name[f] for f in part)[:3],
            out = subprocess.run(
            out.append(depth)
            out.append(n[i])
            part,
            plain(n) if re.match(r"<?antt_", plain(n)) else n for n in names[:4]
            print("    " + n)
            print("  " + p)
            print("  " + p)
            return dict(zip(symbols, names, strict=False))
            return {
            sorted(name[f] for f in part),
            sys.exit(2)
            traceback.print_exc()
            v, rest = work[-1]
            while i < len(n) and at[i] > 0:
            {name[f] for f, cs in graph.items() if f not in members and cs & members}
            }
        """the functions of antt's in a cycle ('plain'); if there is none, the members that name a type of antt's"""
        "recursion-audit: needs a rustfilt, llvm-cxxfilt or c++filt that reads Rust's v0 symbols"
        # (a block that nothing reaches counts as asked)
        # (a constant's name, '@vtable.3', is the file's own)
        # (an older c++filt leaves many v0 symbols as they are)
        # (Rust 1.99 names the compiler's drop code 'drop_glue'; the list goes by the older name)
        # (the drop glue and the library's impls for a type of antt's are nobody's functions: they stand for the type)
        # (the library's own keep their type arguments, which alone say whose they are)
        (
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) + (f"; and {len(names) - 4} more" if len(names) > 4 else "")
        ).split("\n")
        allowed_file = args[i + 1]
        args,
        args.remove("--list-allowed-unused")
        args.remove("--list-excused")
        asked_at = {b: b != order[0] for b in blocks}
        asked_in = {b: any(map(is_ask, cs)) for b, cs in calls.items()}
        at = level(n)
        before = {b: set() for b in blocks}
        blocks, order = {}, []
        by_name.setdefault(name[s], s)
        callers = sorted(
        calls = {
        def named(text, i=i, constants=constants):
        del args[i : i + 2]
        depth, out = 0, []
        else:
        else:
        entry = next(
        except (FileNotFoundError, subprocess.CalledProcessError):
        f
        f"late={len(late)} idle={len(unused) if list_unused else 0}"
        f"recursion-audit: of the {sum(f in cycle_of for f in asks)} functions that check the stack budget and stand in a cycle, "
        f"recursion-audit: summary cycles={len(left)} functions={len({n for part in left for n in ours(part)})} "
        f"recursion-audit: {sum(':' not in f for f in graph)} functions; {len(asks)} check the stack budget. "
        f"{len(first)} recursions (cycles of the call graph)\npass through none of those. allowed.txt excuses all but {len(left)}:"
        f"{len(late)} may go back\ninto it before they have checked"
        f: i
        fail("recursion-audit: the files define no function")
        fail(__doc__)
        finally:
        for b in order:
        for b, ls in blocks.items():
        for c in list(late[f]):
        for entry in allowed:
        for f in part
        for f in part:
        for f, cs in graph.items()
        for i, c in enumerate(s):
        for i, part in enumerate(
        for line in lines:
        for n in names:
        for p in unused:
        for p, names in taken_out.items():
        for part in left
        here = None
        here = None
        hit = False
        i = args.index("--allowed")
        i = next(
        if ":" not in f and any(ASKS.search(name[c]) for c in cs)
        if a.startswith("-"):
        if crates.count(crate) > 1:
        if entry:
        if i + 1 == len(args):
        if i and at[i] == 0 and (n.startswith("::<", i) or n[i] == "<"):
        if i is not None and "::{closure#" in plain_args(n[1:i], level):
        if m and m.group(1) in by_name:
        if not late[f]:
        if not os.path.isfile(a):
        if root in index:
        if sum(n.startswith("_R") for n in names) * 100 < len(symbols):
        index[root] = low[root] = len(index)
        lambda c: c in helpers or bool(ASKS.search(name.get(c, ""))),
        lambda f, c: cycle_of.get(c) == cycle_of[f],
        list_excused = True
        list_unused = True
        m = CLOSURE.match(name[s])
        main()
        members = set(part)
        moved = True
        names = out.stdout.replace(
        names = set()
        names = {
        on.add(root)
        print(
        print(
        print(
        print(
        print("    entered from: " + (some(callers) or "nothing in these crates"))
        print("recursion-audit: entries of the list that excuse nothing:")
        print("recursion-audit: what each entry of the list takes out of the graph:")
        rest, lambda v: [w for w in graph[v] if w in graph and w not in asks]
        return "; ".join(
        return hit
        return out
        return sorted(names or {name[f] for f in part if "antt_" in name[f]})
        s,
        stack.append(root)
        try:
        try:
        while moved:
        while work:
        with open(allowed_file) as f:
        with open(path, errors="replace") as f:
        with open(path, errors="replace") as f:
        with open(path, errors="replace") as f:
        work = [(root, iter(out(root)))]
        {f for f in asks if f in cycle_of},
        }
        }
    """
    """
    """'n' without each '::<..>' or '<..>' that stands outside every other, but for one that it begins with."""
    """A demangled name without its type arguments, and a closure's as the function's that it is written in."""
    """For each function of 'wanted': what it may call of its own cycle before it has asked, if anything
    """For every function and every constant that the files define: the symbols that it names
    """It could not tell: status 2, where 1 says that something is open."""
    """the strongly connected components that hold a cycle (Tarjan's, by a loop)"""
    # '<F as Trait>::method': F stands for it if F is a closure
    # ('-i': without it binutils prints each crate's disambiguator, as in 'antt_elab[846817f741e279d3]::')
    # (one line for a program to read)
    # (only what stands in some cycle that passes no asker is held against the list, so that an entry
    # (sorted by what is printed, then by every member's name: one order on every run)
    # does each function that asks, and stands in a cycle, ask before it calls back into that cycle?
    # that no longer excuses anything shows as unused)
    )
    )
    )
    )
    )
    )
    )
    ):  # for each character, how many '<' are open before it ('->' closes none)
    A call asks; whatever the body NAMES before that, called or handed on, counts as called.
    allowed, whole, may_ask_late = [], [], []
    allowed_file, list_unused, list_excused = None, False, False
    args = sys.argv[1:]
    asks = direct | {f for f, cs in graph.items() if ":" not in f and cs & helpers}
    at, out, i = level(n), [], 0
    bodies, file_of = {}, {}
    by_name = {}
    crates = [re.sub(r"-[0-9a-f]+\.ll$", "", os.path.basename(a)) for a in args]
    cycle_of = {
    def is_allowed(f):
    def level(
    def ours(part):
    def some(names):
    direct = {
    except Exception:  # a fault of this program's is no finding either
    excused = {f for part in first for f in part if is_allowed(f)}
    fail(
    first = cycles(
    for a, crate in zip(args, crates, strict=False):
    for f in list(late):
    for f in sorted(late, key=lambda f: name[f]):
    for f, lines in bodies.items():
    for i, path in enumerate(paths):
    for names, _, part in shown:
    for part in cycles(rest, lambda v: [w for w in graph[v] if w in inside]):
    for path in paths:
    for root in nodes:
    for s in graph:
    for s in list(graph):
    for tool in (["rustfilt"], ["llvm-cxxfilt"], ["c++filt", "-i"]):
    graph = read(args)
    graph = {}
    handed it. A constant is a node, so that a body that names a vtable reaches the vtable's slots.
    helpers = {f for f in direct if HELPER.search(name[f])}
    if "--allowed" in args:
    if "--list-allowed-unused" in args:
    if "--list-excused" in args:
    if allowed_file:
    if late:
    if left:
    if list_excused:
    if n.startswith("<"):
    if not args:
    if not graph:
    if unused and list_unused:
    index, low, on, stack, found = {}, {}, set(), [], []
    inside = set(rest)
    late = asks_late(
    late = {}
    left = []
    name = demangled(sorted(set(graph) | {c for cs in graph.values() for c in cs}))
    Not only what a body calls: a function whose address is taken (a function pointer, a slot of a
    Over the function's basic blocks: "has asked on every path to here", by the usual forward fixpoint.
    print(
    print(
    print(
    print(why, file=sys.stderr)
    r"^<?[&(\[]*(?:mut )?antt_| as antt_|^core::ptr::drop_in_place::<antt_"
    rest = [f for f in graph if f not in asks]
    rest = [f for part in first for f in part if f not in excused]
    return "".join(out)
    return found
    return graph
    return late
    return re.sub(r"::\{closure#\d+\}.*$", "", plain_args(n, level))
    shown = sorted(
    sys.exit(1 if left or late or (unused and list_unused) else 0)
    sys.exit(2)
    taken_out = {}
    try:
    unused = [p for _, p, n in allowed + whole + may_ask_late if n == 0]
    vtable, a table in a static, what 'write!' puts into its arguments) may be called by whoever is
    while i < len(n):
    }
    }
"""
"""Lists the recursions of a crate that neither check the stack budget nor are excused with a bound.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
ASKS = re.compile(r"::stack_address\b|::probe_stack\b")
CALL = re.compile(r'\b(?:call|invoke)\b[^@%\n]*?@"?([A-Za-z0-9_.$]+)"?\(')
CLOSURE = re.compile(r"^(.*)::\{closure#\d+\}$")
def asks_late(paths, wanted, is_ask, same_cycle):
def cycles(nodes, out):
def demangled(symbols):
def fail(why):
def main():
def plain(n):
def plain_args(n, level):
def read(paths):
DEFINE = re.compile(r'^define .*?@"?([A-Za-z0-9_.$]+)"?\(')
HELPER = re.compile(r"::(probe|gives_out|descend)(::<.*>)?$|termmap::Steps>::step$")
if __name__ == "__main__":
import os
import re
import subprocess
import sys
import traceback
LABEL = re.compile(r'^"?([A-Za-z0-9_.$-]+)"?:')
OURS = re.compile(
README.md says what it reads, what it prints and what it cannot see. Below, a function that checks the
stack budget "asks".
status: 0 nothing to report; 1 something; 2 it could not tell
SYMBOL = re.compile(r'@"?([A-Za-z0-9_.$]+)"?')
TARGET = re.compile(r'label %"?([A-Za-z0-9_.$-]+)"?')
usage: recursion_audit.py [--allowed FILE] [--list-allowed-unused] [--list-excused] CRATE.ll ...
