


























                        for s in reversed(stack[: fns[-1]])
                        if s[0] in ("impl", "trait")
                        s[1]
                    (
                    ),
                    depth, j = depth + 1, j + 2
                    depth, j = depth - 1, j + 2
                    j += 1
                    None,
                "its brackets do not pair up. If the file compiles, the tool is wrong: fix blanked() in "
                "tools/debug-only-places/places.py and add this shape to CASES"
                )
                elif src[j : j + 2] == "*/":
                else:
                f"{' '.join(LETTERS)} under 'letter', and a reason"
                f"{at}: this row needs a number above 0 under 'places', one or more of the letters "
                f"{key[0]}: {key[1]} has {have} line(s) that mention debug_assert or debug_assertions, and no row"
                f"{key[0]}: {key[1]} has {have} line(s) that mention debug_assert or debug_assertions; its row says {want}"
                f"{p.relative_to(ROOT)}: places.py cannot read this file: once comments and strings are taken out, "
                if src[j : j + 2] == "/*":
                item = (owner + "::" if owner else "") + stack[fns[-1]][1]
                item = named[-1][1] if named else "(file)"
                j += 2 if src[j] == "\\" else 1
                out[k] = " "
                owner = next(
                raise Unreadable
            "count or item (delete the row if none are left).\n"
            "For a new debug_assert!: if a false condition could let a release build give a silent wrong answer, "
            "For each line above: if you removed or moved a check, or renamed the function it is in, fix that row's "
            "make it assert!.\n"
            "Run again: python3 tools/debug-only-places/places.py --check   (--list prints every item and count found)"
            'Otherwise give its item a row with a letter and a reason ("How to read a row" in that file).\n'
            )
            )
            )
            )
            bad.append(
            bad.append(
            bad.append(
            bad.append(
            bad.append((src, want, got))
            bad.append((src, want, got))
            bad.append((text, (rows, faults), got))
            bad.append(f"{at}: a second row for {cells[1]} in {cells[0]}: keep one")
            codes[p] = blanked(p.read_text())
            continue
            continue
            continue
            depth, j = 1, i + 2
            else:
            f"expected {want}. Fix tools/debug-only-places/places.py."
            f"places.py's own case fails, so the tool is wrong, not the crates: on {src!r} it found {got}, "
            fns = [k for k, (kind, _) in enumerate(stack) if kind == "fn"]
            for p in test_modules(pathlib.PurePosixPath(path), blanked(src))
            found[item] = found.get(item, 0) + 1
            got = "unreadable"
            got = groups_in(blanked(src))
            i += 1
            if fns:
            if not open_ or open_.pop() + c not in ("()", "[]", "{}"):
            if out[k] != "\n":
            j += 1
            j = i + 1
            j = m.end()
            j = n if j < 0 else j
            j = n if j < 0 else j + 1 + len(m.group(1))
            j = src.find("\n", i)
            j = src.find('"' + m.group(1), m.end())
            line += 1
            m = headers[i]
            named = [s for s in stack if s[1]]
            not cells[2].isdigit()
            open_.append(c)
            or cells[2] == "0"
            or not cells[3]
            or not cells[4]
            or set(cells[3]) - set(LETTERS + " ")
            out[(cells[0], cells[1])] = int(cells[2])
            out[(p.relative_to(ROOT).as_posix(), item)] = n
            p.as_posix()
            pending = (m.group(1), name_of(m.group(1), m.group(2)))
            pending = None
            pending = None
            pending = None
            print(f"{f}\t{item}\t{n}")
            round_ += 1
            round_ -= 1
            seen.add(line)
            stack.append(pending or ("", ""))
            stack.pop()
            while j < n and depth:
            while j < n and src[j] != '"':
        "#[cfg(not(debug_assertions))]\nconst A: u8 = 1 << 4;\nfn f() {\n debug_assert!(a < b);\n}",
        "#[cfg(test)]\n#[allow(\n clippy::x,\n)]\nmod tests;\nmod real;",
        "#[cfg(test)]\nmod tests {\n fn t() {\n debug_assert!(a);\n }\n}\nfn f() {\n debug_assert!(b);\n}",
        "fn f() { debug_assert!(a); debug_assert_eq!(b, c);\n debug_assert_ne!(d, e); }",
        "fn f(h: impl FnMut(u8)) {\n fn inner() {\n debug_assert!(x);\n }\n}",
        "impl<A, B> Ty<A, B>\nwhere\n A: Copy,\n B: Copy,\n{\n fn g() {\n debug_assert!(a);\n }\n}",
        "impl<T: Copy> Tr<T> for Ty<T> {\n fn g(&self) {\n if cfg!(debug_assertions) {}\n }\n}",
        "src/interval.rs",
        "src/lib.rs",
        "struct T(#[cfg(test)] Option<u8>);\nimpl S {\n fn real() {\n debug_assert!(a);\n }\n}",
        "| `crates/a/src/x.rs` | `T::f` | 2 | R P | why \\| so |",
        "| crates/a/src/x.rs | f | 1 | R | why |\n| crates/a/src/x.rs | f | 2 | N | why |",
        '#[cfg(all(debug_assertions, feature = "x"))]\nconst A: bool = true;',
        '#[cfg(test)] mod dense;\n#[cfg(feature = "x")]\nmod other;',
        'fn f() {\n // debug_assert!(a)\n /* x /* y */ debug_assert!(b) */\n let s = "debug_assert!(d)";\n}',
        'fn f() {\n let s = cr"C:\\";\n let t = br##"x"# "##;\n}\nfn g() {\n debug_assert!(e);\n}',
        'fn f() {\n let s = r#"a " debug_assert!(d)"#;\n let c = \'"\';\n let l: &\'static str = s;\n debug_assert!(e);\n}',
        )
        )
        ):
        0,
        1,
        ["src/interval/dense.rs", "src/interval/dense"],
        ["src/tests.rs", "src/tests"],
        ]
        at = f"docs/{TABLE.name} line {k}"
        c, two = src[i], src[i : i + 2]
        cells = [c.strip().strip("`") for c in row.strip().strip("|").split("|")]
        elif (cells[0], cells[1]) in out:
        elif c == "'" and (m := CHAR.match(src, i)):
        elif c == ";" and round_ == 0:
        elif c == "\n":
        elif c == "}":
        elif c == '"':
        elif c in "([":
        elif c in ")]":
        elif c in ")]}":
        elif have != want:
        elif m := RAW_STRING.match(src, i):
        elif two == "/*":
        else:
        else:
        except Unreadable:
        except Unreadable:
        f"   ok: all {sum(here.values())} lines that mention debug_assert or debug_assertions, in {len(here)} items, have their rows"
        for (f, item), n in sorted(here.items()):
        for at in ("crates/*", "kernels/*", "kernels/*/*")
        for item, n in groups_in(code).items():
        for k in range(i, min(j, n)):
        for p in sorted(ROOT.glob(f"{at}/{part}"))
        for part in ("src/**/*.rs", "build.rs")
        got = [
        got = listed(text)
        have, want = here.get(key, 0), table.get(key, 0)
        i = j
        if (
        if (got[0], len(got[1])) != (rows, faults):
        if c == "{":
        if c in "([{":
        if got != want:
        if got != want:
        if i in headers:
        if i in places and line not in seen:
        if len(cells) < 5 or not cells[0].startswith(("crates/", "kernels/")):
        if not any((it / "NOT-LISTED").exists() for it in p.parents)
        if p in tests or tests & set(p.parents):
        if two == "//":
        if want == 0:
        p
        path.parent if path.stem in ("lib", "main", "mod") else path.parent / path.stem
        print(
        print(
        print("\n".join("  " + b for b in bad))
        print("\n".join(bad), file=sys.stderr)
        print("docs/debug-only-checks.md does not match the code:")
        raise Unreadable
        rest = re.sub(r"<[^<>]*>", "", rest)
        return 1
        return 1 if bad else 0
        return cases()
        return rest.split(" for ")[-1].split("::")[-1].strip()
        try:
        try:
        yield home / (m.group(1) + ".rs")
        yield home / m.group(1)
        {"(file)": 1, "f": 1},
        {"(file)": 1},
        {"f": 1},
        {"f": 2},
        {"g": 1},
        {"inner": 1},
        {"S::real": 1},
        {"t": 1, "f": 1},
        {"Ty::g": 1},
        {"Ty::g": 1},
        {("crates/a/src/x.rs", "f"): 1},
        {("crates/a/src/x.rs", "T::f"): 2},
        {},
    """({(file, item): places}, [what is wrong]) for the table's text."""
    """({(file, item): places}, [what is wrong]) for the tree, but for folders that hold a file NOT-LISTED."""
    """src with comments, strings and char literals, delimiters included, turned to spaces (newlines
    """The files and folders of the modules that the file at path declares under #[cfg(test)]."""
    """{item: number of places} for one file's blanked code. The item is the innermost fn around the
    # (test code inside a file is read like the rest)
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("fn f() {\n debug_assert!(a);\n", "unreadable"),
    ("fn f() {\n let a = '{';\n let b = '\\'';\n debug_assert!(e);\n}", {"f": 1}),
    ("fn f() {\n my_debug_assert!(a);\n let debug_assertions_on = 1;\n}", {}),
    ("fn f(x: [u8; 4]) -> [u8; 4] {\n debug_assert!(x);\n x\n}", {"f": 1}),
    ("impl Ty {\n #[cfg(debug_assertions)]\n fn only(&self) {}\n}", {"Ty": 1}),
    ("macro_rules! m {\n () => {\n debug_assert!(x)\n };\n}", {"m": 1}),
    ("src/a/mod.rs", "#[cfg(test)]\npub(crate) mod t;", ["src/a/t.rs", "src/a/t"]),
    ("| crates/a/src/x.rs | f | 0 | R | why |", {}, 1),
    ("| crates/a/src/x.rs | f | 1 | R | |", {}, 1),
    ("| crates/a/src/x.rs | f | 1 | Z | why |", {}, 1),
    ("| file | item | places | letter | why |\n|---|---|---|---|---|", {}, 0),
    ('fn f() {\n let s = "a \\" debug_assert!(b)";\n debug_assert!(c);\n}', {"f": 1}),
    ('fn f() {\n let s = "never closed;\n}', "unreadable"),
    ('pub unsafe extern "C" fn f() {\n debug_assert!(x);\n}', {"f": 1}),
    )
    )
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ]
    bad += more
    bad = []
    been taken for a string or a comment, and a place in it would be missed."""
    code, open_ = "".join(out), []
    codes, bad = {}, []
    files = [
    for _ in range(4):
    for c in code:
    for i, c in enumerate(code):
    for k, row in enumerate(text.splitlines(), 1):
    for key in sorted(set(here) | set(table)):
    for m in TEST_MODULE.finditer(code):
    for p in files:
    for p, code in codes.items():
    for path, src, want in MODULE_CASES:
    for src, want in CASES:
    for src, want, got in bad:
    for text, rows, faults in TABLE_CASES:
    found, stack, pending, round_, line, seen = {}, [], None, 0, 1, set()
    headers = {m.start(1): m for m in HEADER.finditer(code)}
    here, bad = found()
    home = (
    if bad:
    if kind == "impl":
    if open_:
    if sys.argv[1:] == ["--cases"]:
    if sys.argv[1:] == ["--list"]:
    kept). Raises Unreadable if the brackets of what is left do not pair up: then some code may have
    out = {}
    out, bad = {}, []
    out, i, n = list(src), 0, len(src)
    pass
    place, with the type or trait whose block it stands in; outside any fn, the innermost named item."""
    places = {m.start() for m in PLACE.finditer(code)}
    print(
    r"#\[cfg\(test\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*;"
    r"(fn\b|mod\b|struct\b|enum\b|union\b|trait\b|impl\b|macro_rules!)\s*((?:<[^{;]*?>\s*)?[^{;(]*)",
    r"^[ \t]*(?:pub(?:\([^)]*\))?[ \t]+)?(?:(?:unsafe|const|async|default|extern)[ \t]+)*"
    re.M,
    rest = " ".join(rest.split())
    rest = rest.split(" where ")[0].strip()
    return 0
    return 1 if bad else 0
    return code
    return found
    return out, bad
    return out, bad
    return re.match(r"\w*", rest).group(0)
    sys.dont_write_bytecode = True
    sys.exit(main())
    table, more = listed(TABLE.read_text())
    tests = {t for p, code in codes.items() for t in test_modules(p, code)}
    while i < n:
  places.py --cases   run the program's own cases (below); exit 1 if one fails
  places.py --check   compare with the table; exit 1 and say what to do if they differ
  places.py --list    print what is found: file, item, number of places (tab-separated)
"""
"""Compares the debug-only checks in antt's crates with docs/debug-only-checks.md.
# A file's path and text, and the module files that test_modules leaves out.
# A table's text, the rows that listed reads, and how many faults it finds.
# Copyright 2026 Anthropic PBC
# Made-up Rust, and what groups_in finds in it ("unreadable": blanked refuses it).
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
]
]
]
A debug-only place is a line of code that mentions debug_assert!, debug_assert_eq!, debug_assert_ne!
CASES = [
CHAR = re.compile(r"'(?:\\.[^']*|[^\\'])'")
class Unreadable(Exception):
def blanked(src):
def cases():
def found():
def groups_in(code):
def listed(text):
def main():
def name_of(kind, rest):
def test_modules(path, code):
elsewhere in the file changes nothing. It reads src and build.rs of each crate under crates/ and kernels/, but
for folders that hold a file NOT-LISTED, and except the files of a module declared under #[cfg(test)]. A test inside another file is read like any other code:
HEADER = re.compile(
if __name__ == "__main__":
import pathlib
import re
import sys
LETTERS = "KPRNSDOLT"
MODULE_CASES = [
or debug_assertions. Places are counted by file and enclosing item, not by line, so that an edit
PLACE = re.compile(r"\bdebug_assert(?:_eq|_ne)?\s*!|\bdebug_assertions\b")
RAW_STRING = re.compile(r'[bc]?r(#*)"')
ROOT = pathlib.Path(__file__).resolve().parents[2]
TABLE = ROOT / "docs" / "debug-only-checks.md"
TABLE_CASES = [
TEST_MODULE = re.compile(
to skip it the program would have to find where it ends, and a slip there would hide real code.
