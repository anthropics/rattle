

































                    h.write(new)
                    raise ValueError("a /* */ comment is not closed")
                continue
                depth += 1 if mark.group() == "/*" else -1
                f"no-default-stack: its own case fails, so the tool is wrong, not your files: {src!r} became {got!r}, and that {again!r}; expected {want!r}."
                f"{f}:{line}: this CheckOptions is left alone, for the // in the value of its limits: move that value into ..CheckOptions::under(…) by hand"
                for f in fs
                for r, ds, fs in os.walk(p)
                i = mark.end()
                if f.endswith(".rs") and "/target/" not in r + "/"
                if not mark:
                left.append(text.count("\n", 0, m.start()) + 1)
                mark = BLOCK.search(text, i)
                os.path.join(r, f)
                print(f)
                raise ValueError("a raw string is not closed")
                raise ValueError("a string is not closed")
                with open(f, "w", encoding="utf-8") as h:
                yield from ((j, text[j]) for j in range(i, end))
            "crate" if in_kernel and not doc else "antt_terms"
            # (a comment before the field goes with its value)
            # (nothing is left but the rest: it is the value)
            )
            )
            ]
            again = rewrite(path, got, [])
            at = i
            at = i + 1
            bad += 1
            changed += 1
            comment = f.group(1) if f.group(1).strip() else ""
            continue
            continue
            continue
            continue
            continue
            del parts[k]
            depth, i = 1, i + 2
            else None
            else:
            end = text.find("\n", i) if "\n" in text[i:] else len(text)
            end = text.find('"' + raw.group(1), raw.end())
            files += [
            files.append(p)
            got = again = "unreadable"
            got = rewrite(path, src, [])
            i += 1
            i = CHAR.match(text, i).end()
            i = end
            i = end + 1 + len(raw.group(1))
            i = string.end()
            if "//" in (f.group(2) or ""):
            if c in "bcr" and not (i and (text[i - 1].isalnum() or text[i - 1] == "_"))
            if check:
            if comments:
            if end < 0:
            if not string:
            k, f = given[0]
            lambda m, none=none: f"|| {m.group(1)}Globals::on({none})", before
            new = rewrite(f, old, left)
            old = h.read()
            out += [change(text[start:to]), text[to:i]]
            out.append(body[start:i])
            out.append(text[at : m.end()] + args[0].rstrip() + ", " + none)
            out.append(text[at : m.start()] + rest)
            print(
            print(
            print(f"{f}: not rewritten: it does not read as Rust ({e})")
            RAW.match(text, i)
            rest = f"{m.group(1)}CheckOptions::under({comment}{(f.group(2) or 'limits').strip()})"
            return j
            start = i
            start = i + 1
            string = STRING.match(text, i)
            unread += 1
            while depth:
            yield i, c
        "/* don't say \"hi /* Globals::new() */ */ Globals::new()",
        "// CheckOptions { limits, ..Default::default() } is no code\n/// CheckOptions {\n///     x,\nfn f() {}",
        "/// let g = Globals::new();\nlet g = Globals::new(); // not Globals::new",
        "/x/antt-terms/src/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "/x/tests/a.rs",
        "CheckOptions { limits, ..CheckOptions::default() }",
        "CheckOptions { limits: l, x, ..Default::default() }",
        "CheckOptions { x, ..CheckOptions::default() }",
        "CheckOptions { x, ..CheckOptions::under(l) }",
        "CheckOptions {\n    // keep: this\n    limits,\n    x,\n    ..Default::default()\n}",
        "CheckOptions {\n    // the budget: the thread's\n    limits: Limits::DEFAULT.with_stack(s),\n    ..Default::default()\n}",
        "CheckOptions {\n    limits: Limits::DEFAULT.with_stack(s),\n    ..Default::default()\n}",
        "CheckOptions {\n    x,\n    ..CheckOptions::under(\n    // keep: this\n    limits)\n}",
        "CheckOptions::on(s)",
        "CheckOptions::under(\n    // the budget: the thread's\n    Limits::on(s))",
        "CheckOptions::under(limits)",
        "f(check_file(src), s::check_file(&g(a, b),\n), check_file(tree, rel))",
        "f(CheckOptions::on(s))",
        "f(Globals::default(), Session::default(), <Limits as Default>::default(), Default::default())",
        "f(Globals::new(), o.unwrap_or_else(k::Globals::new))",
        "f(Limits::DEFAULT.max_bytes, store::Limits::default())",
        "f(Session::new(), CheckOptions::default())",
        "f(StepLimits::DEFAULT, MyGlobals::new(), MyGlobals::new, ACheckOptions::default(), ASession::new())",
        "let l = Limits::DEFAULT\n    .with_stack(s);",
        "let l = Limits::on(s);",
        "s::CheckOptions { x, ..s::CheckOptions::under(limits) }",
        "s::CheckOptions { x, limits, ..Default::default() }",
        "use antt_terms::store::Limits;\nf(CheckOptions { limits: Limits::DEFAULT.with_stack(s), ..Default::default() })",
        "use antt_terms::store::Limits;\nf(Limits::DEFAULT.with_stack(s))",
        "use antt_terms::store::Limits;\nf(Limits::on(s))",
        # (a doc test is a crate of its own)
        'CheckOptions { limits: of("http://x"), ..Default::default() }',
        'f("CheckOptions { x, ..Default::default() }", r"CheckOptions { y", "CheckOptions::under(Limits::on(s))")',
        'pub fn check_file(src: &str) {} // check_file(src)\nf("check_file(src)", x.check_file(src))',
        'x.expect("by Globals::new, not \\" Limits::DEFAULT"); let c = \'"\'; f(r#"a " Session::new()"#, br"\\", "Globals::new()")',
        )
        )
        ) + "::StackBudget::UNLIMITED"
        + ("would change" if check else "rewritten")
        + (f"; {unread} not read" if unread else "")
        args = [a for a in fields(text[m.end() : i]) if a.strip()]
        at = i
        before = NEW_AS_A_VALUE.sub(
        before, slashes, comment = line.partition("//")
        c = text[i]
        depth += (c in OPEN) - (c in CLOSE)
        depth += (c in OPEN) - (c in CLOSE)
        doc = line.lstrip().startswith(("///", "//!"))
        elif c == "'" and CHAR.match(text, i):
        elif c == '"':
        elif text.startswith("/*", i):
        elif text.startswith("//", i):
        else:
        else:
        except ValueError as e:
        except ValueError:
        f"/* don't say \"hi /* Globals::new() */ */ Globals::on({NONE})",
        f"/// let g = Globals::on({NONE});\nlet g = Globals::on(crate::StackBudget::UNLIMITED); // not Globals::new",
        f"CheckOptions {{ x, ..CheckOptions::on({NONE}) }}",
        f"f(check_file(src, {NONE}), s::check_file(&g(a, b), {NONE}), check_file(tree, rel))",
        f"f(Globals::on({NONE}), o.unwrap_or_else(|| k::Globals::on({NONE})))",
        f"f(Limits::DEFAULT_MAX_BYTES, store::Limits::on({NONE}))",
        f"f(Session::on_stack({NONE}), CheckOptions::on({NONE}))",
        f"no-default-stack: {changed} of {len(files)} files "
        for line in left:
        given = [(k, f) for k, f in enumerate(map(LIMITS.match, parts[:-1])) if f]
        i = closes(text, m.end())
        i = closes(text, m.end())
        if (got, again) != (want, want):
        if c == "," and depth == 0:
        if depth == 0:
        if given:
        if i != to:
        if len(args) == 1:
        if m.start() < at or m.start() not in in_code:
        if m.start() < at or m.start() not in in_code:
        if new != old:
        if not "".join(parts[:-1]).strip():
        if not REST.search(parts[-1]):
        if os.path.isdir(p):
        if raw:
        left = []
        line = default.sub(f"Limits::on({none})", line)
        line = FIELD.sub(lambda m: "Limits::DEFAULT_" + m.group(1).upper(), line)
        line = NEW.sub(f"Globals::on({none})", line)
        line = OPTIONS.sub(f"CheckOptions::on({none})", line)
        line = SESSION.sub(f"Session::on_stack({none})", before + slashes + comment)
        none = (
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        out.append(line)
        out.append(text[at : m.end()] + ",".join(parts))
        parts = fields(text[m.end() : i])
        parts[-1] = REST.sub(lambda _, rest=rest: ".." + rest, parts[-1])
        raw = (
        rest = f"{m.group(1)}CheckOptions::on({none})"
        return
        return text
        return text
        return text
        sys.exit(2)
        sys.exit(__doc__)
        text, lambda stretch: UNDER_ON.sub(r"CheckOptions::on(\1)", stretch)
        to = i + 1
        try:
        try:
        want = src if want is None else want
        with open(f, encoding="utf-8") as h:
    """'text' with 'change' made to each stretch of it that stands in no string, character or /* */ comment"""
    """'text' with 'none' for the second argument of each call of `check_file` that has one argument"""
    """'text' with each `CheckOptions { … }` that ends in a default rewritten; the line of each that is left alone goes to 'left'"""
    """'text', which holds no string, with each old name replaced by its successor"""
    """how many of the program's own cases fail, each said"""
    """the pieces of a struct literal's body, or of a call's arguments, between the commas that stand outside every bracket"""
    """the places and characters of 'text' from 'i' on that stand in no string, character or /* */ comment, nor (unless 'comments') in a // comment"""
    """where the bracket closes that was opened just before 'i'"""
    # (an import of `Limits` that nothing in the file uses any more)
    # (strings and comments)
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
    (
    (
    (
    (
    (
    (
    (
    (
    ("/x/tests/a.rs", "CheckOptions { limits_of: l, ..other }", None),
    ("/x/tests/a.rs", "CheckOptions { x, ..Default::default() // all else\n}", None),
    ("/x/tests/a.rs", "f(CheckOptions { x, ..Default::default()", "unreadable"),
    ("/x/tests/a.rs", 'f(Globals::new(), "never closed)', "unreadable"),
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
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    args = sys.argv[1:]
    bad = 0
    changed = unread = 0
    check = "--check" in args
    check_file(src)                                  check_file(src, StackBudget::UNLIMITED)
    CheckOptions { limits: l, x, ..Default::default() }      CheckOptions { x, ..CheckOptions::under(l) }
    CheckOptions { x, ..Default::default() }                 CheckOptions { x, ..CheckOptions::on(StackBudget::UNLIMITED) }
    CheckOptions::default()                          CheckOptions::on(StackBudget::UNLIMITED)
    depth = 1
    files = []
    for f in sorted(files):
    for i, _ in code(text, comments=True):
    for i, c in code(body):
    for j, c in code(text, i):
    for line in text.split("\n"):
    for m in CHECK_FILE.finditer(text):
    for m in LITERAL.finditer(text):
    for p in paths:
    for path, src, want in CASES:
    Globals::new()                                   Globals::on(StackBudget::UNLIMITED)
    if args == ["--cases"]:
    if cases():
    if not ANY.search(text):
    if not CHECK_FILE.search(text):
    if not LITERAL.search(text):
    if not paths:
    in_code = {i for i, _ in code(text)}
    in_code = {i for i, _ in code(text)}
    in_kernel = "/antt-terms/src/" in os.path.abspath(path).replace(os.sep, "/")
    Limits::DEFAULT, Limits::default()               Limits::on(StackBudget::UNLIMITED)
    Limits::DEFAULT.max_bytes, .max_steps            Limits::DEFAULT_MAX_BYTES, Limits::DEFAULT_MAX_STEPS
    Limits::DEFAULT.with_stack(s)                    Limits::on(s)
    main()
    out = []
    out, at = [], 0
    out, at = [], 0
    out, depth, start = [], 0, 0
    out, start, to = [], 0, 0
    paths = [a for a in args if a != "--check"]
    print(
    r"\.\.\s*(?:Default::default\(\)|(?:\w+::)*CheckOptions::on\([\w:]*StackBudget::UNLIMITED\))(?=\s*$)"
    raise ValueError("a bracket is not closed")
    return "".join(out) + change(text[start:to]) + text[to:]
    return "".join(out) + text[at:]
    return "".join(out) + text[at:]
    return "\n".join(out)
    return bad
    return IDLE.sub("", text) if len(re.findall(r"\bLimits\b", text)) == 1 else text
    return out + [body[start:]]
    Session::new()                                   Session::on_stack(StackBudget::UNLIMITED)
    sys.exit(1 if unread or (check and changed) else 0)
    text = check_file_calls(text, "antt_terms::StackBudget::UNLIMITED")
    text = options_literals(text, "antt_terms::StackBudget::UNLIMITED", left)
    text = outside_strings(
    text = outside_strings(text, lambda stretch: names(stretch, in_kernel, DEFAULT))
    text = WITH_STACK.sub("Limits::on(", text)
    tools/no-default-stack/rewrite.py --cases                       its own cases alone (every run begins with them)
    tools/no-default-stack/rewrite.py [--check] FILE.rs|DIR ...     then: cargo fmt
    while i < len(text):
"""
"""Rewrites Rust sources from the makers that took no stack budget, which are gone, to those that take one.
"no stack check": a caller who forgot the budget got a process that aborts on deep input. Their successors take a
# A path, made-up Rust, and what it becomes (None: it stays as it is; 'unreadable': it is refused).
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
]
`Globals::default()`, `Session::default()` and `<T as Default>::default()`; a `Default::default()` that is one of these
`Limits::DEFAULT`, `Globals::new()`, `CheckOptions::default()`, `check_file(src)` and antt-text's `Session::new()` meant
`limits` (it says where) or a comment after its `..Default::default()`; a `check_file(src)` in a comment; a method call `x.check_file(src)`;
`Session::new()` for antt-text's. It takes out a `use …::store::Limits;` that is left with no use. A `limits:` value
`StackBudget`, and "none" has to be written out. This program makes the mechanical part of the move, on whatever files it
ANY = re.compile(r"Limits::|Globals::new|Session::new|CheckOptions|check_file")
as it is, and the exit status is 1.
BLOCK = re.compile(r"/\*|\*/")
CASES = [
CHAR = re.compile(r"'(?:\\.|[^\\'])'")
CHECK_FILE = re.compile(r"(?<![\w`.])(?<!fn )check_file\(")
def cases():
def check_file_calls(text, none):
def closes(text, i):
def code(text, i=0, comments=False):
def fields(body):
def main():
def names(text, in_kernel, default):
def options_literals(text, none, left):
def outside_strings(text, change):
def rewrite(path, text, left):
DEFAULT = re.compile(r"(?<!\w)Limits::(?:DEFAULT\b(?!_)|default\(\))")
FIELD = re.compile(r"(?<!\w)Limits::DEFAULT\s*\.(max_bytes|max_steps)\b")
IDLE = re.compile(r"^[ \t]*use (?:antt_terms|crate)::store::Limits;\n", re.M)
if __name__ == "__main__":
import os
import re
import sys
is given:
It is idempotent. --check writes nothing and exits 1 if it would. A file that it cannot read as Rust is named and left
It leaves alone: strings and `/* */` comments; a `CheckOptions { … }` in a comment; one with `//` in the value of its
It rewrites the names in `//` comments too, for the sake of doc tests: read those changes. It takes every
LIMITS = re.compile(r"(\s*(?://[^\n]*\n\s*)*)limits\s*(?::(.*))?\Z", re.S)
LITERAL = re.compile(r"(?<!\w)((?:\w+::)*)CheckOptions\s*\{")
moves into `..under(…)`, which Rust evaluates after the other fields, and takes the comment before it along.
NEW = re.compile(r"(?<!\w)Globals::new\(\)")
NEW_AS_A_VALUE = re.compile(r"(?<!\w)((?:\w+::)*)Globals::new\b(?!\s*\()")
NONE = "antt_terms::StackBudget::UNLIMITED"
OPEN, CLOSE = "([{", ")]}"
OPTIONS = re.compile(r"(?<!\w)CheckOptions::default\(\)")
put the thread's real budget there by hand.
RAW = re.compile(r'[bc]?r(#*)"')
REST = re.compile(
SESSION = re.compile(r"(?<!\w)Session::new\(\)")
STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
types by inference.
UNDER_ON = re.compile(r"(?<!\w)CheckOptions::under\((?:\w+::)*Limits::on\(([^()]*)\)\)")
Where nothing was said it writes `StackBudget::UNLIMITED`, which keeps what the code did. In code that is not a test,
WITH_STACK = re.compile(r"(?<!\w)Limits::DEFAULT\s*\.with_stack\(")
