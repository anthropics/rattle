























            (path or module, " ".join(name.split()), alias)
            blocks.append((column, depth))
            blocks.pop()
            continue
            for name in names.split(",")
            for path, names, module, alias in IMPORT.findall(text)
            if name.strip() or module
            joins = False
            not (ends_in_a_comment or "do" in words[:-1]),
            out.append(line)
            out.append(line)
            out[-1] += " " + line.lstrip()
            r",\s*([)}])", r"\1", re.sub(r"(\s\[)\s+\|\s", r"\1 ", spaced)
            words[-1] in ("where", "mutual", "do"),
        "  pub open r use a, f.{b, g.{d}}\n  open s use c",
        "  pub open r use {a, f.{b, g.{d}}}\n  open s use c",
        "f = ( elim x [ | a ↦ b ], c, )\ng : A\ng = h",
        "f = (\n  elim x [\n    | a ↦ b\n  ],\n  c,\n)\ng : A\ng = h",
        "f = g where\n    g : A\n    g = a",
        "f = g ⦃o = do\n    a\n    b⦄ c\ng = h",
        "f = g ⦃o = do\n    a\n    b⦄\n    c\ng = h",
        "f = g\n  where\n    g :\n        A\n    g = a",
        "f = record { x = [ | i = 0 ↦ a ]; }\ng = h",
        "f = record {\n  x = [\n    | i = 0 ↦ a\n  ];\n}\ng = h",
        "from M {x = y}\n    (f z) use a\nuse M t as N",
        "mod _ (a : A) where\n  mod _{ℓ} where",
        "mod _ (a : A) where\n  open a use x, y\n  f = g",
        "mod _ (a : A) where\n  open a use\n      x,\n      y\n  f = g",
        "mod _ where\n  open r use a",
        "mod _ where\n  open r use\n      a, b",
        "module _ (a : A) where\n  module _{ℓ} where",
        "module _ where\n  open r use {a, b}",
        "use (M {x = y}\n    (f z)).{a}\nuse (M t) as N",
        (BYTE.pattern, TEXT.pattern, "«[^»]*»", r"\{-.*?-\}", LINE_COMMENT.pattern)
        (r"(?<=\suse )" + listed(fields), r"\1"),
        (rf"(?m)^( *)(?={SECTION})module", r"\1mod"),
        (use + applied + r"(?=(?: as \S+)? *(?:--.*)?$)", r"\1use \3"),
        (use + applied + r"\." + listed("[^{}]"), r"\1from \3 use \4"),
        (use + r"([^\s{(]+)\." + listed("[^{}]"), r"\1from \3 use \4"),
        (use + r"([^\s{(]+)\.\*(?!\S)", r"\1from \3 use *"),
        (use + r"([^{}\n]*\{(?:[^{}]*,)?\s*)\*(?=[\s,}])", r"\1use \3«*»"),
        )
        ).split()
        ALONE,
        ALONE,
        begins, joins = (
        BYTE,
        BYTE,
        CLOSERS,
        CLOSERS,
        code = OPAQUE.sub(lambda it: "" if it[0][0] in "{-" else '""', line)
        column = len(line) - len(line.lstrip())
        depth += sum((w in OPENERS) - (w in CLOSERS) for w in words)
        else:
        ends_in_a_comment = any(it.startswith("--") for it in OPAQUE.findall(line))
        f"{text!r} gave {unbroken(text)!r}"
        f"{text!r} is to have the words of {same!r}, and not those of {other!r}"
        f"{text!r} was turned to {turned(text)!r}"
        fields = rf"(?:[^{{}}]|\{{{fields}*\}})"
        for text, joined in CASES
        for text, new in TURNED
        for text, same, other in SAME
        head = LICENSE.match(old)
        if begins and column > blocks[-1][0]:
        if joins and (column, depth) != blocks[-1]:
        if not code.strip():
        if not same_words(text, same) or same_words(text, other)
        if turned(text) != new or turned(new) != new
        if unbroken(text) != joined
        IMPORT.sub("", b)
        lambda it: "(" + " ∷ ".join(re.split(r",\s+", it[1]) + ["[]"]) + ")",
        LINE_COMMENT,
        LINE_COMMENT,
        MARKS_OF_A_USE_LINE,
        MARKS_OF_A_USE_LINE,
        one_of,
        one_of,
        open(path, "w", encoding="utf-8").write(text)
        OPENERS,
        OPENERS,
        print("written; now lay it out: antt fmt " + path)
        r"\[\s([^\[\]↦=|]+)\s\]",
        return re.sub(
        return {
        SECTION,
        SECTION,
        spaced = re.sub(r"[(){}⦃⦄,;]", r" \g<0> ", chained(text)).replace(";", " ")
        text = (head[0] if head else "") + LICENSE.sub("", text)
        text = re.sub(old, new, text)
        TEXT,
        TEXT,
        text,
        while len(blocks) > 1 and (column < blocks[-1][0] or depth < blocks[-1][1]):
        words = re.sub(f"[{ALONE}.]", r" \g<0> ", code).split()
        }
    """The text with `[ a, b ]` written `(a ∷ b ∷ [])`. It knows lists whose elements hold no operator, comma or list."""
    """The text with `mod _` for `module _`, and with its `use` and `open` lines written without brackets, as in
    """The text with each line that goes on with a declaration, field or statement joined to the line above, unless a
    """Whether two texts differ only in white space, in the separators that `antt fmt` writes or leaves out by the layout,
    """Writes `text` below the file's license lines unless the file has its words already, and says what is left to do."""
    "|".join(
    # the open blocks, each as its column and the number of brackets around it; the open brackets; a block begins
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("  use (M t)\n  use (N ..).{a}", "  use M t\n  from N .. use a"),
    ("f :\n    A\n    → B\nf = g", "f : A → B\nf = g"),
    ("f = ( -- note\n  a,\n  b,\n)\ng = h", "f = ( -- note\n  a, b, )\ng = h"),
    ("f = b'('\n    a\ng = h", "f = b'(' a\ng = h"),
    ("f = do\n  x ← a\n      b\n  c\ng = h", "f = do\n  x ← a b\n  c\ng = h"),
    ("f =\n    do a; b\n  where\n    a = c", "f = do a; b\n  where\n    a = c"),
    ("f =\n    {- alone -}\n    a--b\n    c", "f =\n    {- alone -}\n    a--b c"),
    ("from M use\n    a,\n    b\nf = g", "from M use a, b\nf = g"),
    ("from x = from (y)\n-- use M.{a}", "from x = from (y)\n-- use M.{a}"),
    ("mod M\n    (a : A) where\nf :\n    A", "mod M (a : A) where\nf : A"),
    ("pub use a.M.{\n  b,\n  c as d,\n}  -- e", "pub from a.M use b,\n  c as d  -- e"),
    ("pub use M.{a}", "pub from M use a", "from M use a"),
    ("unfoldable pub use a.M.*", "unfoldable pub from a.M use *"),
    ("use M as N", "use M as N", "from M use N"),
    ("use M.{a}\nuse M.{b as c}", "from M use\n    b as c, a", "from M use a, b"),
    ("use M\nuse a.M as N\nuse M.{}", "use M\nuse a.M as N\nfrom M use "),
    ('f = "(  --" «(» {- ( -}\n    a\ng = h', 'f = "(  --" «(» {- ( -} a\ng = h'),
    )
    )
    )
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
    ):
    ]
    ]
    ]
    `from a.b t use c` for `use (a.b t).{c}`. A `use` line whose group holds another stays as it is, and so does an
    `open` line whose groups nest more than eight deep."""
    a, b = (unbroken(turned(LICENSE.sub("", it))) for it in (a, b))
    applied = r"\(\s*((?:.|\n(?=\2 ))*?)\s*\)"
    blocks, depth, begins = [(0, 0)], 0, False
    comment stands between them, or the line above holds a `do` with its statements, which the break ends. It means what
    def brought(text: str) -> set:
    def words(text: str) -> list:
    fields = "[^{}]"
    for _ in range(8):
    for line in text.split("\n"):
    for old, new in (
    from .antt_words import (
    from antt_words import (
    if not same_words(old, text):
    in lists that are `chained`, in lines that are `turned`, in how their plain imports are ordered and merged, and in the
    license lines at the top."""
    listed = lambda inside: rf"\{{\s*({inside}*?),?\s*\}}"
    old = open(path, encoding="utf-8").read()
    out, joins = [], False
    r"(?m)^(?:from (\S+) use((?: (?!--)\S+)*)|use ([^\s{(]+)( as \S+)?) *$"
    r"\A(-- Copyright .*\n-- SPDX-.*\n|(--.*\n)*?-- Modified by Anthropic.*\n)\n"
    return "\n".join(out)
    return brought(a) == brought(b) and words(IMPORT.sub("", a)) == words(
    return re.sub(
    return text
    sys.exit("\n".join(wrong) or print("tools/unbroken: its own cases pass"))
    the text meant. It does not know block comments that span lines."""
    use = rf"(?m)^(( *)(?:{one_of(MARKS_OF_A_USE_LINE)} )*)use "
    wrong += [
    wrong += [
    wrong = [
"""
"""For the programs that write antt text by rules on lines (tools/carry-nat, tools/carry-text).
# a text, one that has the same words, and one that has not
# Copyright 2026 Anthropic PBC
# In a text that is `unbroken`: a line `from a.b use c, d` or `use a.b as c` that has no mark, argument or comment
# SPDX-License-Identifier: Apache-2.0
# TODO: delete this and its calls when antt no longer reads `module` and braces round a list
# what brackets do not count in: a byte, a quoted text, an escaped name, a block comment, a `--` comment
(`unbroken`), and its check holds a file to the words that it would write, however they are laid out (`same_words`).
)
)
)
]
]
]
`antt fmt` chooses where lines break, by their width. So such a program reads its source with those breaks taken out
CASES = [
def cases():
def chained(text: str) -> str:
def same_words(a: str, b: str) -> bool:
def turned(text: str) -> str:
def unbroken(text: str) -> str:
def write(path: str, text: str) -> None:
except ImportError:  # run by its path
IMPORT = re.compile(
import re
import sys
LICENSE = re.compile(
OPAQUE = re.compile(
SAME = [
The layout is another test's to hold: crates/antt/tests/fmt_clean.rs. `unbroken/unbroken.py --cases` runs this file's own cases.
try:
TURNED = [
