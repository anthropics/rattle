# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""For the programs that write antt text by rules on lines (tools/carry-nat, tools/carry-text).

`antt fmt` chooses where lines break, by their width. So such a program reads its source with those breaks taken out
(`unbroken`), and its check holds a file to the words that it would write, however they are laid out (`same_words`).
The layout is another test's to hold: crates/antt/tests/fmt_clean.rs. `unbroken/unbroken.py --cases` runs this file's own cases.
"""

import re
import sys

try:
    from .antt_words import (
        ALONE,
        BYTE,
        CLOSERS,
        LINE_COMMENT,
        MARKS_OF_A_USE_LINE,
        OPENERS,
        SECTION,
        TEXT,
        one_of,
    )
except ImportError:  # run by its path
    from antt_words import (
        ALONE,
        BYTE,
        CLOSERS,
        LINE_COMMENT,
        MARKS_OF_A_USE_LINE,
        OPENERS,
        SECTION,
        TEXT,
        one_of,
    )

# what brackets do not count in: a byte, a quoted text, an escaped name, a block comment, a `--` comment
OPAQUE = re.compile(
    "|".join(
        (BYTE.pattern, TEXT.pattern, "«[^»]*»", r"\{-.*?-\}", LINE_COMMENT.pattern)
    )
)

# In a text that is `unbroken`: a line `from a.b use c, d` or `use a.b as c` that has no mark, argument or comment
IMPORT = re.compile(
    r"(?m)^(?:from (\S+) use((?: (?!--)\S+)*)|use ([^\s{(]+)( as \S+)?) *$"
)

LICENSE = re.compile(
    r"\A(-- Copyright .*\n-- SPDX-.*\n|(--.*\n)*?-- Modified by Anthropic.*\n)\n"
)


def unbroken(text: str) -> str:
    """The text with each line that goes on with a declaration, field or statement joined to the line above, unless a
    comment stands between them, or the line above holds a `do` with its statements, which the break ends. It means what
    the text meant. It does not know block comments that span lines."""
    out, joins = [], False
    # the open blocks, each as its column and the number of brackets around it; the open brackets; a block begins
    blocks, depth, begins = [(0, 0)], 0, False
    for line in text.split("\n"):
        ends_in_a_comment = any(it.startswith("--") for it in OPAQUE.findall(line))
        code = OPAQUE.sub(lambda it: "" if it[0][0] in "{-" else '""', line)
        if not code.strip():
            out.append(line)
            joins = False
            continue
        column = len(line) - len(line.lstrip())
        if begins and column > blocks[-1][0]:
            blocks.append((column, depth))
        while len(blocks) > 1 and (column < blocks[-1][0] or depth < blocks[-1][1]):
            blocks.pop()
        if joins and (column, depth) != blocks[-1]:
            out[-1] += " " + line.lstrip()
        else:
            out.append(line)
        words = re.sub(f"[{ALONE}.]", r" \g<0> ", code).split()
        depth += sum((w in OPENERS) - (w in CLOSERS) for w in words)
        begins, joins = (
            words[-1] in ("where", "mutual", "do"),
            not (ends_in_a_comment or "do" in words[:-1]),
        )
    return "\n".join(out)


# TODO: delete this and its calls when antt no longer reads `module` and braces round a list
def turned(text: str) -> str:
    """The text with `mod _` for `module _`, and with its `use` and `open` lines written without brackets, as in
    `from a.b t use c` for `use (a.b t).{c}`. A `use` line whose group holds another stays as it is, and so does an
    `open` line whose groups nest more than eight deep."""
    use = rf"(?m)^(( *)(?:{one_of(MARKS_OF_A_USE_LINE)} )*)use "
    applied = r"\(\s*((?:.|\n(?=\2 ))*?)\s*\)"
    listed = lambda inside: rf"\{{\s*({inside}*?),?\s*\}}"
    fields = "[^{}]"
    for _ in range(8):
        fields = rf"(?:[^{{}}]|\{{{fields}*\}})"
    for old, new in (
        (rf"(?m)^( *)(?={SECTION})module", r"\1mod"),
        (use + r"([^{}\n]*\{(?:[^{}]*,)?\s*)\*(?=[\s,}])", r"\1use \3«*»"),
        (use + r"([^\s{(]+)\.\*(?!\S)", r"\1from \3 use *"),
        (use + r"([^\s{(]+)\." + listed("[^{}]"), r"\1from \3 use \4"),
        (use + applied + r"\." + listed("[^{}]"), r"\1from \3 use \4"),
        (use + applied + r"(?=(?: as \S+)? *(?:--.*)?$)", r"\1use \3"),
        (r"(?<=\suse )" + listed(fields), r"\1"),
    ):
        text = re.sub(old, new, text)
    return text


def chained(text: str) -> str:
    """The text with `[ a, b ]` written `(a ∷ b ∷ [])`. It knows lists whose elements hold no operator, comma or list."""
    return re.sub(
        r"\[\s([^\[\]↦=|]+)\s\]",
        lambda it: "(" + " ∷ ".join(re.split(r",\s+", it[1]) + ["[]"]) + ")",
        text,
    )
