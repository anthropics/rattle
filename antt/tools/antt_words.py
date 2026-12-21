# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""antt's reserved words and lexical patterns, for programs that read antt's text without running antt.

The words are in words/words.json, which the test in crates/antt-elab/src/tests/words.rs writes from the lexer.
The patterns below are written by hand. --check tests them against the samples in words.json, each a text with the lexer's reading of it.

    python3 tools/words/words.py --write    rewrite the TextMate grammar, editors/antt.tmLanguage.json
    python3 tools/words/words.py --check    fail if it is out of date, or if it reads a sample differently from the lexer (devloop.sh runs this)
"""

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent / "words"
TABLE = json.loads((HERE / "words.json").read_text(encoding="utf-8"))

RESERVED = frozenset(TABLE["keywords"] + TABLE["sorts"] + TABLE["signs"])
DELIMITERS = TABLE["delimiters"]
# The words that may stand in front of a declaration, in their order. Those that are not reserved are names elsewhere: 'instance : T' declares one.
MARKS = tuple(TABLE["marks"])
MARKS_OF_A_USE_LINE = tuple(TABLE["marks_of_a_use_line"])


def neither_space_nor(delimiters):
    return "[^\\s" + re.sub(r"[\\\[\]^-]", r"\\\g<0>", delimiters) + "]"


def but(*left_out):
    return "".join(c for c in DELIMITERS if c not in left_out)


def one_of(words):
    return "(?:" + "|".join(re.escape(word) for word in words) + ")"


# the delimiters that are a token each
ALONE = but(".", '"', "«", "»")

# Pattern strings, in the syntax that both Python's re and VS Code's Oniguruma accept.
NAME_CHAR = neither_space_nor(DELIMITERS)
# matches where a word begins, but not just after a dot
BEGINS = f"(?<!{neither_space_nor(but('.', '«'))})"
# matches where a word ends, unless a dot joins it to a next segment
ENDS = f"(?!{NAME_CHAR}|\\.{neither_space_nor(but('«'))})"
PATTERN = "pattern(?=\\s+(?:unfoldable\\s+)?abbrev\\s)"
OTHER_MARK = one_of(w for w in MARKS if w != "pattern")
ANY_MARKS = f"(?:(?:{PATTERN}|{OTHER_MARK}(?!\\s*[:{{]))\\s+)*"
# the head of a block whose declarations share parameters
SECTION = f"mod(?:ule)?\\s+_{ENDS}"
OPENERS, CLOSERS = ("(", "{", "⦃", "["), (")", "}", "⦄", "]")

LINE_COMMENT = re.compile(f"(?<!{neither_space_nor(but('«'))})--.*")
TEXT = re.compile(r'"(?:[^"\\\n]|\\.)*"')
BYTE = re.compile(
    BEGINS
    + r"""b'(?:\\x[0-9a-fA-F]{2}|\\[\\"'nrt0]|[ -&(-\[\]-~])'"""
    + f"(?!{NAME_CHAR})"
)


def leading_marks(words):
    """How many marks the list 'words', a declaration's first words, begins with. A word before ':' or '{' is a name, and so is 'pattern' where no 'abbrev' follows."""
    n = 0
    while (
        n + 1 < len(words)
        and words[n] in MARKS
        and words[n + 1] not in (":", "{")
        and (words[n] != "pattern" or "abbrev" in words[n + 1 : n + 3])
    ):
        n += 1
    return n


def use_of_a_from_line(words):
    """Where the 'use' stands in 'words', the tokens of an item behind its marks, if they are a line 'from a.b use c'. Else None: 'from' is a name there."""
    depth = 0
    for n, word in enumerate(words if words[:1] == ["from"] else []):
        if depth == 0 and word in ("use", ":", "=", ";", *CLOSERS):
            return n if word == "use" else None
        depth += (word in OPENERS) - (word in CLOSERS)
    return None


GRAMMAR = HERE.parent.parent / "editors/antt.tmLanguage.json"
SCOPES = {
    "comment": "comment.line.double-dash.antt",
    "text": "string.quoted.double.antt",
    "numeral": "constant.numeric.antt",
    "keyword": "keyword.control.antt",
    "sort": "constant.language.antt",
    "sign": "keyword.operator.antt",
    "hole": "invalid.hole.antt",
    "escape": "variable.other.escaped.antt",
    "declared": "entity.name.function.antt",
    "operator": "keyword.operator.antt",
    "type": "entity.name.type.antt",
}
# Kinds that color names, which the lexer's samples do not list.
NAMES = ("escape", "declared", "operator", "type")


def rules():
