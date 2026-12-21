#!/usr/bin/env python3
# DerivedCoreProperties-15.1.0.txt
# Date: 2023-08-07, 15:21:24 GMT
# © 2023 Unicode®, Inc.
# Unicode and the Unicode Logo are registered trademarks of Unicode, Inc. in the U.S. and other countries.
# For terms of use, see https://www.unicode.org/terms_of_use.html
#
# Unicode Character Database
#   For documentation, see https://www.unicode.org/reports/tr44/
# Modified by Anthropic, 2026-12-13

"""Writes crates/antt-text/src/invisible_table.rs: the characters no antt text may hold because a
reader cannot count on seeing them where they stand.

    python3 tools/invisible-characters/invisible_characters.py            # write the table
    python3 tools/invisible-characters/invisible_characters.py --check    # fail if it is stale

People review antt text by eye, so a text must not hold what a reader cannot see, or what is drawn
out of its place. The table gives every code point of the classes below, as sorted ranges. README.md, beside this file,
says where the data comes from and how to move to a later Unicode version. No network is needed.
"""

import pathlib
import sys
import unicodedata

# The Unicode version of every list in this file and of the Python that runs it.
UNICODE = "15.1.0"

# Default_Ignorable_Code_Point of DerivedCoreProperties.txt, merged into 17 ranges: 4,174 code points.
DEFAULT_IGNORABLE = [
    (0x00AD, 0x00AD),
    (0x034F, 0x034F),
    (0x061C, 0x061C),
    (0x115F, 0x1160),
    (0x17B4, 0x17B5),
    (0x180B, 0x180F),
    (0x200B, 0x200F),
    (0x202A, 0x202E),
    (0x2060, 0x206F),
    (0x3164, 0x3164),
    (0xFE00, 0xFE0F),
    (0xFEFF, 0xFEFF),
    (0xFFA0, 0xFFA0),
    (0xFFF0, 0xFFF8),
    (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A),
    (0xE0000, 0xE0FFF),
]

# Characters with no ink of their own that no Unicode property singles out. Kept by hand.
BLANK = {
    0x2800: "BRAILLE PATTERN BLANK",
    0xFFFC: "OBJECT REPLACEMENT CHARACTER",
    0x13441: "EGYPTIAN HIEROGLYPH FULL BLANK",
    0x13442: "EGYPTIAN HIEROGLYPH HALF BLANK",
    0x16FE4: "KHITAN SMALL SCRIPT FILLER",
    0x1D159: "MUSICAL SYMBOL NULL NOTEHEAD",
}

TABLE = (
    pathlib.Path(__file__).absolute().parents[2]  # (of the link in tools/)
    / "crates/antt-text/src/invisible_table.rs"
)

# The classes in the order they are tried: (variant, what the generated file says of it).
CLASSES = [
    (
        "Format",
        "General_Category Cf: it acts on how the text around it is drawn. Most draw nothing.",
    ),
    (
        "Unassigned",
        "General_Category Cn: no character in this version (noncharacters included).",
    ),
    (
        "PrivateUse",
        "General_Category Co: what it draws, if anything, is the font's choice.",
    ),
    (
        "Ignorable",
        "Default_Ignorable_Code_Point, and in none of the classes above: drawn as nothing.",
    ),
    ("Blank", "It has no glyph of its own, though it is not white space."),
    (
        "RightToLeft",
        "Bidi_Class R, AL or AN: drawn from right to left, with whatever stands between two of them.",
    ),
]


def class_of(code):
