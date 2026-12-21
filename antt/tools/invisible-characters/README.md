# tools/invisible-characters

`invisible_characters.py` writes `crates/antt-text/src/invisible_table.rs`, the table of characters that no AnTT text may hold because a reader cannot count on seeing them where they stand.
The rule that uses the table is `is_forbidden` in `crates/antt-text/src/lexer.rs`.
The devloop runs the tool with `--check`, which fails if the committed table is not what the tool writes.
Neither mode needs the network.

## What is in the table

| class | what it is | source |
| --- | --- | --- |
| `Format` | General_Category Cf | Python |
| `Unassigned` | General_Category Cn, which includes the noncharacters | Python |
| `PrivateUse` | General_Category Co | Python |
| `Ignorable` | Default_Ignorable_Code_Point, where it is none of the three above | a list in the tool |
| `Blank` | no glyph of its own, not white space, and in no class above | a list in the tool |
| `RightToLeft` | Bidi_Class R, AL or AN, where it is in no class above | Python |

Control characters (Cc) and white space are not in the table: `is_forbidden` asks Rust's `char::is_control` and `char::is_whitespace` for those.

## Where the data comes from

Everything is Unicode **15.1.0**.
The version is the constant `UNICODE` in the tool and `UNICODE_VERSION` in the table.

1. **General_Category** and **Bidi_Class** are read from the `unicodedata` module of the Python that runs the tool.
   `unicodedata.unidata_version` must be `15.1.0` (CPython 3.13 has it), or the tool stops and says so.
2. **Default_Ignorable_Code_Point** is not in `unicodedata`.
   The tool holds it as the constant `DEFAULT_IGNORABLE`: what `DerivedCoreProperties.txt` of Unicode 15.1.0 lists for the property (`https://www.unicode.org/Public/15.1.0/ucd/DerivedCoreProperties.txt`), merged into 17 ranges, 4,174 code points.
   It was typed in by hand.
   It was then compared, code point by code point, with two implementations that were at hand, and equals both: Perl 5.38.2 (Unicode 15.0.0) and ICU 78.3 through Bun 1.4.3's regular expressions (Unicode 17.0).
   It is equal as well to the real file of 16.0.0 and of 17.0.0.
   So the property is the same in 15.0.0 and in 17.0; that it is the same in 15.1.0, between them, is an inference.
