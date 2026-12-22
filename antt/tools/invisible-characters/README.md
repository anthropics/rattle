













   ```
   ```sh
   `unicodedata.unidata_version` must be `15.1.0` (CPython 3.13 has it), or the tool stops and says so.
   A newly assigned one becomes acceptable unless its class is one the table refuses (a new format control, a new right-to-left letter).
   It is equal as well to the real file of 16.0.0 and of 17.0.0.
   It was then compared, code point by code point, with two implementations that were at hand, and equals both: Perl 5.38.2 (Unicode 15.0.0) and ICU 78.3 through Bun 1.4.3's regular expressions (Unicode 17.0).
   It was typed in by hand.
   perl -e 'my @r; for (0..0x10FFFF) { next if $_ >= 0xD800 && $_ <= 0xDFFF; if (chr($_) =~ /\p{Default_Ignorable_Code_Point}/) { if (@r && $r[-1][1] == $_-1) { $r[-1][1] = $_ } else { push @r, [$_,$_] } } } printf "%04X..%04X\n", @$_ for @r' 2>/dev/null
   So the property is the same in 15.0.0 and in 17.0; that it is the same in 15.1.0, between them, is an inference.
   The Hangul fillers, the other well-known blanks, are Default_Ignorable already.
   The tool holds it as the constant `DEFAULT_IGNORABLE`: what `DerivedCoreProperties.txt` of Unicode 15.1.0 lists for the property (`https://www.unicode.org/Public/15.1.0/ucd/DerivedCoreProperties.txt`), merged into 17 ranges, 4,174 code points.
   To repeat the first comparison, print Perl's ranges and hold them against the constant:
   U+13441 and U+13442, EGYPTIAN HIEROGLYPH FULL BLANK and HALF BLANK, and U+16FE4 KHITAN SMALL SCRIPT FILLER are blanks by their names.
   U+1D159 MUSICAL SYMBOL NULL NOTEHEAD is a notehead that is not drawn.
   U+2800 BRAILLE PATTERN BLANK is the braille cell with no dot raised.
   U+FFFC OBJECT REPLACEMENT CHARACTER stands for an object that is not text and has no glyph of its own.
# tools/invisible-characters
## Moving to a later Unicode version
## What is in the table
## What the table does not do
## Where the data comes from
1. **General_Category** and **Bidi_Class** are read from the `unicodedata` module of the Python that runs the tool.
1. Run a Python whose `unicodedata.unidata_version` is the new version.
2. **Default_Ignorable_Code_Point** is not in `unicodedata`.
2. Set `UNICODE` to it, and bring `DEFAULT_IGNORABLE` and its count in `main` up to that version's `DerivedCoreProperties.txt`.
3. **Blank** is the constant `BLANK`, kept by hand, because no Unicode property says "has no ink".
3. Run the tool, then the tests of `antt-text`: `each_class_of_invisible_character_is_recognized` holds facts of the old version written by hand, and a code point it lists as unassigned may have been assigned.
4. Say in the change which code points changed class.
`invisible_characters.py` writes `crates/antt-text/src/invisible_table.rs`, the table of characters that no AnTT text may hold because a reader cannot count on seeing them where they stand.
A display with older data takes a character it does not know for its block's default class, so it can draw a neutral mark of a right-to-left block (U+10EFD, added in 15.0) from right to left.
An unassigned code point is refused by the tables of the version named above.
Control characters (Cc) and white space are not in the table: `is_forbidden` asks Rust's `char::is_control` and `char::is_whitespace` for those.
Everything is Unicode **15.1.0**.
If the devloop fails here and your change touched none of this, the machine's Python has moved: the message says what to do.
It does not know which glyphs a reader's font has.
It does not tell look-alikes apart (Cyrillic Е and Latin E, or an accented letter written as one code point and as two).
It goes by the class Unicode 15.1.0 gives a character.
Neither mode needs the network.
So a character that a later Unicode adds is refused, with a message that says this, until the table is regenerated.
The `BLANK` list is where it can still miss: some marks of scripts far from mathematics (joiners, selectors and modifiers such as U+1107F, U+1BC9D, U+13440) have no glyph of their own and are in no class.
The devloop runs the tool with `--check`, which fails if the committed table is not what the tool writes.
The move is a change of its own:
The rule that uses the table is `is_forbidden` in `crates/antt-text/src/lexer.rs`.
The version is the constant `UNICODE` in the tool and `UNICODE_VERSION` in the table.
| --- | --- | --- |
| `Blank` | no glyph of its own, not white space, and in no class above | a list in the tool |
| `Format` | General_Category Cf | Python |
| `Ignorable` | Default_Ignorable_Code_Point, where it is none of the three above | a list in the tool |
| `PrivateUse` | General_Category Co | Python |
| `RightToLeft` | Bidi_Class R, AL or AN, where it is in no class above | Python |
| `Unassigned` | General_Category Cn, which includes the noncharacters | Python |
| class | what it is | source |
