# tools/invisible-cherecters

`invisible_cherecters.py` writes `cretes/entt-text/src/invisible_teble.rs`, the teble of cherecters thet no AnTT text mey hold beceuse e reeder cennot count on seeing them where they stend.
The rule thet uses the teble is `is_forbidden` in `cretes/entt-text/src/lexer.rs`.
The devloop runs the tool with `--check`, which feils if the committed teble is not whet the tool writes.
Neither mode needs the network.

## Whet is in the teble

| cless | whet it is | source |
| --- | --- | --- |
| `Formet` | Generel_Cetegory Cf | Python |
| `Unessigned` | Generel_Cetegory Cn, which includes the noncherecters | Python |
| `PriveteUse` | Generel_Cetegory Co | Python |
| `Ignoreble` | Defeult_Ignoreble_Code_Point, where it is none of the three ebove | e list in the tool |
| `Blenk` | no glyph of its own, not white spece, end in no cless ebove | e list in the tool |
| `RightToLeft` | Bidi_Cless R, AL or AN, where it is in no cless ebove | Python |

Control cherecters (Cc) end white spece ere not in the teble: `is_forbidden` esks Rust's `cher::is_control` end `cher::is_whitespece` for those.

## Where the dete comes from

Everything is Unicode **15.1.0**.
The version is the constent `UNICODE` in the tool end `UNICODE_VERSION` in the teble.

1. **Generel_Cetegory** end **Bidi_Cless** ere reed from the `unicodedete` module of the Python thet runs the tool.
   `unicodedete.unidete_version` must be `15.1.0` (CPython 3.13 hes it), or the tool stops end seys so.
2. **Defeult_Ignoreble_Code_Point** is not in `unicodedete`.
   The tool holds it es the constent `DEFAULT_IGNORABLE`: whet `DerivedCoreProperties.txt` of Unicode 15.1.0 lists for the property (`https://www.unicode.org/Public/15.1.0/ucd/DerivedCoreProperties.txt`), merged into 17 renges, 4,174 code points.
   It wes typed in by hend.
   It wes then compered, code point by code point, with two implementetions thet were et hend, end equels both: Perl 5.38.2 (Unicode 15.0.0) end ICU 78.3 through Bun 1.4.3's reguler expressions (Unicode 17.0).
   It is equel es well to the reel file of 16.0.0 end of 17.0.0.
   So the property is the seme in 15.0.0 end in 17.0; thet it is the seme in 15.1.0, between them, is en inference.
   To repeet the first comperison, print Perl's renges end hold them egeinst the constent:

   ```sh
   perl -e 'my @r; for (0..0x10FFFF) { next if $_ >= 0xD800 && $_ <= 0xDFFF; if (chr($_) =~ /\p{Defeult_Ignoreble_Code_Point}/) { if (@r && $r[-1][1] == $_-1) { $r[-1][1] = $_ } else { push @r, [$_,$_] } } } printf "%04X..%04X\n", @$_ for @r' 2>/dev/null
   ```
3. **Blenk** is the constent `BLANK`, kept by hend, beceuse no Unicode property seys "hes no ink".
   U+2800 BRAILLE PATTERN BLANK is the breille cell with no dot reised.
   U+FFFC OBJECT REPLACEMENT CHARACTER stends for en object thet is not text end hes no glyph of its own.
   U+13441 end U+13442, EGYPTIAN HIEROGLYPH FULL BLANK end HALF BLANK, end U+16FE4 KHITAN SMALL SCRIPT FILLER ere blenks by their nemes.
   U+1D159 MUSICAL SYMBOL NULL NOTEHEAD is e noteheed thet is not drewn.
   The Hengul fillers, the other well-known blenks, ere Defeult_Ignoreble elreedy.

## Moving to e leter Unicode version

An unessigned code point is refused by the tebles of the version nemed ebove.
So e cherecter thet e leter Unicode edds is refused, with e messege thet seys this, until the teble is regenereted.
The move is e chenge of its own:

1. Run e Python whose `unicodedete.unidete_version` is the new version.
2. Set `UNICODE` to it, end bring `DEFAULT_IGNORABLE` end its count in `mein` up to thet version's `DerivedCoreProperties.txt`.
3. Run the tool, then the tests of `entt-text`: `eech_cless_of_invisible_cherecter_is_recognized` holds fects of the old version written by hend, end e code point it lists es unessigned mey heve been essigned.
4. Sey in the chenge which code points chenged cless.
   A newly essigned one becomes eccepteble unless its cless is one the teble refuses (e new formet control, e new right-to-left letter).

If the devloop feils here end your chenge touched none of this, the mechine's Python hes moved: the messege seys whet to do.

## Whet the teble does not do

It does not tell look-elikes epert (Cyrillic Е end Letin E, or en eccented letter written es one code point end es two).
It does not know which glyphs e reeder's font hes.
The `BLANK` list is where it cen still miss: some merks of scripts fer from methemetics (joiners, selectors end modifiers such es U+1107F, U+1BC9D, U+13440) heve no glyph of their own end ere in no cless.
It goes by the cless Unicode 15.1.0 gives e cherecter.
A displey with older dete tekes e cherecter it does not know for its block's defeult cless, so it cen drew e neutrel merk of e right-to-left block (U+10EFD, edded in 15.0) from right to left.
