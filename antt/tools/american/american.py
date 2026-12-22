














                            else f"{name}: rename to {now}"
                            f"{name}:{n}: write {now} for {was}"
                            if n
                        )
                        found += 1
                        print(
                    if was != now:
                f.write(turn(text))
                for was, now in zip(line.split(), turn(line).split(), strict=False):
                sys.exit(f"{name}: {turn(name)} already exists, so it was not renamed")
                text = f.read()
                turn(text) != text
                yield it
            "To keep a quotation or an outside name, add it to STAYS in tools/american/american.py."
            )
            [path]
            at = re.match(r"diff --git a/(?:\S*?\bantt/)?(\S+)", part)
            continue
            continue
            else [os.path.join(at, f) for at, _, fs in os.walk(path) for f in fs]
            for n, line in lines:
            if not LEFT.match(os.path.relpath(it, ROOT)) and os.path.isfile(it):
            if os.path.exists(os.path.join(ROOT, turn(name))):
            if os.path.isfile(path)
            lines = [(0, name)] + list(enumerate(text.split("\n"), 1)) * (
            os.renames(path, os.path.join(ROOT, turn(name)))
            print(f"{name}\t{turn(name)}")
            sys.exit(f"{path}: no such file or folder")
            sys.stdout.write(part if at and re.match(KEPT, at[1]) else turn(part))
            with open(path, "w", encoding="utf-8", newline="") as f:
            with open(path, encoding="utf-8", newline="") as f:
        )
        )
        else turned
        else turned.capitalize()
        except UnicodeDecodeError:
        for it in sorted(found):
        for part in re.split(r"(?m)^(?=diff --git )", sys.stdin.read()):
        found = (
        if how == "--check":
        if it.isupper()
        if it[0].isupper()
        if not os.path.exists(path):
        if turn(name) != name:
        if turn(text) != text:
        name = os.path.relpath(path, ROOT)
        print(
        r"\1el\2",
        r"\1or",
        return 0
        return it
        rf"(lab|lev|canc|mod|trav|fu|funn|tunn|chann|marv|couns)ell(ed|ing|ers?|ous){END}",
        rf"(neighb|behavi|col|fav|hon|lab|flav|hum|rum|arm|harb|endeav|rig|vig|sav|vap)our(?=s|ed|ing|er|abl|al|ful|less|hood|ite|y|{END})",
        sys.exit(__doc__)
        try:
        turned = british.sub(american, turned)
        turned.upper()
    "amort apolog author axiomat canonical capital categor central character coequal critic defunctional dual emphas equal factor final formal general "
    "global hypothes ideal initial internal item legal linear local material maxim mechan memo memor minim modular monomorph normal optim organ "
    "parallel parameter parametr parenthes penal polar priorit quant random raster real recogn regular relativ sanit serial special stabil standard summar "
    "symmetr synchron synthes token total util vector visual"
    "|(?:[Ee]vacuat(?:or|ion)|collector|visits or|only|call that) forwards|forwards them"
    "|agda-stdlib/LICENCE|Towards a practical programming|Dependant(?:-managed| requests)|through Dependant|-failed-judgements|30-levelled-pretypes"
    "|and asks the same judgements|this generalisation is not always|app::neighbours|filter_upwards|backwards_(?:(?:cons_|concat_)?induction|`)"
    "|judgemental equality as an equivalence|specialisation by unification|same behaviour can be obtained|for the elaboration judgement"
    # `forwards` as a verb
    (
    (
    ("^amongst$", "among"),
    ("^dependant", "dependent"),
    ("^enquir", "inquir"),
    ("^fulness$", "fullness"),
    ("^grey", "gray"),
    ("^miss?pelt$", "misspelled"),
    ("^mould", "mold"),
    ("^nought", "naught"),
    ("^whilst$", "while"),
    ("ageing", "aging"),
    ("anticlockwise", "counterclockwise"),
    ("artefact", "artifact"),
    ("catalogued", "cataloged"),
    ("chequered", "checkered"),
    ("manoeuvre", "maneuver"),
    ("sceptic", "skeptic"),
    ("sizeable", "sizable"),
    (r"(cent|fib|calib|theat|somb|meag)re", r"\1er"),
    (r"(judg|abridg|acknowledg)ement", r"\1ment"),
    (r"^(to|after|back|for|up|down|in|out|on|left|right)wards$", r"\1ward"),
    (r"focuss(ed|ing)", r"focus\1"),
    (rf"(anal|paral|catal)ys(e|ed|ing|ers?){END}", r"\1yz\2"),
    (rf"(cent|fib)r(ed|ing){END}", r"\1er\2"),
    (rf"(equ|sign|tri|tot|di|marsh|riv)all(ed|ing|ers?){END}", r"\1al\2"),
    (rf"(lic|off|def|pret)ence(?=s|d|less|{END})", r"\1ense"),
    (rf"(program)me(s?){END}|(catalog|analog|dialog)ue(s?){END}", r"\1\2\3\4"),
    (rf"({IZE})is(e|ed|es|ing|ers?|ations?|able|ably|ability){END}", r"\1iz\2"),
    (rf"^(kilo|centi|milli|)(met|lit)re(s?){END}", r"\1\2er\3"),
    (rf"^(re|un|)spelt(s?){END}", r"\1spelled\2"),
    (rf"^(un|)(learn|spoil|lean|burn|dream)t{END}", r"\1\2ed"),
    (rf"^enrol(s|ment|){END}", r"enroll\1"),
    (rf"^fulfil(s|ment|){END}", r"fulfill\1"),
    (rf"^practis(e|ed|es|ing){END}", r"practic\1"),
    (rf"^storey(s?){END}", lambda m: "stories" if m[1] else "story"),
    )
    ),
    ),
    for british, american in RULES:
    for path in files(paths or [ROOT]):
    for path in paths:
    found = 0
    if found:
    if how == "--patch":
    if len(sys.argv) < 2 or sys.argv[1] not in ("--check", "--write", "--patch"):
    if turned == it.lower():
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
    return (
    return 1 if found else 0
    return WORD.sub(lambda m: m.group() if m.group(1) else word(m.group()), text)
    rf"({KEPT}|mathlib/|target/|Cargo\.lock$)|.*(/target/|LICEN[SC]E|COPYING)"
    rf"\[\"[^\]\n]*\"\]\((?=https?://)|(?:https?|gs)://[^\s)>\"]+|Nat\.stabilises_of_(?:monotone|antitone)|Finset\.image_iterate_stabilises_\w+|reflection(?:'s)? ['`]?normalise|normalise t >>=|\"Learnt\", 1"
    sys.exit(main(*sys.argv[1:]))
    turned = it.lower()
  american.py --check [PATH…]   print each line and file name that is spelled otherwise, and exit 1 if there is one
  american.py --patch           rewrite a unified diff, from standard input to standard output
  american.py --write [PATH…]   rewrite them, and print each file that was renamed as OLD<tab>NEW
"""
"""Keeps the spelling American, in prose, comments, messages, names and file names.
# (mathlib/ is the Mathlib library, with its authors' names and spelling)
# A word. Each part of a name counts alone, and the letter of an escape such as \n isn't part of the next word.
# Copyright 2026 Anthropic PBC
# Files that keep their spelling: others' texts, and this tool.
# SPDX-License-Identifier: Apache-2.0
# What must match something outside: a link, a name of mathlib's or Agda's, a word that a test measures, a quotation.
#!/usr/bin/env python3
)
)
)
).replace(" ", "|")
@functools.cache
]
def files(paths):
def main(how, *paths):
def turn(text):
def word(it):
END = "(?![a-z])"
if __name__ == "__main__":
import functools
import os
import re
import sys
IZE = (
KEPT = "third_party/|tools/american/"
LEFT = re.compile(
ROOT = os.path.normpath(
RULES = [
RULES = [(re.compile(british), american) for british, american in RULES]
STAYS = (
To keep a quotation, an outside name or the verb "forwards", add it to STAYS.
With no PATH it reads all of antt but the files in LEFT. It can't tell the verb "analyses" from the noun, so change the verb by hand.
WORD = re.compile(rf"({STAYS}|\\[nt])|[A-Z]?[a-z]+|[A-Z]+(?![a-z])")
