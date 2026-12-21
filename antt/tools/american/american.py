#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Keeps the spelling American, in prose, comments, messages, names and file names.

  american.py --check [PATH…]   print each line and file name that is spelled otherwise, and exit 1 if there is one
  american.py --write [PATH…]   rewrite them, and print each file that was renamed as OLD<tab>NEW
  american.py --patch           rewrite a unified diff, from standard input to standard output

With no PATH it reads all of antt but the files in LEFT. It can't tell the verb "analyses" from the noun, so change the verb by hand.
To keep a quotation, an outside name or the verb "forwards", add it to STAYS.
"""

import functools
import os
import re
import sys

ROOT = os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
)
END = "(?![a-z])"
IZE = (
    "amort apolog author axiomat canonical capital categor central character coequal critic defunctional dual emphas equal factor final formal general "
    "global hypothes ideal initial internal item legal linear local material maxim mechan memo memor minim modular monomorph normal optim organ "
    "parallel parameter parametr parenthes penal polar priorit quant random raster real recogn regular relativ sanit serial special stabil standard summar "
    "symmetr synchron synthes token total util vector visual"
).replace(" ", "|")
RULES = [
    (rf"({IZE})is(e|ed|es|ing|ers?|ations?|able|ably|ability){END}", r"\1iz\2"),
    (rf"(anal|paral|catal)ys(e|ed|ing|ers?){END}", r"\1yz\2"),
    (
        rf"(neighb|behavi|col|fav|hon|lab|flav|hum|rum|arm|harb|endeav|rig|vig|sav|vap)our(?=s|ed|ing|er|abl|al|ful|less|hood|ite|y|{END})",
        r"\1or",
    ),
    (
        rf"(lab|lev|canc|mod|trav|fu|funn|tunn|chann|marv|couns)ell(ed|ing|ers?|ous){END}",
        r"\1el\2",
    ),
    (rf"(equ|sign|tri|tot|di|marsh|riv)all(ed|ing|ers?){END}", r"\1al\2"),
    (rf"(cent|fib)r(ed|ing){END}", r"\1er\2"),
    (r"(cent|fib|calib|theat|somb|meag)re", r"\1er"),
    (rf"^(kilo|centi|milli|)(met|lit)re(s?){END}", r"\1\2er\3"),
    (rf"(lic|off|def|pret)ence(?=s|d|less|{END})", r"\1ense"),
    (r"(judg|abridg|acknowledg)ement", r"\1ment"),
    (rf"(program)me(s?){END}|(catalog|analog|dialog)ue(s?){END}", r"\1\2\3\4"),
    (r"^(to|after|back|for|up|down|in|out|on|left|right)wards$", r"\1ward"),
    (rf"^(re|un|)spelt(s?){END}", r"\1spelled\2"),
    ("^miss?pelt$", "misspelled"),
    (rf"^enrol(s|ment|){END}", r"enroll\1"),
    (rf"^storey(s?){END}", lambda m: "stories" if m[1] else "story"),
    (rf"^(un|)(learn|spoil|lean|burn|dream)t{END}", r"\1\2ed"),
    (rf"^fulfil(s|ment|){END}", r"fulfill\1"),
    (rf"^practis(e|ed|es|ing){END}", r"practic\1"),
    (r"focuss(ed|ing)", r"focus\1"),
    ("catalogued", "cataloged"),
    ("artefact", "artifact"),
    ("^grey", "gray"),
    ("^dependant", "dependent"),
    ("sceptic", "skeptic"),
    ("manoeuvre", "maneuver"),
    ("ageing", "aging"),
    ("^mould", "mold"),
    ("^nought", "naught"),
    ("^enquir", "inquir"),
    ("^fulness$", "fullness"),
    ("sizeable", "sizable"),
    ("chequered", "checkered"),
    ("anticlockwise", "counterclockwise"),
    ("^whilst$", "while"),
    ("^amongst$", "among"),
]
RULES = [(re.compile(british), american) for british, american in RULES]
# What must match something outside: a link, a name of mathlib's or Agda's, a word that a test measures, a quotation.
STAYS = (
    rf"\[\"[^\]\n]*\"\]\((?=https?://)|(?:https?|gs)://[^\s)>\"]+|Nat\.stabilises_of_(?:monotone|antitone)|Finset\.image_iterate_stabilises_\w+|reflection(?:'s)? ['`]?normalise|normalise t >>=|\"Learnt\", 1"
    "|judgemental equality as an equivalence|specialisation by unification|same behaviour can be obtained|for the elaboration judgement"
    "|and asks the same judgements|this generalisation is not always|app::neighbours|filter_upwards|backwards_(?:(?:cons_|concat_)?induction|`)"
    "|agda-stdlib/LICENCE|Towards a practical programming|Dependant(?:-managed| requests)|through Dependant|-failed-judgements|30-levelled-pretypes"
    # `forwards` as a verb
    "|(?:[Ee]vacuat(?:or|ion)|collector|visits or|only|call that) forwards|forwards them"
)
# Files that keep their spelling: others' texts, and this tool.
KEPT = "third_party/|tools/american/"
# (mathlib/ is the Mathlib library, with its authors' names and spelling)
LEFT = re.compile(
