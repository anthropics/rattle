













                                        " {%s}" % " ".join(dr.levels)
                                        else ""
                                        if dr.levels
                                    " " * dr.ind
                                    " {%s}" % " ".join(lv) if lv else "",
                                    "unfold %s in " % " ".join(pre) if pre else "",
                                    )
                                    + " : "
                                    + (
                                    + e["y"]
                                    + hs,
                                    body,
                                    e["z"],
                                    e["z"],
                                    sa[3],
                                    shh[3],
                                "%s%s : %s(%s) → (%s)\n%s = λ x. x"
                                % (
                                )
                                + [
                                ]
                                dr.mods
                            " {%s}" % " ".join(lv) if lv else "",
                            "\n".join(
                            "hybrids not written: the respelling is not well bracketed"
                            "unfold %s in " % " ".join(pre) if pre else "",
                            )
                            )
                            e["t"],
                            e["t"],
                            e["z"] = "lawz%d" % n
                            j += 1
                            not lines[j].strip() or indent(lines[j]) > dr.ind
                            out.append(
                            sa[3],
                            sr[3],
                            WTOK % re.escape(r), e["y"], "\n".join(lines[j : dr.last])
                        "%s%s : %s(%s) → (%s)\n%s = λ x. x"
                        # a control: is the hybrid's whole type one with a's? (else the respelling went wrong, and its refusal says nothing)
                        % (
                        )
                        )
                        )
                        ):
                        ] += 1  # one such text would cost the whole file its report
                        a=adm[0],
                        body = re.sub(
                        c[
                        c["hybrids"] += 1
                        continue
                        da.sig,
                        dh = copy.copy(dr)
                        dh.sig = hs
                        dr, sr, lines, known, []
                        dr.sig,
                        e["y"] = "lawy%d" % n
                        g=g,
                        if shh is not None:
                        j = dr.first + 1
                        kind=res[f + "/" + r][1] or res[f + "/" + r][0],
                        one=False,
                        out.append(
                        r=r,
                        set(b[0] for b in sa[1][sa[4] :] + sr[1][sr[4] :]),
                        shh = shape(dh)[0]
                        t=None,
                        tag="unread",
                        while j < dr.last and (
                        y=None,
                    '{"name":"scratch","src":"."}'
                    )
                    )
                    )
                    )
                    c["pairs"] += 1
                    dr = defs.get(r)
                    e = dict(
                    e["one"] = norm(da, sa, lines, known, []) == norm(
                    e["t"] = "lawt%d" % n
                    e["tag"], hs = hybrid(
                    elif e["tag"] == "mixed" and not dr.mut:
                    idx.append(e)
                    if e["tag"] == "mixed" and not balanced(hs):
                    if sa is None or sr is None:
                    lv = sorted(set(da.levels + dr.levels))
                    n += 1
                    open(os.path.join(dst, "law-index.json"), "w"),
                    out.append(
                    pre = list(dict.fromkeys(sa[0] + sr[0] + da.unf + dr.unf))
                    sr = shape(dr)[0] if dr else None
                    text.rstrip("\n") + "\n\n" + PRELUDE.strip("\n") + "\n"
                    {"pairs": [], "notasked": []},
                )
                )
                )
                adm = [k.split("/")[-1] for k in ks if res[k][0] == "admitted"]
                by[g.split("/")[0]].append((g, ks))
                da = defs.get(adm[0])
                for r in ref:
                idx, open(os.path.join(dst, "two-index.json"), "w"), ensure_ascii=False
                json.dump(
                open(os.path.join(dst, "antt-project.json"), "w").write(
                open(p, "w", encoding="utf8").write(
                p
                ref = [k.split("/")[-1] for k in ks if res[k][0] != "admitted"]
                return False
                sa = shape(da)[0] if da else None
                st.pop()
            "%-6s folders %3d groups at two verdicts %5d (admitted, refused) pairs %5d hybrids %5d"
            % (s, len(by), sum(len(v) for v in by.values()), c["pairs"], c["hybrids"])
            & FORMAL
            ((HB[k] if k < len(HB) else set()) | (HA[i] if i < len(HA) else set()))
            )
            ):  # no group of this folder had two admitted members: mkconv wrote nothing
            continue
            dst = os.path.join(root, "%s.conv.%s" % (s, label), f)
            for g, ks in sorted(gl):
            if len(st) > 1:
            if not os.path.isfile(
            if not st or "([{".index(st.pop()) != ")]}".index(t):
            if row(g, ks, res)[0] == "TWO":
            json.dump(
            known = known_names(text)
            lines, defs = read_defs(text)
            None, A, B, autojunk=False
            open(p, "a", encoding="utf8").write("\n" + "\n\n".join(out) + "\n")
            os.makedirs(dst, exist_ok=True)
            out, idx, n = [], [], 0
            p = mr[k].start() if k < len(mr) else len(s)
            p = os.path.join(dst, "Lib.antt")
            s = s[: mr[k].start()] + ta + s[mr[l - 1].end() :]
            s = s[:p] + ta + " " + s[p:]
            src = os.path.join(root, s, f)
            st.append([None])
            st.append(t)
            st[-1][0] = None
            st[-1][0] = t
            text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
           so that r's spelling stands only outside them. Refused: the places outside suffice for the refusal: a PLAIN failure. Admitted: the refusal needs the places beneath: K3.
        (i, j, k, l)
        )
        )
        ).get_opcodes()
        and (own is None or bool(set(A[i:j] + B[k:l]) & own))
        bool(
        by = collections.defaultdict(list)
        c = collections.Counter()
        elif st[-1][0] is None and t != ".":
        elif t in ")]}":
        elif t in ")]}":
        elif t in ("→", "↦", ";", "=", ","):
        else:
        for f, gl in sorted(by.items()):
        for g, ks in groups(res).items():
        for i, j, k, l in ops
        for t, i, j, k, l in difflib.SequenceMatcher(
        if l > k:
        if not u:
        if t != "equal"
        if t in "([{":
        if t in "([{":
        indent,
        known_names,
        norm,
        out.append(set(x[0] for x in st if x[0]))
        PRELUDE,
        print(
        read_defs,
        res, bad = load(root, s, label)
        shape,
        ta = sa[ma[i].start() : ma[j - 1].end()] if j > i else ""
        TOK as WTOK,
    """(tag, r's signature with a's spelling at the places beneath formal forms). A place counts as beneath only if one of the two spellings there names an OWN binder of the declaration (own; None: any):
    """for each token: the heads of the groups that enclose it"""
    )
    ]
    ]
    a witness is wanted only where a part spells a variable that a step removes; a part over Γ or closed terms alone is no excuse. 'An own binder' is the nearest that a walk over text can come to that."""
    A, B = [m.group(0) for m in ma], [m.group(0) for m in mr]
    for (i, j, k, l), u in sorted(zip(ops, und, strict=False), key=lambda x: -x[0][2]):
    for s in sys.argv[3:] or SETS:
    for t in B:
    for t in TOK.findall(s):
    from .mkconv import (
    from .sets import SETS
    from .verdicts import groups, load, row
    from mkconv import PRELUDE, TOK as WTOK, indent, known_names, norm, read_defs, shape
    from sets import SETS
    from verdicts import groups, load, row
    HA, HB = heads(A), heads(B)
    ma, mr = list(TOK.finditer(sa)), list(TOK.finditer(sr))
    main()
    ops = [
    return not st
    return out
    return tag, s
    root, label = sys.argv[1:3]
    s = sr
    st = []
    st, out = [[None]], []
    tag = "same" if not ops else "all" if all(und) else "mixed" if any(und) else "none"
    und = [
  lawt<N>  the identity function from a's whole type to r's: are the two one type?
  lawy<N>  A HYBRID, where the two signatures differ both beneath a formal V, hcom, box, cap, vin or vproj and outside those forms: r's own text under a new name, with a's spelling put at the places BENEATH those forms,
  lawz<N>  a control on the hybrid: the identity from a's whole type to the hybrid's.
"""mktwo.py ROOT LABEL [SET ...]: THE VERDICT HALF, SORTED. For each group at two verdicts under LABEL, and each refused member r beside the first admitted member a, it appends to the sister set
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
and writes two-index.json beside each text. sorttwo.py reads the reports."""
def balanced(s):
def heads(B):
def hybrid(sa, sr, own=None):
def main():
except ImportError:  # run by its path
FORMAL = set("V hcom box cap vin vproj".split())  # 1.3's list; coe is not on it
if __name__ == "__main__":
import collections
import copy
import difflib
import json
import os
import re
import sys
SET.conv.LABEL (which mkconv.py has just written; one run of antt then serves both halves):
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
TOK = re.compile(r"[()\[\]{},;.]|[^\s()\[\]{},;.]+")
try:
