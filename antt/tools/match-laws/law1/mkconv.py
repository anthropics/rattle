


























































                        break
                        break
                        d.unf += w[1:]
                        k += 1
                        n += 1
                    " ".join([mk] + ["{%s}" % l for l in dk.levels]),
                    "c1": x1["c"],
                    "ck": xk["c"],
                    "e": en,
                    "first": ms[0],
                    "g": g,
                    "h1": x1["h"],
                    "hk": xk["h"],
                    "k": mk,
                    "kind": kind(d1, lines),
                    "ownsame": [(n, i) for n, t, i in sh1[1][sh1[4] :]]
                    "q": qn,
                    "regime": sorted(set(sh1[0] + d1.unf))
                    "s": sn,
                    "sameb": same_binders(sh1, shk) and sh1[4] == shk[4],
                    "size": sum(len(l) for l in lines[d1.first : d1.last])
                    "text": x1["norm"] == xk["norm"],
                    "textb": x1["normb"] == xk["normb"] or bool(ren),
                    + sum(len(l) for l in lines[dk.first : dk.last]),
                    == [(n, i) for n, t, i in shk[1][shk[4] :]],
                    == sorted(set(shk[0] + dk.unf)),
                    [],
                    copies.append(new[o.name])
                    d.last -= 1
                    elif w[0] != d.name:
                    for n, t in ctx
                    for n, t, i in shk[1]
                    for w in tokens(t)
                    if (n not in names1 and n in t1) or (n not in namesk and n in tk)
                    if n >= b or indent(lines[n]) != ind:
                    if n not in seen and n not in ren
                    if w[0] == "unfolding":
                    k = n + 1
                    lv,
                    n
                    n = k
                    new[o.name] = "%sp%d" % (hn, len(new))
                    out.append("B:" + t)
                    partners.append(o.name)
                    pre,
                    qn,
                    sh1[3],
                    unf,
                    w
                    w = lines[n].split()
                    while k < b and (not lines[k].strip() or indent(lines[k]) > ind):
                    while n < b and not lines[n].strip():
                    why = "a binder hides a name of the other member"
                    x.strip() for x in [head[m.end() :]] + lines[i + 1 : j]
                "c": cn,
                "h": hn,
                "LawId (%s) (%s) (%s)" % (sh[2], a, b),
                "lawrefl",
                "norm": norm(d, sh, lines, known, partners),
                "normb": norm(d, sh, lines, known, partners, True),
                "partners": partners,
                # the binders of both; the first's stand first and win a name both have
                # the clauses of a definition stand at its own indentation under its signature
                (sh[4], tuple((n, i) for n, t, i in sh[1])) if sh else ("?", m), []
                )
                )
                ).strip()
                ]
                by[g.split("/")[0]][g] = adm
                cn,
                continue
                ctx += [(n, t) for n, t, i in shk[1] if n not in seen and n not in ren]
                ctx = [(n, t) for n, t, i in sh1[1]]
                d = Def()
                d.first = i
                d.ind = ind
                d.last = k
                d.levels = (m.group(3) or "").strip().strip("{}").split()
                d.levels,
                d.mods = mods
                d.mut = mut
                d.name = m.group(2)
                d.sig = " ".join(
                d.unf = []
                defs.setdefault(d.name, d)
                hid = [
                if hid:
                if keep and not left:
                if o.mut == d.mut and o.name != name:
                j = k
                k = j
                left = False
                names1 = set(seen)
                namesk = set(n for n, t, i in shk[1])
                notasked.append({"g": g, "first": ms[0], "k": mk, "why": why})
                os.path.join(root, s, folder), os.path.join(O, folder), names, res, stat
                out.append("=")
                out.append("P%d" % partners.index(t))
                out.append("SELF")
                out.append(num.setdefault(t, "v%d" % len(num)))
                out.append(t)
                own,
                pre,
                question(
                ren = aligned(sh1, shk) or {}
                return j
                return None
                seen = {n: t for n, t, i in sh1[1]}
                seen[key] += 1
                stat["notasked"] += 1
                t1 = tokens(sh1[2]) | set(w for n, t, i in sh1[1] for w in tokens(t))
                tk = set(
                unf,
                while k < b:
                while not lines[d.last - 1].strip():
                {
                }
            "%-6s folders %3d groups with two admitted %5d pairs written %6d not asked %5d"
            # fk's arguments are the binders that it has, by name, so they stand in ctx
            % (s, len(by), stat["ge2"], stat["pairs"], stat["notasked"])
            )
            )
            )
            )
            ).append(m)  # a module parameter is Γ's, an own binder is not: two classes
            a, b = app(d1, sh1), app(dk, shk, None, ren)
            adm = [k.split("/")[-1] for k in ks if res[k][0] == "admitted"]
            and (j + 1 == len(inner) or inner[j + 1] == " ")
            and (j == 0 or inner[j - 1] == " ")
            and d == 0
            break
            break
            break
            break
            break
            break
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            c == ":"
            cls.setdefault(
            continue
            continue
            d += 1
            d -= 1
            d = defs.get(m)
            d,
            dk, shk, whyk, xk = prep(mk)
            e = " ".join("(%s : %s)" % x for x in ctx) + " → " + ty if ctx else ty
            elif t == d.name:
            elif t in ctx:
            elif t in known or not re.match(r"[^\W\d]", t):
            elif t in partners:
            else:
            en, sn, qn = "lawe%d" % p, "laws%d" % p, "lawq%d" % p
            for o in defs.values():
            i += 1
            i += 1
            i = k + 1
            ids["p"] += 1
            if key:
            if len(adm) >= 2:
            if m:
            if not names or any(re.search(r"[()\[\]{}]", n) for n in names):
            if not st:
            if t == "\0":
            if why is None:
            if why:
            j += 1
            k += 1
            key = d.mut if d is not None else None
            l = l.replace(" = ", " \0 ", 1)
            left = True
            lv = list(dict.fromkeys(d1.levels + dk.levels))
            m = SIG.match(head)
            members[name] = (d, None, why, None)
            members[name] = (None, None, "no such signature in the text", None)
            names = inner[:j].split()
            None,
            one_folder(
            out.append(
            out.append(question(en, lv, pre, ctx, unf, ty, "lawrefl"))
            out.append(question(sn, lv, pre, [], pre, "(%s) → (%s)" % (e, e), "λ x. x"))
            out[seen[key] if key else 0].append(m)
            p = ids["p"]
            pairs.append(
            plan += [(g, v[0], mk) for mk in v[1:]]
            pre = list(dict.fromkeys(sh1[0] + shk[0] + d1.unf + dk.unf))
            question(
            r"^\s*(?:(?:abbrev|unfoldable|pub)\s+)*(\S+)(?:\s*\{[^}]*\})?\s*:(?=\s|$)",
            re.M,
            read_items(lines, i + 1, j, c, mods + [l], mut, defs)
            read_items(lines, i + 1, j, c, mods, (i, j), defs)
            ren = {}
            return members[name]
            return members[name]
            return members[name]
            return names, inner[j + 1 :].strip()
            return None
            return None, "a module header not read"
            return None, "a module with level parameters"
            return None, "a named module"
            sh = prep(m)[1]
            sh,
            st.append(OPEN[c])
            st.pop()
            stat["pairs"] += 1
            t = re.sub(TOK % re.escape(o), "\0" + n, t)
            text,
            ty = "LawId (%s) (%s) (%s)" % (sh1[2], a, b)
            unf = [ms[0], mk] + d1.unf + dk.unf + x1["partners"] + xk["partners"]
            why = why1 or whyk
            {
            },
        """name's copy and control, once; returns its Def, shape, or None and a reason."""
        """The members at each place of their mutual blocks: a member that stands in no block has place 0."""
        "".join(("{%s : %s} → " if i else "(%s : %s) → ") % (n, t) for n, t, i in ctx)
        "mutual"
        # group's first alone, so where that was a lean spelling the pairs among the others, true LETTER pairs, were never asked.
        # Members are first put into CLASSES OF THE SAME BINDERS (names, and which are implicit), in order of appearance. Each member meets the first
        # OF ITS CLASS (such a pair can be to the letter of the law); then each class's first meets the group's first (their binders differ: OPEN). Still n-1 pairs a group. Before, every member met the
        )
        )
        )
        )
        ):
        + s
        a = rename.get(n, n)
        a, b = app(d, sh), app(d, sh, hn)
        any(word(d.name, c) for c in clauses)
        body = re.sub(TOK % re.escape(old), nw, body)
        bs, tail = binders(t + " → X")
        by = collections.defaultdict(dict)
        c = s[j]
        cls = collections.OrderedDict()
        cn, hn = "lawc%d" % m, "lawh%d" % m
        ctx + bs,
        ctx += bs
        d = defs.get(name)
        d1, sh1, why1, x1 = prep(m1)
        elif (
        elif c in ")}]":
        elif head.startswith(("module ", "mod _")):
        elif st and c == st[-1]:
        else "clauses"
        else "local elim"
        else "tail elim"
        else:
        ensure_ascii=False,
        for folder, names in sorted(by.items()):
        for g, ks in sorted(G.items()):
        for m in ms:
        for m in ms:
        for o, n in ren.items():
        for t in re.findall(r"[()\[\]{},;.]|[^\s()\[\]{},;.]+", l):
        for v in cls.values():
        G = groups(res)
        head = l[ind:]
        heads = [v[0] for v in cls.values()]
        i = j
        i = j + 1
        ids["m"] += 1
        if "_" in names or any(n in [b[0] for b in out] for n in names):
        if c in OPEN:
        if c in OPEN:
        if d is None:
        if d.mut
        if d.mut:
        if head.startswith("mutual"):
        if i >= len(s) or s[i] not in "({":
        if indent(l) == d.ind and l.split()[0] == d.name:
        if j < 0:
        if name in members:
        if not (rest.startswith("→") or rest.startswith("(") or rest.startswith("{")):
        if not l.strip() or indent(l) != ind:
        if not l.strip() or l.strip().startswith("unfolding"):
        if re.search(r"(= *|\b)elim \S", body)
        if re.search(r"= *elim \[", body)
        if s[k : k + 1] == "→":
        if sc is None:
        if sh is None:
        if t is None or t[-5:] != "where":
        if t.replace("\0", "") != f[1] or f[2] != k[2]:
        if t.startswith("{") and split_colon(t[1 : close_of(t, 0)]) is None:
        if tail != "X":
        if True:
        if ty == "𝕀" and rest.startswith("→") and re.search(r"\[[^\]]*\]\s*$", rest):
        j = close_of(s, i)
        j = i + 1
        k = i
        l = lines[i]
        len(ctx),
        m = ids["m"]
        m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
        members[name] = (
        ms = [m1]
        names, ty = sc
        new = {name: hn}
        O = os.path.join(root, "%s.conv.%s" % (s, label))
        o.write(text.rstrip("\n") + "\n\n" + "\n\n".join(out) + "\n")
        open(os.path.join(dst, "law-index.json"), "w"),
        or re.search(r"\(\S+ → \S+\)", body) is not None
        os.makedirs(O, exist_ok=True)
        out += [(n, ty, s[i] == "{") for n in names]
        out.append(
        out.append("unfolding " + " ".join(dict.fromkeys(unf)))
        out.append(copy_text(lines, d, new))
        own = [(n, t) for n, t, i in sh[1]]
        partners, copies = [], []
        parts.append("{%s = %s}" % (n, a) if imp else a)
        plan += [(g, heads[0], h) for h in heads[1:]]
        pre += m.group(1).split()
        pre = list(dict.fromkeys(sh[0] + d.unf))
        pre,
        print(
        re.findall(
        res, bad = load(root, s, label)
        rest = s[j + 1 :].lstrip(" ")
        return [v for k, v in sorted(out.items())]
        return members[name]
        return None
        return None, "a binder hides a module parameter"
        s = s[m.end() :]
        sc = split_colon(s[i + 1 : j])
        seen, out = collections.Counter(), collections.defaultdict(list)
        sh, why = shape(d)
        shutil.rmtree(O, ignore_errors=True)
        stat = collections.Counter()
        stat["ge2"] += 1
        t = h.strip()
        t = k[1]
        t = t[:-5].strip()
        t = t[t.index(" _") + 2 :] if " _" in t else None
        tail = tail[1:].strip()
        tail,
        todo += [(g, p) for p in places(ms) if len(p) >= 2]
        unf = [name, hn] + d.unf + partners + copies
        while i < len(s) and s[i] == " ":
        while j < b and (not lines[j].strip() or indent(lines[j]) > ind):
        while k < len(s) and s[k] == " ":
        whole,
        {"pairs": pairs, "notasked": notasked},
    """'n z : ℕ' gives (['n', 'z'], 'ℕ'); None if no colon stands at depth 0 or the left side is not names."""
    """A member's clauses with its own name, its partners, its binders and the names of its variables taken out: two members with the same result have one text.
    """A member's shape: pre (unfold names), ctx [(name, type, implicit)], tail, levels; None and a reason if it cannot be asked."""
    """Leading named binders of a type: ([(name, type, implicit)], tail). Stops before a Σ, a line type, or '_'."""
    """src text to dst with the questions. names: the folder's groups {g: [member, ...]}, all admitted in order."""
    """The index of the bracket that closes the one at s[i], or -1."""
    """The same number of binders, implicit at the same places: without this lawq proves nothing, since an implicit binder is filled in by itself."""
    """The text of a copy of d, named new[...] (a mutual block is copied whole): headers of its modules, then its lines."""
    """Two members whose binders differ in name alone ('(f : ℕ)' and '(g : ℕ)') mean the same variables: {k's name: first's name}, or None."""
    )
    )
    )
    )
    )
    ), None  # the fifth: how many of the binders are module parameters (Γ)
    a, b = d.mut if d.mut else (d.first, d.last)
    b1, bk = sh1[1], shk[1]
    body = "\n".join(lines[a:b]).rstrip()
    body = "\n".join(lines[d.first + 1 : d.last])
    bs, tail = binders(s)
    c = " ".join("(%s : %s)" % (n, t) for n, t in ctx)
    clauses = [l.split("=", 1)[1] for l in lines[d.first + 1 : d.last] if "=" in l]
    ctx = []
    ctx = set(b[0] for b in sh[1])
    d = 0
    def places(ms):
    def prep(name):
    defs = {}
    for f, k in zip(b1, bk, strict=False):
    for g, m1, mk in plan:
    for g, ms in names.items():
    for g, ms in todo:
    for h in d.mods:
    for j in range(i, len(s)):
    for j, c in enumerate(inner):
    for l in lines[d.first + 1 : d.last]:
    for n, t, imp in sh[1]:
    for old, nw in new.items():
    for s in sys.argv[3:] or SETS:
    from .sets import SETS
    from .verdicts import groups, load
    from sets import SETS
    from verdicts import groups, load
    head = (
    i = a
    ids = collections.Counter()
    if len(b1) != len(bk) or [b[0] for b in b1] == [b[0] for b in bk]:
    if own & set(b[0] for b in bs):
    if tail.startswith("→"):
    if unf:
    json.dump(
    k = set(
    keep: a binder's name is taken out of a clause's HEAD alone and stays in its body, so that 'g n m = n' and 'g n m = m' are two texts: asked of pairs with the same binders."""
    known = known_names(text)
    left = False
    lines = text.split("\n")
    lines, defs = read_defs(text)
    lv = " {%s}" % " ".join(levels) if levels else ""
    m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
    main()
    os.makedirs(dst, exist_ok=True)
    out = [signature(name, levels, pre, ctx, ty)]
    out, i = [], 0
    out, num = [], {}
    out.append(lhs(name, ctx) + " = " + rhs)
    own = set(b[0] for b in ctx)
    p = "unfold %s in " % " ".join(pre) if pre else ""
    pairs, notasked, out, members = [], [], [PRELUDE.strip("\n")], {}
    parts += ["{%s}" % l for l in d.levels]
    parts = [name or d.name]
    pass
    plan = []
    pre = []
    r"^((?:(?:abbrev|unfoldable|pub)\s+)*)(\S+)(\s*\{[^}]*\})?\s*:(?=\s|$)"
    read_items(lines, 0, len(lines), 0, [], None, defs)
    rec = (
    ren = {k[0]: f[0] for f, k in zip(b1, bk, strict=False)}
    rename = rename or {}
    return " ".join([name] + [n for n, t in ctx])
    return " ".join(out)
    return " ".join(parts)
    return "%s%s : %s%s%s" % (name, lv, p, c + " → " if c else "", body)
    return "\n".join(d.mods + [body])
    return "\n".join(out)
    return (
    return -1
    return [b[2] for b in sh1[1]] == [b[2] for b in shk[1]]
    return head + (" rec" if rec else "")
    return k | set(re.findall(r"^\s*(?:data|record)\s+(\S+)", text, re.M))
    return len(l) - len(l.lstrip(" "))
    return lines, defs
    return None
    return out, tail
    return re.search(TOK % re.escape(w), s) is not None
    return ren
    return set(re.split(r"[\s()\[\]{},;.]+", s))
    root, label = sys.argv[1:3]
    s = d.sig
    shutil.copy(os.path.join(src, "antt-project.json"), dst)
    st = []
    tail = s[i:].strip()
    text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
    todo = []
    while i < b:
    while m:
    while True:
    whole = (
    with open(os.path.join(dst, "Lib.antt"), "w", encoding="utf8") as o:
  lawc<M>: for each member, LawId against a renamed copy of its own text (lawh<M>)                        can the question be put at all?
  lawe<N>: under the binders of both members, LawId T (f1 args) (fk args) by lawrefl, 'unfolding f1 fk'   the question
  lawq<N>: fk, unapplied, at the whole type of the first                                                 do the types convert as they stand?
  lawrefl : LawId A a a
  laws<N>: the question's type, as a function from itself to itself                                       is the question well typed?
"""
"""
"""mkconv.py ROOT LABEL [SET ...]: writes, from a set and a label's verdicts, a sister set SET.conv.LABEL.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
'unfolding' asks for the clauses of an abstract definition in the question alone, so no member's text is touched. (The earlier
)
A mutual block's functions are not spellings of one another, whatever their names: a member is compared with the first member at its own place in
class Def:
data LawId {ℓ} (A : Type ℓ) (a : A) : A → Type ℓ where
def aligned(sh1, shk):
def app(d, sh, name=None, rename=None):
def binders(s):
def close_of(s, i):
def copy_text(lines, d, new):
def indent(l):
def kind(d, lines):
def known_names(text):
def lhs(name, ctx):
def main():
def norm(d, sh, lines, known, partners, keep=False):
def one_folder(src, dst, names, res, stat):
def question(name, levels, pre, ctx, unf, ty, rhs):
def read_defs(text):
def read_items(lines, a, b, ind, mods, mut, defs):
def same_binders(sh1, shk):
def shape(d):
def signature(name, levels, pre, ctx, body):
def split_colon(inner):
def tokens(s):
def word(w, s):
Each folder of the sister set is the set's text, unchanged, and after it, for each group with two or more members admitted
except ImportError:  # run by its path
if __name__ == "__main__":
import collections
import json
import os
import re
import shutil
import sys
its block, so partners never meet. law-index.json says of each pair whether the two texts are the same up to the names of variables ('text') and
OPEN = {"(": ")", "{": "}", "[": "]"}
PRELUDE = """
Prints one line a set: folders, groups with two admitted, pairs written, pairs not asked.
reviewer marked both sides 'abbrev'. 'abbrev' works on a recursive function but is refused in a 'mutual' block; 'unfolding'
SIG = re.compile(
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
TOK = r"(?<![^\s()\[\]{},;.])%s(?![^\s()\[\]{},;.])"
try:
under LABEL, the questions of Law 1's second half. Compare each admitted member with the first admitted one (n-1 pairs):
whether they were read with the same definitions unfolded ('regime').
works in both.) law-index.json holds every pair, its lines, the kind of match, and the pairs NOT ASKED with their reasons.
