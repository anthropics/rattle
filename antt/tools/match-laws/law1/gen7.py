





























































                        "(λ _ _. %s)" % canon(places[j])
                        "(λ _ _. %s)" % canon(places[j])
                        else "(λ _. %s)" % canon(places[j])
                        else "(λ _. %s)" % canon(places[j])
                        if places[j] in "DG"
                        if places[j] in "DG"
                    )
                    )
                    count += 1
                    d += t + "\n"
                    else f"{g} m x y t r q = elim q [ ]\n"
                    f"{g} : (x y : {A}) (k n : {nat}) → {rest}\n{g} x y k zero t g = k\n{g} x y k (suc m) t g = suc ({g} _ y _ m (g {y} {i}) g)\n"
                    f"{g} m x y t r sm = sm\n"
                    fid, places, kind, goal, sp, "%s-%s" % (gid, lab), "F" + fid, param
                    if c == e
                    j = int(b[0][1:])
                    j = int(b[0][1:])
                    sp = [lab] + ["-"] * (len(places) - 1) if False else sp + [lab]
                    vals.append(
                    vals.append(
                    vals.append("(λ _. record {})")
                    vals.append("(λ _. record {})")
                "  "
                "(m : ℕ) → ℕ → %s" % ty(k, "m"),
                "a%d" % i,
                "v%d" % i,
                "{%s : %s}" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
                "ℕ" if k in "NSZ" else ty(k, (prevs[j] + suffix) if prevs[j] else None),
                ("A", "C"),
                ("C", "A"),
                ("C", "V"),
                ("K", "V"),
                ("V", "A"),
                ("V", "C"),
                )
                )
                )
                + " ".join("(%s : %s)" % x for x in binders)
                + " : "
                + " → "
                + " → ℕ\n"
                + "".join(f"{g} h {end} t g p = λ i j. zero\n" for end in ends)
                + (
                + a
                + f"{g} h (suc m) {n} t g p = λ i j. h i j ({g} h _ n (g {i}) g p i j)\n"
                + ty_
                assigns.append((m, a + b))
                binders.append(("ap", "ℕ → ⊤"))
                binders.append(("ap", "ℕ → ⊤"))
                binders.append(("ap", "ℕ → ⊤"))
                binders.append(b)
                blanks.append(
                else:
                else:
                f"{g} : (n k : {nat}) (x : {A}) → W ℕ {number % 'n'} → {nat}\n{g} n k x (w1 m zero t) = {g} m k x t\n{g} n k x (w1 m (suc a) t) = suc ({g} (suc m) {k} x (w1 m a t))\n{g} n k x (w2 m a) = k\n"
                f"{g} : (x : {A}) (k : {nat}) → {rest}\n{g} x zero t g = zero\n{g} x (suc zero) t g = zero\n{g} x (suc (suc j)) t g = suc ({g} _ _ (g x {i}) g)\n"
                f"{g} : {over}\n"
                for j, k in enumerate(places)
                g = f"gb2{t}{q}{u}-{L}"
                if b[0] == "ap":
                if b[0] == "ap":
                if not oe:
                if t:
                j = int(b[0][1:])
                j = int(b[0][1:])
                j = int(b[0][1:])
                j = int(b[0][1:])
                m = {j: (a if q % 2 == 0 else b) for q, j in enumerate(oe)}
                names[j],
                over
                p = names[j]
                pt = "ap %s" % last
                pt = "gp (ap %s)" % last
                pt = "gp (record {})"
                pt = "record {}"
                pt = "w , ap %s" % last
                pt = "w , record {}"
                sp = [m.get(j, "-") for j in range(len(places))]
                suffix,
                t = gen_group(
                ty(k, prev),
                vals.append("(%s)" % canon(places[j]))
                vals.append("(%s)" % canon(places[j]))
                vals.append("(λ _. zero)")
                vals.append("(λ _. zero)")
                vals.append("zero")
                vals.append("zero")
                vals.append(one if places[j] == "S" else two)
                vals.append(two)
                wr.append("(%s)" % canon(places[j]))
                wr.append("p" + b[0][1:])
                wr.append(b[0])
            " ".join(
            " ".join(names),
            " ".join(wr),
            "(%s : %s)" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
            "\nzt"
            "\nzt"
            "abbrev "
            "abbrev "
            "{%s%s : %s}"
            "{i%d = p%d}" % (j, j) for j, k in enumerate(places) if k == "N"
            % (
            % (name, " ".join(vals), c1, c1, c0, name)
            % (name, " ".join(vals), c1, c1, c0, name)
            '{"name":"scratch","src":"."}'
            )
            )
            )
            )
            )
            )
            )
            )
            ),
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " ".join("(%s : %s)" % b for b in binders)
            + " (hy : Q %s) (v : " % q
            + " (hy : Q %s) (v : " % q
            + " (v : "
            + " (v : "
            + " (v : "
            + " (v : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : "
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            + " → "
            + " → "
            + " → "
            + " → "
            + " → "
            + " → ℕ\n"
            + " → ℕ\n"
            + " → ℕ\n"
            + " → ℕ\n"
            + " → ℕ\n"
            + ") (hy : Q %s) → Q %s\n" % (q, q)
            + ") → "
            + ") → "
            + ") → "
            + ") → Q %s\n" % q
            + ") → Q %s\n" % q
            + "\n"
            + "\n"
            + "\n"
            + name
            + name
            + name
            + name
            + res
            + res
            + res
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            + ty_
            ]:
            assigns.append(({j: L for j in oe}, L * 1))
            b0,
            b0,
            b1(None),
            b1(None),
            binders.append(("gp", "⊤ → ℕ"))
            binders.append(("n%d" % j, "ℕ"))
            binders.append(("n%d" % j, "ℕ"))
            blanks.append(
            blanks.append(
            c0,
            c0,
            c0,
            c1,
            c1,
            c1,
            c1,
            elif b[0] == "gp":
            elif b[0] == "gp":
            elif b[0] in depv or b[0].startswith("v"):
            elif b[0].startswith("a"):
            elif b[0].startswith("a"):
            elif b[0].startswith("n"):
            elif b[0].startswith("n"):
            elif b[0].startswith("v"):
            elif b[0].startswith("v"):
            else:
            else:
            else:
            else:
            f"{g} : {over} → ℕ\n{g} {at('zero')} = s\n{g} {at('(suc m)')} = suc ({g} {at('m')})\n"
            f"{w} : {over} → W ℕ {number % 'n'} → ℕ\n{w} {order} (w1 m a t) = s\n{w} {order} (w2 m a) = m\n"
            fid,
            fid,
            fid,
            fields.append("{%s : %s}" % (names[j], ty(k, None)))
            fields.append("{%s : ℕ}" % names[j])
            for a, b in [
            for j, k in enumerate(places)
            for j, k in enumerate(places)
            for m, lab in assigns:
            for nm, k in zip(names, places, strict=False)
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            for u, y in enumerate("xy"):
            g = f"gb1{t}{q}-{L}"
            g = f"gh{t}{c}{e}-{L}"
            g = f"gk{t}{q}-{L}"
            g, n = f"gbf{q}{u}-{L}", ["n", "(suc n)"][u]
            gid = "g%s%s%s" % (fid, kind, goal)
            heads.append(
            if b:
            if b[0] == "w":
            if b[0] == "w":
            if b[0].startswith("n"):
            if k in "NS"
            if k in "NS"
            if k in "NS"
            if k in "NSZ":
            if L == "C":
            if L == "C":
            if L == "C":
            keeps.append(
            letters &= set(SP[places[j]])
            lhs,
            lhs,
            lhs,
            lhs,
            name
            name
            name
            name
            name
            name
            name
            name
            name
            name,
            name,
            name,
            name,
            name,
            nm if k in "NSZ" else "(%s)" % canon(k)
            over = f"{g} : (m : ℕ) (x y : {A}) (t r : W {A} m) → Sm (W {A} (suc {m})) {sides[c] % (x, 't')} {sides[e] % ('y', 'r')} → Sm {A} x y\n"
            p = names[j]
            pats,
            prev = "(suc n%d)" % j
            prev = "n%d" % j
            prev = "zero"
            prevs.append(p)
            return "%sD %s %s" % (h, prev, w), None
            return "%sF %s" % (h, w), None
            return "%sG %s %s" % (h, prev, w), None
            return "%sR %s" % (h, w), None
            return "%sU %s" % (h, w), None
            return "%sX %s" % (h, w), None
            return "(v%d.0 , v%d.1)" % (i, i), ("v%d" % i, ty(k, prev))
            return "a%d %s %s" % (i, prev, w), (
            return "record { a = v%d.a ; b = v%d.b }" % (i, i), (
            return "λ x. v%d x" % i, ("v%d" % i, ty(k, prev))
            return None
            return None
            return None
            return None
            return None
            return None
            return None
            return None
            return None
            s += "  %s %s %s = zero\n" % (a, lhs, c0)
            s += "  %s %s (%s r) = suc (%s %s r)\n" % (a, lhs, c1, b, rec_args)
            s += "\n"
            s += (
            t
            t
            t
            t, b = spelled(k, sp[j], prev, j, prev or "w")
            tele,
            terms.append("(%s)" % t if " " in t else t)
            terms.append("(suc n%d)" % j)
            terms.append("n%d" % j)
            terms.append("zero")
        " ".join(fields),
        " → " if fields else "",
        "(%s : %s)" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
        "_" if (b[0].startswith("n") or b[0] in depv) else b[0] for b in binders
        "D": "record {}",
        "D": "Rn %s" % prev,
        "F": "λ _. record {}",
        "F": "ℕ → ⊤",
        "G": "Fin %s → ⊤" % prev,
        "G": "λ _. record {}",
        "R": "record { a = record {} ; b = record {} }",
        "R": "RR",
        "U": "record {}",
        "U": "⊤",
        "X": "(record {} , record {})",
        "X": "⊤ × ⊤",
        # a hypothesis of the context at the last ordinary index, used in the cases
        # H: same telescope, a family of goals
        # spellings: the same letter at every one-element place, and for two places a sample of mixtures
        '{"name":"scratch","src":"."}'
        ("(suc %s)" % names[j])
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ]
        ]
        ]
        a = " ".join(
        assigns = []
        at = lambda n, order=order: order.replace("n", n)
        b = " ".join("{%s : ℕ}" % x for x in ns)
        b0 = "h" + fid
        b0 = "sm"
        b0 = "zero"
        b1 = lambda rec: "h" + fid
        b1 = lambda rec: "sm"
        b1 = lambda rec: "suc (%s)" % rec if rec else "suc zero"
        binders = {"φ": "(φ : 𝔽)", "s": s, "n": f"(n : {nat})"}
        d += "\ndata H%s : %s → Type 0 where\n  h%s : %s → H%s %s\n\n" % (
        d += family(fid, places, target, param)
        d = PRE
        elif k == "S":
        elif k == "Z":
        elif k in "UXFR":
        elif param == "q":
        elif param == "r":
        else (names[j] if k in "NSZUXFR" else "(%s)" % canon(k))
        else:
        F = F + " pp"
        F,
        F,
        fid = fam + target
        fid,
        fo = os.path.join(OUT, fid)
        for a, b in ((name, nb), (nb, name)):
        for b in binders:
        for b in binders:
        for b in binders:
        for c, e in ("11", "22", "12"):
        for j in oe:
        for j, k in enumerate(places)
        for j, k in enumerate(places)
        for j, k in enumerate(places):
        for kind, goal in KINDS:
        for L in sorted(letters):
        for q, i in enumerate(["j", "(suc j)", "zero", "(shut j)"]):
        for q, i in enumerate(["k", "(suc k)", "zero", "m", "(pd k)", "(shut k)"]):
        for q, k in enumerate(["k", "(suc k)", "(shut k)"]):
        for u, ends in enumerate([["zero n"], ["zero n", "(suc m) zero"]]):
        g, w = f"go{q}-{L}", f"gw{q}-{L}"
        h = "kd" if s == "K" else "kb"
        if (k in "NS" and target != "i")
        if goal != "n" or "S" in places:
        if goal != "n":
        if goal != "n":
        if goal != "n":
        if goal != "n":
        if goal != "n":
        if k == "D":
        if k == "F" or k == "G":
        if k == "F":
        if k == "G":
        if k == "N":
        if k == "R":
        if k == "R":
        if k == "U":
        if k == "X":
        if k == "X":
        if k in "DG":
        if k in "NSZ":
        if k in "NSZ":
        if len(oe) >= 2:
        if not last:
        if not last:
        if not last:
        if param == "p":
        inner,
        L = next((x for x in sp if x != "-"), "C")
        last = [
        last = [
        last = [
        last = prev or "w"
        letters = set(SP[places[oe[0]]]) if oe else set("CA")
        m = number % "m"
        names = ["i%d" % j for j in range(len(places))]
        names[j] if k in "NSZUXFR" else "(%s)" % canon(k) for j, k in enumerate(places)
        nat = "ℕ" if L in "ac" else "(N zero)"
        nat = "ℕ" if L in "ac" else "(N zero)"
        nb = name + "x"
        ns = [nm for nm, k in zip(names, places, strict=False) if k in "NSZ"]
        oe = [j for j, k in enumerate(places) if k not in "NSZ"]
        one = "(suc zero)"
        open(os.path.join(fo, "antt-project.json"), "w").write(
        open(os.path.join(fo, "Lib.antt"), "w").write(d)
        os.makedirs(fo, exist_ok=True)
        outer,
        over = " ".join(binders[x] for x in order.split())
        owns.append(
        owns.append(
        p = None
        param = fam[0] if fam[0] in "pqr" else None
        pats = " ".join(
        places = list(fam[1:] if param else fam)
        prevs = []
        prevs.append(p)
        q = last[-1]
        q = last[-1]
        q = last[-1]
        res = "H" + fid + " " + " ".join(terms[1:] if param else terms)
        res = "Sm (%s) v v" % ty_
        res = "ℕ"
        rest = f"Vw {A} {x} {number % 'k'} → ((b : {A}) (a : ℕ) → Vw {A} b {number % 'a'}) → ℕ"
        return " ".join(
        return "a%d %s" % (i, w), ("a%d" % i, "ℕ → (%s)" % ty(k, prev))
        return "v%d" % i, ("v%d" % i, ty(k, prev))
        return canon(k), None
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        return s
        s += "  c0%s : %s → %s %s\n" % (fid, impl(), F, args)
        s += "  c0%s : %s%s%s %s\n" % (fid, b, " → " if b else "", F, a)
        s += "%s %s %s = %s\n" % (name, lhs, c0, b0)
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s %s r) = suc (%s %s r)\n" % (
        s += "%s %s (%s r) = %s\n" % (name, lhs, c1, b1(None))
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        s += "%s %s = elim [ %s ↦ %s | %s r ↦ %s ]\n" % (
        s += "%s %s = elim [ %s ↦ zero | %s (r → h) ↦ suc h ]\n" % (name, lhs, c0, c1)
        s += "%s %s hy %s = hy\n" % (name, lhs, c0)
        s += "%s %s hy (%s r) = hy\n" % (name, lhs, c1)
        s += "%s %s hy v = elim v [ %s ↦ hy | %s r ↦ hy ]\n" % (name, lhs, c0, c1)
        s += "%s %s v = elim v [ %s ↦ %s | %s r ↦ %s ]\n" % (
        s += "%s %s v = elim v [ %s ↦ zero | %s (r → h) ↦ suc h ]\n" % (
        s += "%s %s v hy = elim v [ %s ↦ hy | %s r ↦ hy ]\n" % (name, lhs, c0, c1)
        s += (
        s += (
        s = "mutual\n"
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = (
        s = sig(name, binders, "", "(%s) → ℕ" % ty_ if False else "")
        sides = {"1": f"(w1 {m} %s %s)", "2": f"(w2 {m} %s)%.0s"}
        tele = " → ".join(
        terms = ["(%s)" % pt] + terms
        two = "(suc (suc zero))"
        two = "(suc (suc zero))"
        vals = []
        vals = []
        wr = []
        x = "x" if L in "ab" else eta % (("x",) * eta.count("%"))
    """data declaration. target: g generic index, c canonical own index at one-element places of c0"""
    """for one spelling assignment: binders (in order), the index terms, prev bookkeeping. Every N place is a variable nJ."""
    "(ℕ → ℕ)": "(λ z. %s z)",
    "a": "%s",
    "a": "i = 0 ∨ i = 1",
    "b": "(idn %s)",
    "b": "i = 1 ∨ i = 0",
    "c": "(i = 0 ∧ j = 0) ∨ i = 1 ∨ i = 0",
    "c": "(pd (suc %s))",
    "d": "(first ℕ %s (shut zero))",
    "d": "(j = 1 ∧ i = 1) ∨ (i = 0 ∧ i = 0) ∨ i = 1",
    "D": "CVAKB",
    "F": "CVAKBE",
    "FN",
    "G": "CVAKBE",
    "ND",
    "NDN",
    "NDU",
    "NF",
    "NG",
    "NGN",
    "NNDU",
    "NNG",
    "NNU",
    "NR",
    "NU",
    "NUN",
    "NUZ",
    "NX",
    "pN",
    "pND",
    "pNG",
    "pNU",
    "Pr": "(record { fa = (%s).fa; fb = (%s).fb })",
    "pS",
    "pSU",
    "pU",
    "pUN",
    "pZU",
    "qN",
    "qNG",
    "qNU",
    "qU",
    "qUN",
    "qZU",
    "R": "CVAKBE",
    "RN",
    "rN",
    "rND",
    "rNU",
    "rS",
    "rU",
    "rUN",
    "rZU",
    "SD",
    "SDS",
    "SG",
    "SU",
    "SUS",
    "U",
    "U": "CVAKB",
    "UN",
    "UNG",
    "UNU",
    "UNUN",
    "UNZ",
    "US",
    "USU",
    "UU",
    "UUN",
    "UZ",
    "UZZ",
    "X": "CVAKBE",
    "XN",
    "XNF",
    "ZD",
    "ZDN",
    "ZDU",
    "ZF",
    "ZG",
    "ZGU",
    "ZNU",
    "ZR",
    "ZU",
    "ZUN",
    "ZUZ",
    "ZX",
    "ZZU",
    "ℕ": "(pd (suc %s))",
    "⊤": "(record {})%.0s",
    # c1 : {fields at j} → F j.. → F (suc j..) ...
    # dependent places: the field's own is at prev, target's is at suc prev: use the canonical at target
    # recursive: N places shift by suc; one-element places of dependent type re-bound
    # s: C canonical, V variable, A application of a variable, K definition, B abbreviation, E eta-expansion of a variable, H a half
    # telescope with names
    ("c", "n"),
    ("d", "n"),
    ("d", "q"),
    ("d", "v"),
    ("e", "n"),
    ("f", "n"),
    ("f", "q"),
    ("f", "v"),
    ("h", "n"),
    ("i", "n"),
    ("j", "n"),
    ("k", "n"),
    ("l", "n"),
    ("l", "q"),
    ("l", "v"),
    ("m", "n"),
    ("w", "n"),
    ("x", "n"),
    )
    )
    )
    )
    )
    )
    args = " ".join(names)
    binders = [("w", "ℕ")]
    binders, terms = sigargs(places, sp, fid, param)
    bs = " ".join("(%s : %s)" % b for b in binders)
    c0 = "c0" + fid
    c1 = "c1" + fid
    def impl(suffix=""):
    depv = {"v%d" % j for j, k in enumerate(places) if k in "DG"}
    elif goal == "q":
    elif goal == "v":
    else:
    F = "F" + fid
    F0 = F
    fields = []
    fo = os.path.join(OUT, name)
    for j, k in enumerate(places):
    for j, k in enumerate(places):
    for j, k in enumerate(places):
    for L, number in NUMBER.items():
    for L, number in NUMBER.items():
    for q, i in enumerate(["m", "(suc m)", "(p m i)", "(p m j)", "(pd (p m i))"]):
    for q, order in enumerate(["φ s n", "φ n s", "n φ s"]):
    for target in "gci":
    if goal == "n":
    if kind == "c":
    if kind == "d":
    if kind == "e":
    if kind == "f":
    if kind == "h":
    if kind == "i":
    if kind == "j":
    if kind == "k":
    if kind == "l":
    if kind == "m":
    if kind == "w":
    if kind == "x":
    if param:
    if param:
    if s == "A":
    if s == "C":
    if s == "E":
    if s == "V":
    if s in "KB":
    if target in "gi":
    inner = " ".join(
    lhs = " ".join(b[0] for b in binders)
    n = len(places)
    name = gname
    names = ["i%d" % j for j in range(n)]
    nat, number = "ℕ" if L in "ac" else "(N zero)", NUMBER[L]
    open(os.path.join(fo, "antt-project.json"), "w").write(
    open(os.path.join(fo, "Lib.antt"), "w").write(MORE + "\n".join(groups))
    os.makedirs(fo, exist_ok=True)
    outer = " ".join(
    over = f"(h : (i j : 𝕀) → ([ {face} ] → ℕ) → ℕ) (k n : ℕ) → W ℕ k → ((a : ℕ) → W ℕ a) → Up → (i j : 𝕀) → ℕ [ ]"
    p = None
    pd = " (pp : %s)" % PT[param] if param else ""
    prev = None
    prevs = []
    raise KeyError
    rec_args = " ".join(
    return "%s : %s → %s%s\n" % (name, bs, extra, res)
    return binders, terms
    return len(groups)
    return s
    return {
    return {
    s += "  c1%s : %s%s%s %s → %s %s\n" % (
    s = "data %s%s : %s → Type 0 where\n" % (F0, pd, tele)
    s = f"(s : ℕ [ {face} ↦ zero ])"
    tele = " → ".join(
    terms = []
    ty_ = F + " " + " ".join(terms)
    }[k]
    }[k]
  a : ⊤
  b : ⊤
  c : ⊤
  fa : ℕ
  fb : ℕ
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  qq : (n : ℕ) → Q n
  sm : Sm A a a
  sm : Sm A a a
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  v : (a : A) (m : ℕ) → Vw A a m
  w1 : (m : ℕ) → A → W A m → W A (suc m)
  w2 : (m : ℕ) → A → W A (suc m)
  zero : ℕ
  zero : ℕ
"""
"""
# ---- three more folders: blanks of recursive calls (11.2a), equations between constructors of an indexed family (7.3), calls that keep a place (11.3) ----
# a call under a face that an argument's type spells in several ways: it is read once in each branch, in the order of the spelling
# a cofibration among the function's own arguments, which a later argument's type spells in several ways
# a number, and a term of each type, at several spellings
# Copyright 2026 Anthropic PBC
# gen7.py OUTDIR: groups of spellings over mixed index places, dependent one-element indices, parameters, goals naming the index, mutual pairs.
# place kinds. 'N' ordinary. others one element. prev = the term of the nearest earlier N place, for D and G.
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
]
]
abbrev first : (A : Type 0) → A → ℕ → A
abbrev idn : ℕ → ℕ
abbrev kbD : (n : ℕ) → ℕ → Rn n
abbrev kbF : ℕ → ℕ → ⊤
abbrev kbG : (n : ℕ) → ℕ → Fin n → ⊤
abbrev kbR : ℕ → RR
abbrev kbU : ℕ → ⊤
abbrev kbX : ℕ → ⊤ × ⊤
abbrev N : ℕ → Type 0
abbrev pd : ℕ → ℕ
abbrev Up : Type 0
blanks, heads = [], []
BOTH_ENDS = {
count += more("blanks", blanks) + more("heads", heads) + more("keeps", keeps)
count += more("owns", owns)
count = 0
data Fin : ℕ → Type 0 where
data Q : ℕ → Type 0 where
data Sm (A : Type 0) (a : A) : A → Type 0 where
data Sm (A : Type 0) (a : A) : A → Type 0 where
data Vw (A : Type 0) : A → ℕ → Type 0 where
data W (A : Type 0) : ℕ → Type 0 where
def canon(k):
def family(fid, places, target, param=None):
def gen_group(fid, places, kind, goal, sp, gname, F, param=None):
def more(name, groups):
def sig(name, binders, extra, res):
def sigargs(places, sp, fid, param=None):
def spelled(k, s, prev, i, w):
def ty(k, prev):
DEP = {}
ETA = {
FAMS = [
first A a n = a
for fam in FAMS:
for L, face in BOTH_ENDS.items():
for L, face in zip("abcd", ["φ", "φ ∧ φ", "φ ∨ φ", "φ ∧ (φ ∨ φ)"], strict=True):
for t, (A, eta) in enumerate(ETA.items()):
for t, A in enumerate(ETA):
idn n = n
import os
import random
import sys
kbD n m = record {}
kbF n x = record {}
kbG n m x = record {}
kbR n = record { a = record {} ; b = record {} }
kbU n = record {}
kbX n = (record {} , record {})
kdD : (n : ℕ) → ℕ → Rn n
kdD n m = record {}
kdF : ℕ → ℕ → ⊤
kdF n x = record {}
kdG : (n : ℕ) → ℕ → Fin n → ⊤
kdG n m x = record {}
kdR : ℕ → RR
kdR n = record { a = record {} ; b = record {} }
kdU : ℕ → ⊤
kdU n = record {}
kdX : ℕ → ⊤ × ⊤
kdX n = (record {} , record {})
keeps = []
KINDS = [
MORE = """data ℕ : Type 0 where
N n = ℕ
NUMBER = {
OUT = sys.argv[1]
owns = []
pd (suc n) = n
pd zero = zero
PRE = r"""data ℕ : Type 0 where
print("folders", len(FAMS) * 2 + 4, "declarations", count)
PT = {"p": "⊤", "q": "ℕ × ⊤", "r": "ℕ"}
random.seed(719)
record CR : Type 0 where
record Pr : Type 0 where
record Rn (n : ℕ) : Type 0 where
record RR : Type 0 where
record ⊤ : Type 0 where
record ⊤ : Type 0 where
shut : ℕ → ℕ
shut n = n
SP = {
Up = (a : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ suc a ]
}
}
}
}
