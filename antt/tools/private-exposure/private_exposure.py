


















































                        f"private_exposure.py: {path}:{i + 1}: a '{head[0]}' header with no 'where' before the next declaration"
                    "arg": counts["arg"],
                    "atom": counts["atom"],
                    "head": counts["head"],
                    "line": pline,
                    "member",
                    "own_type_head": head,
                    "private": pname,
                    "public_sigs": [q for _, q in sorted(sigs)],
                    "record_typed": is_record_typed(head),
                    (qline, qname if qkind != "module" else "mod _ :" + str(qline))
                    )
                    break
                    break
                    break
                    break  # no 'where': an abstract header (or a layout this tool does not know)
                    break  # the defining clause
                    collect_ops(nxt, ops)
                    continue
                    continue
                    continue  # a comment-only or blank line inside the telescope
                    counts[classify(toks, k, pname, ops)] += 1
                    f"{r['head']}\t{r['arg']}\t{r['atom']}\t{' '.join(r['public_sigs'])}\n"
                    f"{rel}\t{r['line']}\t{r['private']}\t{r['own_type_head']}\t{r['record_typed']}\t{len(r['public_sigs'])}\t"
                    head == name or head == first_part or ns.startswith(name)
                    hit = True
                    j += 1
                    len(lines[j + 1]) - len(lines[j + 1].lstrip()) <= indent
                    member_of[1] or (member_of[2] == "record" and private),
                    or (DECL_RE.match(nxt) and nxt != "where")
                    ps[-1]
                    raise SystemExit(
                    return False
                    return True
                    tele += " " + nxt
                " [law record: " + r["own_type_head"] + "]" if r["record_typed"] else ""
                ""
                "module\tline\tprivate\town_type_head\tlaw_record_typed\tpublic_signatures\tapplied\tpassed\talone\tpublic_names\n"
                ("_", True, tele, i + 1, "module", indent)
                (m.group(4), unmarked(m.group(2)), tele, i + 1, m.group(3), indent)
                (m.group(5) or ""),
                )
                )
                )
                )  # last part of a postfix or closed operator: an operand ends with it
                ):
                ):
                collect_ops(ns, ops)
                collect_ops(nxt, ops)
                continue
                continue  # scope runs forward; a re-binding section's parameter is not this name
                decls.append((name, private, sig, i + 1, kind, indent))
                depth -= 1
                else " — modules with a law-record-typed one only (--all: every module with any exposure)"
                f"  {len(r['public_sigs']):>4}  {rel}:{r['line']}  {r['private']}{flag}"
                f"fixtures/Exposing.antt: with its sections written '{word}' the findings differ"
                f"{rel:{w}} {n_priv:>7} {len(rows):>7} {rec:>7} {str(n_aff) + '/' + str(n_pub):>11} "
                f"{sum(r['head'] for r in rows):>7} {sum(r['arg'] for r in rows):>6} {sum(r['atom'] for r in rows):>5}"
                fh.write(
                head = ns.split()[0]
                if "=" in ns and (
                if DECL_RE.match(ns) or DATA_RE.match(ns):
                if DECL_RE.match(nxt) or DATA_RE.match(nxt):
                if len(nxt) - len(nxt.lstrip()) <= indent:
                if len(seq) >= len(parts) - 1:
                if mentions(toks, k, pname, parts, ops):
                if not f.endswith(".antt"):
                if not ns:
                if not nxt.strip():
                if not nxt:
                if nxt and (
                if nxt:
                if show_all
                if t == parts[-1] and seq == parts[1:]:
                j += 1
                j += 1
                j += 1
                k += 1
                k += 1
                k += 1
                k += 1
                k += 2
                k += 2
                kind, private = (
                lambda d, indent=indent: d[5] > indent, decls[n + 1 :]
                lines
                m.group(3).split(),
                n_priv, n_pub, n_aff, rows = audit_file(path)
                ns = uncomment(nxt).strip()
                nxt = lines[j]
                nxt = uncomment(lines[j + 1]).strip()
                nxt = uncomment(lines[j + 1]).strip()
                offenders += [(rel, r) for r in rows]
                path = os.path.join(dirpath, f)
                per_module.append((rel, n_priv, n_pub, n_aff, rows))
                quiet = True
                rel = os.path.relpath(path)
                roots.append(a)
                self.closing.add(
                seq.append(t)
                show_all = True
                sig += " " + ns
                sigs.add(
                strict = True
                tele += " " + nxt
                top = int(args[k + 1])
                tsv = args[k + 1]
                unmarked(m.group(2)),
                {
                }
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
            )  # (whether it is private is settled at the end)
            ):  # the header may run over several lines, 'where' last
            + (
            __doc__
            a = args[k]
            affected |= sigs
            and (nxt not in ops.parts or nxt in ops.starts)
            and nxt not in CLOSERS
            assert audit_file(respelled.name) == found, (
            collections.defaultdict(list),
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            decls.append(
            decls.append(
            decls[n] = (name, all(d[1] for d in inside), sig, line_no, kind, indent)
            depth += 1
            depth += 1
            depth -= 1
            elif a == "--all":
            elif a == "--quiet":
            elif a == "--strict":
            elif a == "--tsv":
            else f"private_exposure.py: not a directory: {', '.join(missing)}",
            else:
            end = next((d[3] for d in publics[n + 1 :] if d[5] <= qind), 10**9)
            f"private_exposure.py: {a} needs a value ({'a number' if a == '--top' else 'a file'})",
            f"{'module':{w}} {'private':>7} {'exposed':>7} {'law-rec':>7} {'signatures':>11} {'applied':>7} {'passed':>6} {'alone':>5}"
            fh.write(
            file=sys.stderr,
            file=sys.stderr,
            first_part = name_parts(name)[0]
            flag = (
            for f in self.families.values()
            for f in sorted(files):
            for k in range(len(toks)):
            for n, ps in f
            for name in names:
            for rel, r in offenders:
            head = result_head(psig, pkind) if pkind == "decl" else pkind
            hit = False
            i += 1
            i += 1
            i += 1
            i += 1
            i += 1
            i = j
            i = j + 1
            i = j + 1
            if a == "--top":
            if depth and t in fam_closers:
            if hit:
            if member_of and indent > member_of[0]:
            if not depth:
            if not n.endswith("◌"):
            if not n.startswith("◌")
            if not roots
            if qline < pline or any(a <= qline < b for a, b in shadows):
            inside = itertools.takewhile(
            j = i + 1
            kind = "decl"
            last = n
            LEGEND
            len(r["public_sigs"]),
            member_of = (indent, unmarked(m.group(2)), m.group(3))
            member_of = None
            name = names[0]
            names, private, sig = (
            nxt is not None
            ops.add(op)
            or (tok in self.parts and tok not in self.closing)
            or tok in OPENERS
            or tok.endswith(".")
            print(
            print(
            ps = name_parts(n)
            ps[0]
            r"((unfoldable|abbrev)\s+)*mutual\s*$", stripped
            r"\bwhere\s*$", stripped
            r"infix[lr]?\s+\d", stripped
            r["arg"],
            r["atom"],
            r["head"],
            r["record_typed"],
            ranges.append((qline, end))
            rec = sum(r["record_typed"] for r in rows)
            respelled.flush()
            respelled.write(re.sub(SECTION, word, text))
            return "head"
            return False
            return False
            rows.append(
            SECTION, stripped
            self.families[ps[0]].append((n, ps))
            self.parts.update(ps)
            set(),
            set(),
            tele = re.sub(r"\bwhere\s*$", "", tele)
            tele = re.sub(r"\bwhere\s*$", "", tele[head.end() :].lstrip())
            tele, j = stripped, i
            tele, j = text[m.end() :], i
            tok is None
            toks = tokens(qsig)
            where_stack.append(indent + 1)
            where_stack.append(indent)
            where_stack.pop()
            while j < len(lines):  # continuation lines of the signature
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(lines):
           (`𝔅.base`), or is an operator's underscore form used as a value;
        """Can an operand END with this token?"""
        """Does a new operand START after this token?"""
        "", s
        "Car": (0, 0, 5, False, 4),
        "pinned": (2, 0, 0, False, 2),
        "pinned-prop": (0, 2, 0, False, 1),
        "Tag": (0, 1, 1, False, 1),
        "tagged": (2, 0, 0, False, 1),
        "two": (1, 0, 0, False, 1),
        "◌⊖◌": (2, 0, 0, False, 2),
        "◌⊙◌": (1, 1, 0, False, 2),
        "⟪◌⟫◌": (1, 0, 0, False, 1),
        "｛◌،◌｝": (1, 0, 0, False, 1),
        "｛◌｝": (1, 0, 0, False, 1),
        "𝓟": (0, 1, 0, True, 1),
        )
        )
        )
        )
        )
        )
        )
        ):
        ):  # (`pub` stands on each member, never on the block)
        ):  # a clause ending in `where`: its block's members (indented past it) are local
        ):  # a fixity line (its names were collected above)
        ):  # a section header: its telescope, up to 'where', is a signature
        collect_ops(stripped, ops)
        d[0]: d for d in decls if d[1] and d[4] != "module"
        elif t == "→" and depth == 0:
        elif t in ")}]":
        elif t in fam_parts:
        else [m for m in exposed if any(r["record_typed"] for r in m[4])]
        exposed
        f"fixtures/Exposing.antt: expected 16 of 25 public signatures affected, got {n_aff} of {n_pub}"
        f"mentions: applied {sum(r['head'] for _, r in offenders)}, passed {sum(r['arg'] for _, r in offenders)}, alone {sum(r['atom'] for _, r in offenders)}"
        f"private-exposure: {len(per_module)} modules scanned, {len(exposed)} with exposure; "
        f"{n_exposed} private names appear in public signatures, {n_rec} of them typed by a law record (Is…, …Laws, Bi…); "
        for dirpath, _, files in os.walk(root):
        for n in names:
        for qname, _, qsig, qline, qkind, _ in publics:
        for r in exposing
        for rel, n_priv, n_pub, n_aff, rows in shown:
        for rel, r in sorted(offenders, key=lambda o: -len(o[1]["public_sigs"]))[:top]:
        i += 1
        if (
        if any(t == pname and binder(toks, k) for k, t in enumerate(toks)):
        if head := re.match(
        if kind == "module":
        if m and not (set(m.group(3).split()) & RESERVED):
        if m:
        if member_of and indent <= member_of[0]:
        if not stripped:
        if op.strip("◌"):
        if qkind != "module":
        if re.match(
        if re.match(
        if re.search(
        if show_all
        if sigs:
        if stripped == "where":
        if t == parts[0]:
        if t in "({[":
        if tok is None or tok in OPENERS or tok.endswith("."):
        if toks[j - 1] in OPENERS or toks[j - 1] in ")}]":
        if where_stack and indent > where_stack[-1]:
        indent = len(line) - len(line.lstrip())
        j -= 1
        len(decls) - 1, -1, -1
        line = lines[i]
        m = DATA_RE.match(text)
        m = DECL_RE.match(text)
        n += 1
        name, _, sig, line_no, kind, indent = decls[n]
        parts = [p for p in name.split("◌") if p]
        parts = name_parts(pname)
        print(
        print(
        print(
        print(
        print(f"top {top} by public signatures:")
        r"[(){}\[\],]|[^\s(){}\[\],.]+(?=\.[^\s(){}\[\],.])|[^\s(){}\[\],]+", s
        r["private"]: (
        return "arg"  # projected from: 𝔅.base.sep P Q
        return "arg" if tok == pname else "head"
        return "atom"
        return "infix"
        return (
        return False
        return False
        return False
        return False
        return not binder(toks, k)
        return parts or [name]
        return tok not in self.parts or tok in self.closing
        return True
        self.parts, self.closing, self.families = (
        self.starts = {
        self_test()
        shadows = shadowed_ranges(pname, publics)
        sigs, counts = set(), collections.Counter()
        stripped = text.strip()
        sys.exit(0)
        sys.exit(2)
        sys.exit(2)
        text = uncomment(line)
        toks = tokens(qsig)
        w = max(len(m[0]) for m in shown)
        while k < len(args):
        while where_stack and indent < where_stack[-1]:
        with open(tsv, "w", encoding="utf-8") as fh:
        with tempfile.NamedTemporaryFile("w", encoding="utf-8") as respelled:
        }  # first parts of prefix/closed operators: an operand may start with one
       private_exposure.py --self-test
    """
    """'infix' (an operand precedes the first part: ◌+◌, ◌⁻¹), 'prefix' (nothing does: ⊖◌, ⟨upd⟩◌) or 'closed' (｛◌｝: parts at both ends, so no neighbor is checked)."""
    """A dotted word is its first name and the rest: '𝔅.base.sep' is '𝔅' and '.base.sep'."""
    """Counts of private names, of public signatures and of public signatures naming a private, then the rows, for one file."""
    """Declarations and operator names of one file.
    """Does toks[k] begin a USE of the private name pname (parts = its operator parts)?"""
    """Head symbol of a signature's result type: the first name after the last TOP-LEVEL arrow."""
    """Is `pub` missing among the marks that a declaration's line begins with?"""
    """Is toks[k] a binding occurrence — a name inside '(x y : A)' / '{x : A}' before the colon?"""
    """Line ranges of later sections whose header re-binds pname as a parameter: inside them, pname is the parameter."""
    """Operator names on a line: the operators in play in the file."""
    """Operator parts of a file: which tokens are parts, which close an operator (so an operand ends there), and the
    """The tokens under which a (possibly mixfix) name appears when USED: '◌·ᵃ◌' -> ['·ᵃ'], '⟦◌⸴◌⟧◌' -> ['⟦', '⸴', '⟧']."""
    "(Is…, …Laws, Bi…) · public signatures naming one / all · mentions applied · passed · alone"
    "IsContr",
    "IsOfHLevel",
    "IsProp",
    "IsSet",
    "per module: its private names · those named in some public signature · of which typed by a law record "
    # multi-part: the parts that follow, up to this name's closing part at the same nesting of family parts, must
    # spell exactly this name (so ｛ a ، b ｝ is ｛◌،◌｝'s, not ｛◌｝'s)
    )
    )
    )
    )
    ).rstrip()  # {- -} blocks and quoted texts are not handled
    ):  # (from the last, so that a section inside a section is settled first)
    + MARKS
    + r"([^\s(){}:=]+(?:\s+[^\s(){}:=]+)*)(\s+\{[^}]*\})?\s*:(?:\s+(.*?))?\s*$"
    _, _, _, clean = audit_file(os.path.join(here, "Clean.antt"))
    _, n_pub, n_aff, exposing = found
    appears outside where blocks, from which operator parts and their roles are derived.
    args = sys.argv[1:]
    assert (n_aff, n_pub) == (16, 25), (
    assert clean == [], f"fixtures/Clean.antt: expected no exposure, got {clean}"
    assert got == want, f"fixtures/Exposing.antt:\n expected {want}\n got      {got}"
    declaration — kind 'decl' for a signature, 'data'/'record' for a type declaration's header (its telescope as the
    decls, names = parse_file(path)
    decls, ops = [], set()
    def __init__(self, names):
    def opener(self, tok):
    def operand(self, tok):
    depth, last, ts = 0, -1, tokens(sig)
    except (IndexError, ValueError):
    exposed = [m for m in per_module if m[4]]
    fam_closers = {ps[-1] for _, ps in family if len(ps) > 1}
    fam_parts = {p for _, ps in family for p in ps[1:]}
    families of names sharing a first part (｛◌｝ / ｛◌،◌｝), so a use is credited to the name whose parts it spells."""
    family = ops.families.get(parts[0], [(pname, parts)])
    for n in range(
    for n, (qname, _, qsig, qline, qkind, qind) in enumerate(publics):
    for n, t in enumerate(ts):
    for op in re.findall(r"[^\s(){}\[\],:]*◌[^\s(){}\[\],:]*", text):
    for pname, (_, _, psig, pline, pkind, _) in privates.items():
    for root in roots:
    for t in toks[k + 1 :]:
    for word in ("mod _", "module _"):
    found = audit_file(os.path.join(here, "Exposing.antt"))
    from ..antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION
    from antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION
    got = {
    header's telescope (name '_'; private when every declaration of the section is).  ops: every operator name that
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures")
    i = 0
    if "--self-test" in args:
    if "◌" in name:
    if "◌" in pname:
    if "◌" not in pname or tok != parts[0]:
    if j == 0:
    if len(parts) == 1:
    if name.startswith("◌"):
    if not quiet and shown:
    if not roots or missing:
    if nxt is not None and nxt.startswith("."):
    if ops.opener(prev):
    if shape == "infix" and not ops.operand(prev):
    if shape == "prefix" and not ops.opener(prev):
    if tok == pname:
    if top and not quiet:
    if tsv:
    j = k
    k = 0
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    member_of = None  # (indent, is_private, 'data' or 'record') while inside a data/record declaration's block
    missing = [r for r in roots if not os.path.isdir(r)]
    n = k + 1
    n_exposed = sum(len(m[4]) for m in per_module)
    n_rec = audit(roots, top, tsv, quiet, show_all)
    n_rec = sum(r["record_typed"] for m in per_module for r in m[4])
    nxt = toks[k + 1] if k + 1 < len(toks) else None
    ops = Ops(names)
    per_module, offenders = [], []
    prev = toks[k - 1] if k > 0 else None
    prev = toks[k - 1] if k > 0 else None
    print(
    print("private-exposure self-test: ok")
    privates = {
    publics = [d for d in decls if not d[1]]
    r"^(\s*)"
    ranges = []
    rest = [t for t in ts[last + 1 :] if t not in "(){}[],"]
    return "arg"
    return "prefix" if name.endswith("◌") else "closed"
    return "pub" not in marks.split()
    return [name]
    return bool(RECORD_HEAD_RE.search(head)) and head not in HLEVEL_HEADS
    return decls, ops
    return False
    return len(privates), len(publics), len(affected), rows
    return LINE_COMMENT.sub(
    return n < len(toks) and toks[n] == ":"
    return n_rec
    return ranges
    return re.findall(
    return rest[0].split(".")[-1] if rest else fallback
    Returns (decls, ops).  decls: (name, is_private, signature_text, line_no, kind, indent) for every non-local
    rows, affected = [], set()
    seq, depth = [], 0
    shape = op_shape(pname)
    shown = (
    signature), 'member' for a constructor (private when its data type is) or a field (private when its record is, or
    sys.exit(1 if strict and n_rec else 0)
    text = open(os.path.join(here, "Exposing.antt"), encoding="utf-8").read()
    tok = toks[k]
    tok = toks[k]
    top, tsv, strict, quiet, show_all, roots = 0, None, False, False, False, []
    try:
    want = {
    when it is not itself marked `pub`), 'module' for a section
    where_stack = []  # indents of open 'where' lines; anything indented past the top is a local item
    while i < len(lines):
    while j > 0 and toks[j - 1] not in "({":
    while n < len(toks) and toks[n] not in OPENERS and toks[n] not in "()[]{}":
    }
    }
    }  # one scope per file: a name is declared once (docs/elaborator/s3-scope-and-resolution.md)
  (default)   one row per module with a law-record-typed private name in a public signature, then the total
  --all       one row per module with any exposure
  --quiet     print the total line only (no table, no --top list)
  --strict    exit 1 if any law-record-typed private name is exposed (default: exit 0 whatever is found)
  --top N     also print the N private names mentioned by the most public signatures
  --tsv FILE  write one row per exposed private name
  alone    it stands by itself as a type or an index (`SProp`, `… → M`).
  applied  the private name heads an application (`Fr' p R P Q`) or is the operator of an infix/mixfix use (`P ∗ Q`);
  passed   it is an argument of something else (`le ◌·ᵒ◌ x y`, `IsUra M M-op M-one`), is projected from
"""
"""Private names in public signatures — an audit of antt's hand-written surface sources (lib/src, port/seplogic/src,
# (importing antt_words must leave no __pycache__ in the source tree)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
("Applied" is decided from the neighboring tokens — after an opener or one of the file's operator parts, and
)
)  # `a b : T` declares both
`data` without it together with its constructors; a `record` without it together with its fields; a field without it of any
A declaration that is not marked `pub` is private: it cannot be named outside its module and the modules below it. But
are about.  Line-based and heuristic (antt has no reusable parser for this): good for ranking and for watching the
class Ops:
CLOSERS = {")", "}", "]", "[", "→", ",", ":", "×", "⊎", "≡", "↔"}
DATA_RE = re.compile(r"^(\s*)" + MARKS + r"(data|record)\s+([^\s(){}:=]+)")
DECL_RE = re.compile(
def audit(roots, top=0, tsv=None, quiet=False, show_all=False):
def audit_file(path):
def binder(toks, k):
def classify(toks, k, pname, ops):
def collect_ops(text, ops):
def is_record_typed(head):
def mentions(toks, k, pname, parts, ops):
def name_parts(name):
def op_shape(name):
def parse_file(path):
def result_head(sig, fallback):
def self_test():
def shadowed_ranges(pname, publics):
def tokens(s):
def uncomment(s):
def unmarked(marks):
defining clause, never the body; also the telescopes of `mod _ (…)` section headers (which prefix every declaration in
except ImportError:  # run by its path
followed by an operand — so it is a guess where an unknown operator is involved.)  A private name is "typed by a law
For each .antt file under the given roots it finds the private names of the file (signatures without `pub`; a
HLEVEL_HEADS = {
if __name__ == "__main__":
import collections
import itertools
import os
import re
import sys
import tempfile
it.  This tool lists that exposure so it can be weighed; it changes
LEGEND = (
MARKS = "(" + ANY_MARKS + ")"  # what may stand in front of a declaration, `pub` last
nothing and, unless --strict, never fails on what it finds.
nothing stops a PUBLIC declaration's
OPENERS = {"(", "{", "[", "→", ":", ",", "×", "⊎", "≡", ".", "↔"}
passed by hand (`𝓤 : IsUra M M-op ε`), a type that carries it makes the checker compare under the alias and then unfold
port/collections/src; port/cubical/src is generated).
predicates IsProp / IsSet / IsContr / IsOfHLevel), …Laws, BiBase, BiClass, BiUpdate or Fintype: the instances the README's rendering notes
re-binds a private's spelling as a parameter shadows it for the section.  Uses that precede the private declaration are not counted (scope runs forward; such a
record" when its own type's result, after the last top-level arrow, is headed by Is… (other than the h-level
record) and every `pub` declaration of the
RECORD_HEAD_RE = re.compile(r"^Is[A-Z]|Laws$|^BiBase$|^BiClass$|^BiUpdate$|^Fintype$")
same file whose SIGNATURE mentions one — the `name : …` line and its more-indented continuation lines up to the
signature from mentioning one: the exported type then prints the private name module-qualified, unwritable by a
signature is itself not a use (later uses of that x in the same signature still count), and a later section whose header
skipped on both sides.  The other marks (`unfoldable`, `abbrev`) are read past.  Each mention is classified, positionally:
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
the private name is an alias for an application of a shared definition (`P ∗ Q = Bi.sep ◌·◌ 𝓟 P Q`) or a law record
the section: a header counts as public if some declaration of its section is) and of public `data`/`record` headers.  A binding occurrence `(x : A)` in a
trend, not a proof of absence.
try:
usage: private_exposure.py ROOT… [--all] [--top N] [--tsv FILE] [--strict] [--quiet]
use names an earlier section's parameter of the same spelling).  Declarations inside `where` blocks are local and
user (port/seplogic/README.md "How Lean is rendered", the Names bullet's sentence on file-private aliases), and when
}  # the prelude's h-level predicates match Is… but are not law records
