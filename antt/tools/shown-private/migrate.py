






















                        "%s: %s: %s %s (shown by %s)"
                        % (f, wrong or "done", word, n, user)
                    "%s: %s: onto the line of %s: %s"
                    % (f, wrong or "done", user, " ".join(names))
                    )
                    said.append(
                    wrong = marked(lines, n, word, line)
                "block" if m["block"] else "line",
                ("block" if m["block"] else "line")
                )
                else "mark"
                False,
                for n in names:
                how,
                if " `unfolding` line" in m["ways"]
                int(m["line"]),
                int(m["line"]),
                m["file"],
                m["file"],
                m["user"] or m["of"],
                m["user"],
                offers,
                re.findall(r"`([^`]+)`", m["names"]),
                re.findall(r"`([^`]+)`", m["names"]),
                said.append(
                wrong = onto_the_line(lines, user, names, line, how == "block")
            # (the line, where the refusal offers it)
            # (whether the refusal offers 'abbrev' for what it lists)
            (line, names, user, how, word if offers else "pub")
            )
            )
            )
            and indent(lines[j + 1]) > margin
            and indent(lines[k]) < indent(lines[i])
            and lines[j + 1].strip()
            continue
            else:
            how = (
            if how != "mark":
            j + 1 < len(lines)
            j += 1
            j += 1
            j += 1
            j -= 1
            k -= 1
            lines.insert(j + 1, "")
            offers = "`pub` or `abbrev`" in m["ways"]
            open(path, "w", encoding="utf-8").write("\n".join(lines))
            re.match(r"^\s*" + ANY_MARKS + r"mutual\s*(--.*)?$", lines[k])
            return "the mutual block of %s was not found" % user
            sys.exit("--abbrev-users takes pub or abbrev")
            yield (
            yield (
        "  unfoldable pub x : N →\n      N\n  unfolding r p\n  x n = p\n\nunfoldable pub y : N\nunfolding p\ny = p\n\nabbrev pub w : N\nw = p ⊕\n\n"
        "  unfoldable pub x : N →\n      N\n  unfolding r\n  x n = p\n\nunfoldable pub y : N\ny = p\n\nabbrev pub w : N\nw = p ⊕\n\n"
        "p : N\np = z\n\nmod _ (A : N) where\n  unfoldable ◌⊕◌ {ℓ} : N → N\n  m ⊕ = m\n\n  r : N\n  r = z\n\n"
        "pub p : N\np = z\n\nmod _ (A : N) where\n  unfoldable pub ◌⊕◌ {ℓ} : N → N\n  m ⊕ = m\n\n  r : N\n  r = z\n\n"
        "src/A.antt:14:9: Scope: in `x`: `p` is private and `x` is `unfoldable pub`"
        "src/A.antt:17:5: Scope: `p` is private and `y` is `unfoldable pub`"
        "src/A.antt:1:1: Scope: something else\n"
        "src/A.antt:20:5: `p` and `◌⊕◌` are private and `w` is `abbrev pub`, so other modules would meet names that they cannot write: mark each `pub`, or take `abbrev` off `w`\n"
        "src/A.antt:24:7: Scope: in `f`: `p` is private and `f` is `pub` in an `unfoldable` `mutual` block"
        "src/A.antt:32:9: error: `v`: `k` is private and stands in the signature of `v`, which is `pub`, so other modules would meet a name that they cannot write: mark `k` `pub` or `abbrev`\n"
        "src/A.antt:42:5: Scope: in `u`: `k2` is private and `u` is `abbrev pub`, so other modules would meet a name that they cannot write: mark `k2` `pub` or `abbrev`, or take `abbrev` off `u` (`k2` stands in the body of `via`, which unfolds for them)\n"
        "src/A.antt:45:12: Scope: in `o`: an `unfold … in` opens `k2` and `o` is `unfoldable pub`, so other modules would meet a stuck constant that they cannot write: name it on `o`'s `unfolding` line\n"
        "src/A.antt:49:10: Scope: in `TA`: `TB` is private and stands in the signature of `TA`, which is `pub`, so other modules would meet a name that they cannot write: mark `TB` `pub`\n"
        "src/A.antt:56:9: Scope: in `g1`: `k3` is private and `f1` is `pub` in an `unfoldable` `mutual` block, so other modules would meet a name that they cannot write: mark `k3` `pub` or `abbrev`, name it on the block's `unfolding` line, or take `unfoldable` off the block\n"
        "unfoldable mutual  -- why\n  pub f : N\n  f = p\n\n  g : N\n  g = f\n\nk : N → N\nk (s n) = n\n\npub v : Vc (k z)\nv = vc _\n\nk2 : N\nk2 = z\n\nabbrev via : N\nvia = k2\n\nabbrev pub u : N\nu = via\n\nunfoldable pub o : N\no = unfold k2 in k2\n\nmutual\n  pub data TA : Type 0 where\n    ca : TB → TA\n\n  data TB : Type 0 where\n    cb : TB\n\nunfoldable mutual\n  g1 : N\n  g1 = k3\n\n  pub f1 : N\n  f1 = g1\n"
        "unfoldable mutual  -- why\n  unfolding p\n\n  pub f : N\n  f = p\n\n  g : N\n  g = f\n\npub k : N → N\nk (s n) = n\n\npub v : Vc (k z)\nv = vc _\n\npub k2 : N\nk2 = z\n\nabbrev via : N\nvia = k2\n\nabbrev pub u : N\nu = via\n\nunfoldable pub o : N\nunfolding k2\no = unfold k2 in k2\n\nmutual\n  pub data TA : Type 0 where\n    ca : TB → TA\n\n  pub data TB : Type 0 where\n    cb : TB\n\nunfoldable mutual\n  unfolding k3\n\n  g1 : N\n  g1 = k3\n\n  pub f1 : N\n  f1 = g1\n"
        # (a block's line stands first inside it)
        # (from the bottom up, so that a line that is put in moves nothing that is still to be found by its number)
        # (the line may go on over further lines: the names go at its end)
        )
        ):
        ):
        + ", name it on `x`'s `unfolding` line, or take `unfoldable` off `x`\n"
        + ", name it on `y`'s `unfolding` line, or take `unfoldable` off `y` (in `y`)\n"
        + ", name it on the block's `unfolding` line, or take `unfoldable` off the block\n"
        + ANY_MARKS
        + r"(?:"
        + r"(?:\s*\{[^}]*\})?\s*:|(?:data|record)\s+"
        + r"(?:\s|$))"
        + re.escape(name)
        + re.escape(name)
        + so
        + so
        + so
        and indent(lines[j]) == margin
        and lines[j].strip().startswith("unfolding ")
        by_file.setdefault(f, []).append(
        del args[k : k + 2]
        for line, names, user, how, word in sorted(found, reverse=True):
        got = open(os.path.join(d, "src/A.antt"), encoding="utf-8").read()
        have = lines[j].split()
        if block:
        if k < 0:
        if m:
        if m:
        if not dry:
        if word not in ("pub", "abbrev"):
        j < len(lines)
        j, margin = i + 1, indent(lines[i])
        j, margin = k + 1, indent(lines[i])
        k = args.index("--abbrev-users")
        k = i
        lines = open(path, encoding="utf-8").read().split("\n")
        lines.insert(j, " " * margin + "unfolding " + " ".join(names))
        lines[j] = lines[j].rstrip() + "".join(" " + n for n in names if n not in have)
        m = REFUSAL.match(l)
        m = UNFOLD.match(l)
        open(os.path.join(d, "src/A.antt"), "w", encoding="utf-8").write(text)
        os.makedirs(os.path.join(d, "src"))
        path = os.path.join(root, f)
        print(s)
        r"^\s*"
        return "the signature of %s was not found" % name
        return "the signature of %s was not found" % user
        return None
        said = migrate(d, out, "pub", False)
        self_test()
        sys.exit(0)
        sys.exit(__doc__)
        while (
        while j < len(lines) and (not lines[j].strip() or indent(lines[j]) > margin):
        while j < len(lines) and not lines[j].strip():
        while j > i + 1 and not lines[j - 1].strip():
        while k >= 0 and not (
        word = args[k + 1]
    """The number of the line that begins the signature of 'name': the last one above the line 'before'; if none stands above it, the first below. (In a 'mutual'
    # (a definition's signature is 'name :' or 'name {ℓ} :'; a clause, 'name (x) = …', is none. A type's head may have parameters before its colon.)
    'pub' changes what can be named and nothing that is checked. 'abbrev' makes the definition unfold everywhere, which can break or slow what rests on it.
    )
    )
    )
    )
    ):
    above = [i for i in found if before is None or i < before]
    args = [a for a in args if a != "--dry-run"]
    args = sys.argv[1:]
    assert got == want, "\n" + got
    assert len(said) == 10 and all(": done: " in s for s in said), said
    block a refusal can stand above what it names.)"""
    by_file, said = {}, []
    dry = "--dry-run" in args
    else:
    else:
    for f, found in sorted(by_file.items()):
    for f, line, names, user, how, offers in refusals(output):
    for l in text.split("\n"):
    for s in said:
    found = [i for i, l in enumerate(lines) if sig.match(l)]
    from ..antt_words import ANY_MARKS, MARKS
    from antt_words import ANY_MARKS, MARKS
    have = [w for w in MARKS if w in have or w == word]
    have = m.group(2).split()
    i = signature(lines, name, at)
    i = signature(lines, user, at)
    if "--abbrev-users" in args:
    if "--self-test" in args:
    if (
    if block:
    if i is None:
    if i is None:
    if len(args) != 1:
    if word in have:
    lines[i] = m.group(1) + " ".join(have) + " " + m.group(3)
    m = re.match(r"^(\s*)(" + ANY_MARKS + r")(.*)$", lines[i])
    out = (
    print("shown-private: self-test passed")
    r"(?:`(?P<user>[^`]+)` is (?:`[a-z ]+ pub`|(?P<block>`pub` in an `[a-z ]+` `mutual` block))|stands? in the signature of `(?P<of>[^`]+)`, which is `pub`)"
    r"(?:`[a-z ]+ pub`|(?P<block>`pub` in an `[a-z ]+` `mutual` block)), so other modules would meet a stuck constant"
    r"(?P<names>`[^`]+`(?:(?:, | and )`[^`]+`)*) (?:is|are) private and "
    r", so other modules would meet .*?: mark (?P<ways>.*)$"
    r"^(?P<file>[^\s:][^:]*\.antt):(?P<line>\d+):(?P<col>\d+): (?:[A-Za-z]+: )?(?:(?:in )?`[^`]+`: )?"
    r"^(?P<file>[^\s:][^:]*\.antt):(?P<line>\d+):(?P<col>\d+): (?:[A-Za-z]+: )?(?:(?:in )?`[^`]+`: )?"
    r"an `unfold … in` opens (?P<names>`[^`]+`(?:(?:, | and )`[^`]+`)*) and `(?P<user>[^`]+)` is "
    return above[-1] if above else found[0] if found else None
    return len(l) - len(l.lstrip(" "))
    return None
    return None
    return said
    said = migrate(args[0], sys.stdin.read(), word, dry)
    sig = re.compile(
    so = ", so other modules would meet a name that they cannot write: mark `p` `pub` or `abbrev`"
    sys.exit(0 if all(": done: " in s for s in said) else 1)
    text = (
    the refusal offers that).
    They then unfold wherever it does, and nowhere else.
    want = (
    with tempfile.TemporaryDirectory() as d:
    word = "pub"
  * an 'unfold … in' opens what the line does not: the names go onto the line. MIND: that seals an 'abbrev' that had no line.
  * it does not (an 'abbrev', which a line would seal): each private definition is marked 'pub' (or 'abbrev', with --abbrev-users abbrev, where
  * the refusal offers the 'unfolding' line of the definition that shows the names, or of its 'mutual' block: the names go onto it.
"""migrate.py [--abbrev-users pub|abbrev] [--dry-run] ROOT < OUTPUT-OF-antt-check
# (an 'unfold … in' that opens what the shown definition's line does not: the one way out is the line)
# (antt writes 'FILE:L:C: Scope: in `x`: …' or '… (in `x`)'; Rattle's driver writes 'FILE:L:C: error: `x`: …'. The names are a list and nothing else.)
# (importing antt_words must leave no __pycache__ in the source tree)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
'unfoldable pub' definition, what unfolds in it, and the signature of a 'pub' declaration.
)
)
--self-test runs the tool on texts of its own."""
A private definition of ANOTHER file (a module above) is not mended: "the signature of p was not found", and the tool exits 1.
def indent(l):
def marked(lines, name, word, at):
def migrate(root, output, word, dry):
def onto_the_line(lines, user, names, at, block):
def refusals(text):
def self_test():
def signature(lines, name, before=None):
except ImportError:  # run by its path
For each refusal it takes one of the ways out that the refusal names:
if __name__ == "__main__":
import os
import re
import sys
import tempfile
It reads antt's own refusals from standard input ('antt check' run in ROOT), and edits the files that they name, which are relative to ROOT.
Mends the texts that antt now refuses: something private where other modules can come to see it. That is the body of an 'abbrev pub' or
names of one definition at a time, and what is put on a line is held to the rule in its turn.
REFUSAL = re.compile(
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
try:
UNFOLD = re.compile(
Which way is right is the author's to say: read the diff. Run 'antt check' again afterward, and the tool again, until nothing is refused: a refusal lists the
