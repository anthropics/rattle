


























                    f.write(block.replace("§", "" if i == 0 else str(i)) + "\n")
                    shutil.copy(src, os.path.join(out, d, f"{fam}{tag}{ext}"))
                for i in range(k):
                if os.path.exists(src):
                os.path.join(out, "antt", f"{fam}{tag}.antt"), "w", encoding="utf-8"
                src = os.path.join(bench, f"{fam}{tag}{ext}")
            ) as f:
            f.write(ANTT_ASYMP_PRELUDE + antt_pair(d))
            f.write(ANTT_ID_PRELUDE + antt_id(d))
            for d, ext in (("lean", ".lean"), ("agda", ".agda"), ("smalltt", ".stt")):
            os.path.join(out, "antt", f"idTest{d}.antt"), "w", encoding="utf-8"
            os.path.join(out, "antt", f"pairTest{d}.antt"), "w", encoding="utf-8"
            with open(
        "originals copied for lean/agda/smalltt"
        "stlc_small{,5k,10k} stlc_lessimpl{,5k,10k} vecTest pairTest{%s} idTest{%s} (antt); "
        "vecTest [elabtime]", "vecTest", 1
        % (",".join(map(str, PAIR_DEPTHS)), ",".join(map(str, ID_DEPTHS)))
        ) as f:
        ) as f:
        block = open(os.path.join(HERE, fam + ".antt.block"), encoding="utf-8").read()
        f.write("data Unit : Type 0 where\n  tt : Unit\n")
        f.write("data Unit0 : Set where\n  tt0 : Unit0\n")
        f.write("def unit0 : Unit := ()\n")
        f.write("Unit0 : U = (X : U) → X → X\n")
        f.write('{"name": "cross", "src": "."}\n')
        f.write(ANTT_ASYMP_PRELUDE + antt_vec(VEC_LEN))
        f.write(pre + pair)
        f.write(pre + vec)
        f.writelines(f"mod {c}\n" for c in cases)
        f[: -len(".antt")]
        for f in os.listdir(os.path.join(out, "antt"))
        for tag, k in sizes.items():
        if f.endswith(".antt") and f != "Lib.antt"
        os.makedirs(os.path.join(out, d), exist_ok=True)
        os.path.join(bench, "asymptotics.agda"),
        os.path.join(bench, "asymptotics.lean"),
        os.path.join(out, "agda", "vecTest.agda"),
        os.path.join(out, "antt", "antt-project.json"), "w", encoding="utf-8"
        os.path.join(out, "lean", "vecTest.lean"),
        os.path.join(out, "smalltt", "pairTest30.stt"), "w", encoding="utf-8"
        s += f"  let x{i} = dup x{i - 1} in\n"
        src.index("\npairTest [elabtime]") + 1 : src.index("-- vecTest [elabtime]")
        sys.exit(__doc__)
        with open(
        with open(
    "stlc_lessimpl": {"": 1, "5k": 40, "10k": 80},
    "stlc_small": {"": 1, "5k": 96, "10k": 192},
    # (antt checks a surface file only as a module of a library)
    # a near-empty program per system ("base"): process start-up and library load, which
    # asymptotics: vecTest everywhere; pairTest for antt (a depth series) and smalltt (his depth 30)
    # let-bound (synthesized, as in smalltt) inside a definition of type Unit — here and in antt_pair
    # smalltt synthesizes vecTest's (and pairTest's) type; antt wants a signature, so the term is
    # smalltt's asymptotics file has all three tests live: cut it into prelude + one test
    # stlc families
    # summarize.py subtracts from every case
    # the library's root names every case as a module
    # the LIVE vecTest line (a commented variant precedes it)
    )
    )
    )
    )  # likewise
    )  # only vecTest is live in it
    ) as f:
    ) as f:
    10,
    12,
    14,
    14,
    16,
    16,
    18,
    20,
    22,
    30,
    40,
    8,
    ].replace(" [elabtime]", "")
    bench, out = sys.argv[1:]
    cases = sorted(
    for d in ("antt", "lean", "agda", "smalltt"):
    for d in ID_DEPTHS:
    for d in PAIR_DEPTHS:
    for fam, sizes in COPIES.items():
    for i in range(1, d + 1):
    i = src.index(marker)
    if len(sys.argv) != 3:
    main()
    pair = src[
    pre, src = cut(os.path.join(bench, "asymptotics.stt"), "idTest [elabtime]")
    print(
    return f"\nidTest{n} : {{A : Type 0}} → A → A\nidTest{n} = {' '.join(['id'] * n)}\n"
    return f"\nvecTest : Unit\nvecTest =\n  let v = {'(cons tt ' * n}nil{')' * n} in\n  tt\n"
    return s + "  tt\n"
    return src[: src.rfind("\n", 0, i) + 1], src
    s = f"\npairTest{d} : Unit\npairTest{d} =\n  let x0 = dup tt in\n"
    shutil.copy(
    shutil.copy(
    src = open(path, encoding="utf-8").read()
    vec = src[src.index("\nvecTest [elabtime]") + 1 :].replace(
    with open(
    with open(
    with open(os.path.join(out, "agda", "base.agda"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "antt", "base.antt"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "antt", "Lib.antt"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "antt", "vecTest.antt"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "lean", "base.lean"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "smalltt", "base.stt"), "w", encoding="utf-8") as f:
    with open(os.path.join(out, "smalltt", "vecTest.stt"), "w", encoding="utf-8") as f:
  tt : Unit
"""
"""
"""Generate smalltt's ELABORATION benchmarks for antt and the per-test files for the other systems
# Modified by Anthropic, 2026-12-13
#!/usr/bin/env python3
(bench/cross/README.md, the gen_elab.py entry): the stlc_small and stlc_lessimpl families as one
(surface language, implicits solved by the elaborator; a '§' marks where the copy number goes).
-- Church length-indexed vectors whose algebra takes the length explicitly (smalltt's uses an
-- element/argument types and every length index are solved by the elaborator.
-- implicit function type there, which antt does not have), level-polymorphic Church pairs;
]  # 30 is smalltt's size
]  # 40 is smalltt's size
abbrev CNat : Type 1
abbrev cons : {A : Type 0} {n : CNat} → A → Vec A n → Vec A (csuc n)
abbrev csuc : CNat → CNat
abbrev czero : CNat
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
abbrev nil : {A : Type 0} → Vec A czero
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
abbrev Vec : Type 0 → CNat → Type 1
Agda (only vecTest is live in their copies) and cut to one test per file for smalltt. Its
ANTT_ASYMP_PRELUDE = """-- smalltt bench/asymptotics (András Kovács) in the shape of his LEAN file: Church naturals,
ANTT_ID_PRELUDE = "abbrev id {ℓ} : {A : Type ℓ} → A → A\nid x = x\n\ndata Unit : Type 0 where\n  tt : Unit\n"
Church algebra), which needs first-class implicit Π — absent from antt by design (decision (B)).
CNat = (N : Type 0) → (N → N) → N → N
cons x xs = λ W c z. c _ x (xs W c z)
COPIES = {
copy and at 5k and 10k lines (96/192 and 40/80 copies of one block, as smalltt's GenTestFiles
csuc a = λ N s z. s (a N s z)
czero = λ N s z. z
data Unit : Type 0 where
def antt_id(n):
def antt_pair(d):
def antt_vec(n):
def cut(path, marker):
def main():
definition but the tests is an `abbrev`, so that it unfolds as in the other systems. antt's blocks are
dup a = λ P p. p a a
For Lean, Agda and smalltt the stlc files are Kovács's own, used whole (this only copies them
HERE = os.path.dirname(os.path.abspath(__file__))
ID_DEPTHS = [
if __name__ == "__main__":
import os
import shutil
import sys
into OUT so that one directory holds a run's inputs); asymptotics is used whole for Lean and
is one declaration). Not generated: stlc (the variant with implicit function types inside the
makes them), the asymptotics file's vecTest, and depth series of its two metavariable-sharing
nil = λ W c z. z
nine-definition prelude stays in the vecTest and pairTest figures for every system alike (base.*
Pair A B = (P : Type ℓ) → (A → B → P) → P
PAIR_DEPTHS = [
stlc_small.antt.block and stlc_lessimpl.antt.block beside this script
tests, pairTest and idTest (id applied to itself n times), up to smalltt's sizes. Every antt
Usage: gen_elab.py SMALLTT_BENCH_DIR OUT_DIR      (keep OUT_DIR outside the antt source tree)
Vec A n = (W : CNat → Type 0) → ((m : CNat) → A → W m → W (csuc m)) → W czero → W n
VEC_LEN = 960
}
