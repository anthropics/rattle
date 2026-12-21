
































                    "--text 2000 FOLDER",
                    "antt does not say that the stack ran out",
                    "does not refuse a text with a clause of the wrong type",
                    "even 100 calls deep",
                    "exit status 3, with the verdict out-of-stack",
                    "Is it antt?",
                    "It ran out of stack.",
                    "It ran out of stack.",
                    "killed by signal 6 (SIGABRT)",
                    "That is not the stack",
                    "the verdict step-limit",
                    "What it printed first: Lib.antt:1:1: Parse: no",
                    f"called with {args}: exit status {run.returncode}, wanted {want}, with {word!r} and without {never!r}, in: {run.stdout}"
                    f"the edge of a stand-in that gets {calls:,} calls deep, from {admitted:,}: {said}"
                    f"{name}: exit status {got}, wanted {want}, with {words} and without {never!r}, in: {said}"
                    OVERFLOWED,
                    shallow_is_fine,
                    shallow_is_fine,
                    shallow_is_fine,
                "admits a nest",
                "admits a nest",
                "admits",
                "asked-rightly",
                "broken",
                "cannot-tell-a-wrong-type",
                "check --no-cache Lib.antt",
                "does not say",
                "does not say",
                "edge",
                "exactly-2000",
                "exit 0",
                "It does admit",
                "It ran out of stack.",
                "It ran out",
                "It ran out",
                "It ran out",
                "It ran out",
                "It ran out",
                "killed",
                "killed-namelessly",
                "never-ends",
                "not",
                "not",
                "one-short-of-2000",
                "out-of-stack",
                "overflows",
                "says-yes-to-all",
                "step-limit",
                'echo "Lib.antt:1:1: Parse: no" >&2; exit 1',
                'if grep -q "^f zero = zero$" Lib.antt; then exit 3; fi',
                )
                )
                )
                0,
                0,
                0,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                3,
                3,
                3,
                [
                [
                [
                [
                [
                ["--text", "3", os.path.join(d, "by-hand")],
                ["admits a nest of 2,000"],
                ["admits a nest"],
                ["did not end in 1 seconds", shallow_is_fine],
                ["it ended with exit status 3, where exit status 1 is wanted"],
                ["killed by signal 11 (SIGSEGV)", shallow_is_fine, "antt does not say"],
                ["killed by signal 40", shallow_is_fine],
                [made["out-of-stack"], "2000", "--edge"],
                [program, "check", "--no-cache", "Lib.antt"],
                [shallow_is_fine, "antt does not say"],
                [sys.executable, os.path.abspath(__file__), *args],
                ],
                ],
                ],
                ],
                ],
                capture_output=True,
                cwd=d,
                d,
                encoding="utf8",
                f"gets-{calls}",
                f"{refuses}; if {deep}; then exec sleep 30; fi; exit 0",
                f"{refuses}; if {deep}; then kill -40 $$; fi; exit 0",
                f"{refuses}; if {deep}; then kill -SEGV $$; fi; exit 0",
                f"{refuses}; if {deep}; then {says.format('out-of-stack')}; exit 3; fi; exit 0",
                f"{refuses}; if {deep}; then {says.format('step-limit')}; exit 3; fi; exit 0",
                f'{refuses}; if {deep}; then echo "thread main {OVERFLOWED}" >&2; kill -ABRT $$; fi; exit 0',
                f'{refuses}; test "$(wc -c < Lib.antt)" -le {len(text(2_000).encode("utf8"))}',
                f'{refuses}; test "$(wc -c < Lib.antt)" -le {len(text(calls).encode("utf8"))}',
                f'{refuses}; test "$(wc -c < Lib.antt)" -lt {len(text(2_000).encode("utf8"))}',
                f'{refuses}; test "$*" = "check --no-cache Lib.antt" && test -f antt-project.json',
                got != want
                or any(w not in said for w in words)
                or never in run.stdout.replace(d, "")
                or never in said.replace(d, "")
                or word not in run.stdout
                run.returncode != want
                stderr=subprocess.PIPE,
                stdout=subprocess.DEVNULL,
                timeout=seconds,
                wrong.append(
                wrong.append(
                wrong.append(
            "So what it says of the nest means nothing. Is it antt?"
            # (it is handed the words that antt takes, in the folder of the text and its project file)
            # (neither end is a multiple of the step, and the middle of the two, rounded down, lies under the lower)
            # (the deep run is as deep as is said, to the call)
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("admits", f"{refuses}; exit 0", 0, ["admits a nest of 2,000"], "not"),
            (110, 110, "The edge: it admits 110 calls and not 200."),
            (199, 110, "The edge: it admits 110 calls and not 200."),
            (200, 110, "The edge: it admits 200 calls and not 220."),
            (3_400, 2_000, "The edge: it admits 3,400 calls and not 3,500."),
            (["--edge"], 2, "", "admits"),
            (["--text", "3"], 2, "", "admits"),
            ([], 2, "", "admits"),
            ([d], 2, "", "admits"),
            ([made["admits"], "2000", "--edge"], 0, "4,000 too", "not admit"),
            ([made["admits"], "2000"], 0, "admits a nest of 2,000", "edge"),
            ([made["admits"], "²"], 2, "", "admits"),
            ([made["admits"], str(SHALLOW)], 2, "", "admits"),
            ([made["admits"]], 0, f"admits a nest of {FLOOR:,}", "edge"),
            ([made["broken"], "2000"], 3, "That is not the stack", "edge"),
            (high - 1) // step * step,
            )
            )
            )
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ):
            ):
            f"DEPTH is to be more than {SHALLOW}, the depth of the controls",
            f"more stack than when the floor was set: the comment at the top of {HERE} says where to look, and what the number is."
            f"or the text that {HERE} writes, is broken some other way. If antt's syntax has changed, bring text() there up "
            f"to date. What it printed first: {first or '(nothing)'}"
            f"{not_admitted} It ran out of stack. At the default depth, {FLOOR:,}, that means that a level of the nest takes "
            f"{program} does not admit the nest even {SHALLOW} calls deep: it {how}. That is not the stack: the program, "
            f"{program} does not refuse a text with a clause of the wrong type: it {how}, where exit status 1 is wanted. "
            f.write("#!/bin/sh\n" + body + "\n")
            file=sys.stderr,
            got, said = verdict(made[name], 2_000, seconds=1)
            high = middle
            if (
            if (
            if said != want:
            low = middle
            made[name] = stand_in(d, name, body)
            max((low + high) // (2 * step) * step, (low // step + 1) * step),
            name = ""
            name = f" ({signal.Signals(-run.returncode).name})"
            os.makedirs(args[2], exist_ok=True)
            os.path.join(by_hand, "Lib.antt"), encoding="utf8"
            print(edge(program, int(depth)))
            print(f"{args[2]} could not be written: {e}", file=sys.stderr)
            return 2
            return None, f"did not end in {seconds} seconds", ""
            return stand_in(
            run = subprocess.run(
            run = subprocess.run(
            said = edge(gets(calls), admitted, seconds=1, step=100)
            write(args[2], text(int(args[1])))
            wrong.append(f"--text 3 FOLDER wrote otherwise: {os.listdir(by_hand)}")
            wrong.append(f"the edge of a stand-in that has none: {said}")
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n"
        # (a multiple of `step` strictly between the two, which need not be multiples themselves)
        # the tool as it is called
        )
        )
        )
        )
        )
        ).read() != text(3):
        1,
        ]:
        ]:
        ]:
        by_hand = os.path.join(d, "by-hand")
        def gets(calls):
        else:
        except OSError as e:
        except subprocess.TimeoutExpired:
        except ValueError:
        f"({FLOOR} if not given)" not in __doc__
        f"abbrev pub f : ℕ → ℕ → ℕ\n{first_clause}\nf (suc n) = λ x. {body}\n"
        f"ended with exit status {run.returncode}{with_verdict}",
        f"{not_admitted} antt does not say that the stack ran out. To run it by hand: {HERE} --text {depth} FOLDER",
        f.write('{"name": "scratch", "src": "."}\n')
        f.write(source)
        for args, want, word, never in [
        for calls, admitted, want in [
        for name, body, want, words, never in [
        got, said = verdict(program, int(depth))
        if "4,000 too" not in said:
        if admits(program, middle, seconds):
        if got == 0 and with_edge:
        if sorted(os.listdir(by_hand)) != ["Lib.antt", "antt-project.json"] or open(
        made = {}
        middle = min(
        or f"holds {FLOOR:,} levels" not in __doc__
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
        overflowed = f', saying "{OVERFLOWED}"' if OVERFLOWED in stderr else ""
        path = os.path.join(d, name)
        print(
        print("\n".join(wrong) if wrong else f"{HERE}: its own cases pass")
        print(__doc__, file=sys.stderr)
        print(f"cd {args[2]} && PROGRAM check --no-cache Lib.antt")
        print(f"{args[0]} could not be run: {e}", file=sys.stderr)
        print(f"{args[0]} is no program that can be run", file=sys.stderr)
        print(said)
        return 0
        return 0, f"{program} admits a nest of {depth:,} recursive calls."
        return 1 if wrong else 0
        return 1, (
        return 2
        return 2
        return 2
        return 2
        return 3, (
        return 3, (
        return f"It admits {high:,} too, twice as many: no edge was looked for beyond that."
        return None, f"was killed by signal {-run.returncode}{name}{overflowed}", ""
        return path
        run.returncode,
        said = edge(made["admits"], 2_000, seconds=1, step=100)
        stderr.strip().split("\n")[0][:200],
        try:
        try:
        try:
        with open(path, "w", encoding="utf8") as f:
        write(d, source)
        wrong = cases()
        wrong.append(f"the comment at the top speaks of another floor than {FLOOR:,}")
        wrong.append(f"the nest 3 calls deep is written otherwise: {text(3)!r}")
    """(this tool's exit status, what it says)"""
    """A text alone is no module of a library, and antt checks none: the project file makes it one."""
    """How PROGRAM's check of `source` ended: its exit status, or None; the same in words; the first line that it printed."""
    """PROGRAM admits `admitted` calls. What is said of how much deeper it gets, to the nearest `step`."""
    """Stand-ins for antt: shell scripts that answer by the text that they are given."""
    # (as antt does, each refuses the clause of the wrong type; "deep": more than the 100 calls of the controls)
    # (the file itself: a link to "the current build" may move while this runs)
    )
    )
    )
    ):
    args = [a for a in args if a != "--edge"]
    args = sys.argv[1:]
    body = "f n (" * (depth - 1) + "f n x" + ")" * (depth - 1)
    deep = 'test "$(wc -c < Lib.antt)" -gt 5000'
    def stand_in(d, name, body):
    depth = args[1] if len(args) == 2 else str(FLOOR)
    except OSError as e:
    got, how, _ = ran(program, text(depth), seconds)
    got, how, _ = ran(program, text(SHALLOW, "f zero = zero"), seconds)
    got, how, first = ran(program, text(SHALLOW), seconds)
    if "f (suc n) = λ x. f n (f n (f n x))\n" not in text(3):
    if (
    if admits(program, high, seconds):
    if args == ["--cases"]:
    if got != 0:
    if got != 1:
    if got == 0:
    if how.endswith("the verdict out-of-stack") or OVERFLOWED in how:
    if int(depth) <= SHALLOW:
    if len(args) == 3 and args[0] == "--text" and number(args[1]) and int(args[1]) > 0:
    if len(args) not in (1, 2) or args[0].startswith("-") or not number(depth):
    if not (os.path.isfile(program) and os.access(program, os.X_OK)):
    if run.returncode < 0:
    low, high = admitted, 2 * admitted
    not_admitted = f"{program} does not admit a nest of {depth:,} recursive calls: it {how}. It does admit a nest of {SHALLOW} calls."
    number = lambda a: a.isascii() and a.isdigit()
    program = os.path.realpath(args[0])
    refuses = 'if grep -q "^f zero = zero$" Lib.antt; then exit 1; fi'
    return (
    return (
    return (
    return f"The edge: it admits {low:,} calls and not {high:,}."
    return got
    return ran(program, text(depth), seconds)[0] == 0
    return wrong
    says = 'echo "Lib.antt: verdict {}: nothing here was found wrong." >&2'
    shallow_is_fine = f"It does admit a nest of {SHALLOW} calls."
    stderr = run.stderr.decode("utf8", "replace")
    sys.exit(main())
    try:
    verdict = re.search(r"^Lib\.antt: verdict ([a-z:-]+):", stderr, re.M)
    while high - low > step:
    with open(os.path.join(folder, "antt-project.json"), "w", encoding="utf8") as f:
    with open(os.path.join(folder, "Lib.antt"), "w", encoding="utf8") as f:
    with tempfile.TemporaryDirectory() as d:
    with tempfile.TemporaryDirectory() as d:
    with_edge = "--edge" in args
    with_verdict = f", with the verdict {verdict.group(1)}" if verdict else ""
    wrong = []
  antt's verdict.
  dev build under test (two tests). With that slack it sees only large
  floor.py --cases                    run this tool's own cases (below), which build nothing
  floor.py --text DEPTH FOLDER        write the nest and its project file into FOLDER, and say how to run antt on them by hand
  floor.py PROGRAM [DEPTH] [--edge]   have PROGRAM check the nest, DEPTH calls deep (56000 if not given)
  growth. It also sees a change to antt's syntax or messages that breaks this tool's text, its controls or its reading of
  makes no release build of antt, which takes minutes. Nothing runs it there yet.
"""
"""Checks that a build of antt still admits a deep nest of recursive calls: a floor under how deep a text may nest.
"PROGRAM check --no-cache Lib.antt", and is to admit it: exit status 0. Two controls go first, so that a program or a text
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
- devloop.sh, before a landing: --cases; and, among the tests, crates/antt/tests/nesting_floor_tool.rs asks the floor of the
- Whoever makes the shared release build of trunk after a landing is to run it on that build, with 112000 --edge. devloop.sh
3 it could not tell, because a control failed.
A DEV BUILD HAS AN EDGE OF ITS OWN. In the dev profile, which the tests run (opt-level 1), the compiler makes frames of other
admitted, and that text with a clause of the wrong type, which is to be refused. Where the deep nest is not admitted, the
antt elaborates a nest of applications by functions that call one another once per level (crates/antt-refiner/src:
at every move of the toolchain.
bytes. A release build admitted 193,000 calls and not 194,000: some 5,550 bytes a level. So the floor gives way only when a
def admits(program, depth, seconds):
def cases():
def edge(program, admitted, seconds=SECONDS, step=1_000):
def main():
def ran(program, source, seconds):
def text(depth, first_clause="f zero = λ x. x"):
def verdict(program, depth, seconds=SECONDS):
def write(folder, source):
DEPTH, how deep PROGRAM gets, and prints it, for whoever keeps a record ("112000 --edge": a minute or two). If growth that
exit status 3 says less: it is also what a limit on steps or memory gives, and a bug.
Exit status: 0 the nest is admitted (or the cases pass); 1 it is not (or a case fails); 2 the tool was called incorrectly;
FLOOR = 56_000
HERE = "tools/nesting-floor/floor.py"
if __name__ == "__main__":
import os
import re
import signal
import stat
import subprocess
import sys
import tempfile
is wanted brings antt under the floor, lower the number here, with the reason.
level is more than three times as large. --edge sees more: it goes on to find, to the nearest thousand calls and up to twice
OVERFLOWED = "has overflowed its stack"
rules.rs and call.rs, and for a recursive call also matches/calls.rs). So how deep a text can nest before antt runs out of stack
SECONDS = 120
SHALLOW = 100
sizes: a dev build admitted 266,000 calls and not 267,000. Growth that comes of what a release build inlines it cannot see.
that is broken some other way is not taken for one that ran out of stack: the same text 100 calls deep, which is to be
THE NUMBER IS A FLOOR WITH SLACK, AND NOT THE LIMIT. antt's stack is 1,024 MiB, which holds 56,000 levels of at most 19,173
The text is one function, f, with the clause f (suc n) = λ x. f n (f n ( ... f n x ... )). PROGRAM is run on it as
tool blames the stack only if antt says so: by the verdict out-of-stack, or by Rust's "has overflowed its stack". antt's
turns on the sizes of their stack frames. Nothing else watches those. No test pins a frame's size: such a test would break
WHO RUNS IT.
