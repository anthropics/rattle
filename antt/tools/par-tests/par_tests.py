
















































                    "--test " + target["name"]
                    else "--bin " + target["name"]
                    else "--lib",
                    if "bin" in target["kind"]
                    if is_test
                    package,
                "   (it ended with status %d; a negative number is a signal)" % status
                "%s names tests that '%s' does not list as ignored (renamed, removed, or without #[ignore]?): %s"
                "%s names the program '%s', which is not among those to run (renamed or removed?)"
                "'%s' ended with status %d when asked for its tests with --list; its messages are above"
                "folder": d,
                "folder": folder,
                "name": "p:" + name,
                "name": key if is_test else key + " (unit tests)",
                "program": m["executable"],
                "program": str(f),
                "rerun": "-p %s %s"
                "rerun": "-p p --test " + name,
                "shown": "tests/%s.rs" % name,
                "shown": shown if is_test else "unittests " + shown,
                "with" if "--ignored" in options else "without",
                % (
                % (name, asked.returncode)
                % (path, name)
                % (path, name, " ".join(gone))
                'echo "---- %s stdout ----"; echo "%s"; ' % (t, CALM * (t == calm))
                ),
                [p["program"], "--list", "--ignored", "--format", "terse"],
                [some], "--ignored", str(names_tests), "--without", str(names_tests)
                [sys.executable, __file__, "run", str(lst), *more],
                arguments=arguments,
                cwd=p["folder"],
                for t in tests
                name=name + " --ignored",
                names_tests,
                p,
                rerun=" ".join([p["rerun"], "--", *arguments]),
                shown=p["shown"] + " --ignored",
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stdout=subprocess.PIPE,
                sum(p["tests"] for p in ignored),
                tests=len(tests),
                text=True,
                text=True,
            "   %s the %d ignored test(s) that %s names"
            "   tools/par-tests/slow-first.txt is out of date, which cost time and nothing else. These took over a third of the run and are not in it: "
            "--ignored and --without together: status 2",
            "--ignored and no file: status 2",
            "--ignored hands the program the names, each taken whole",
            "--ignored with a program that is not in the list: status 2",
            "--ignored with a test that the program does not list: status 2",
            "--ignored",
            "--message-format=json-render-diagnostics",
            "--no-run",
            "--pool and --ignored go together",
            "--skip names no test target that was built (renamed or removed?): "
            "--without starts the program once, with no names, and says so",
            "--without with a test that the program does not list: status 2",
            "a program that a signal ends is a failure",
            "a program that fails when asked for its tests: status 2, told as that",
            "a program that is not there is a failure, told in words",
            "a program that the file does not name is given nothing",
            "a program with no name under it: status 2", ignored("[p:some]\n")[0] == 2
            "a test that needs a calm machine and passes alone: status 0, and it is named",
            "an ignored test that fails fails the run, told with what runs it again",
            "an option given twice: status 2",
            "cargo",
            "Each one's output stands above, after its line 'Running', and ends with a line 'error: test failed' that says what to give 'cargo test' to run it again."
            "error: test failed, to rerun pass `-p p --test bad`" in o,
            "in %s at %s" % (os.path.realpath(d), d) in o,
            "it is told in cargo's words, with what runs it again",
            "it runs in its package's folder, which CARGO_MANIFEST_DIR names",
            "kind": [kind],
            "name": name,
            "plain is given: \n" in o,
            "some",
            "src_path": "/w/%s/%s"
            "TEST PROGRAMS FAILED (%d of %d): %s"
            "test",
            "the program also runs as it does without the option",
            "usage: par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE... | run LIST [--pool N] [--ignored FILE | --without FILE] | --cases"
            "what is listed as something other than a test is none",
            # (cargo's own words, which people know and scripts look for)
            # (given no name, the program would run every ignored test it has)
            % (
            % (len(failed), len(programs), " ".join(sorted(failed)))
            % (pkg, "tests/%s.rs" % name if kind == "test" else "src/lib.rs"),
            'elif [ "$3" = m::ab ]; then exit 101; else echo "given: $*"; fi',
            'if [ "$1 $2" = "--list --ignored" ]; then echo "m::a: test"; echo "m::ab: test"; echo "m::b: bench"; '
            ("fails alone too", fails(calm, second="exit 101")),
            ("fails beside another", fails(calm, other)),
            ("fails beside one that is not told", fails(calm, count=2)),
            ("is not found again", fails(calm, second='echo "ok. 0 passed;"; exit 0')),
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )[0]
            *scope,
            + " ".join(late)
            + " ".join(unmet)
            + ". In devloop.sh these come from the list LANDING_SKIP at its top: correct it there."
            == 2,
            [p["program"], *p.get("arguments", [])],
            [stand_in("unwell", 'echo "m::a: test"; exit 3')],
            [workers.submit(run_one, p) for p in ordered]
            again.append(second)
            and "   1 test programs" in o
            and "--exact" not in o
            and "-p p --test some -- --ignored --exact m::ab" in o,
            and "it ended with status -9" in o,
            and "TEST PROGRAMS FAILED (1 of 3): p:some --ignored" in o
            and "to rerun pass `-p p --test killed`" in o
            and "without the 1 ignored test(s) that" in o,
            and outcome([ok], "--ignored", str(names_tests) + "-not-there")[0] == 2,
            asked = subprocess.run(
            continue
            continue
            continue
            cwd=p["folder"],
            dict(
            ended = 'echo "test result: FAILED. 0 passed; %d failed;"; exit 101'
            env=env,
            expect("such a test " + what + ": status 1", s == 1 and "error:" in o)
            f = pathlib.Path(d) / name
            f.chmod(0o755)
            f.write_text("#!/bin/sh\n" + body + "\n")
            failed.append(p["name"])
            first = told + ended % (count or len(tests))
            for l in asked.stdout.splitlines()
            free, limit - (read("/sys/fs/cgroup/memory.stat", r"anon (\d+)") or 0)
            if l.endswith(": test")
            ignored("[p:gone]\nm::a\n")[0] == 2,
            ignored("[p:some]\nm::b\n")[0] == 2,
            ignored("[p:some]\nm::c\n")[0] == 2,
            l[: -len(": test")]
            lst = pathlib.Path(d) / "list.json"
            lst.write_text(json.dumps(programs))
            m.get("reason") != "compiler-artifact"
            met.add(key)
            names_tests.write_text(text)
            or not m.get("executable")
            or not m.get("profile", {}).get("test")
            outcome(
            outcome([ok], "--ignored")[0] == 2
            outcome([ok], "--pool", "2", "--pool", "3")[0] == 2,
            outcome([some], "--without", str(names_tests))[0] == 2,
            p, status, said, seconds = job.result()
            print(
            print("   (these tests need a calm machine, and run again at the end)")
            print("error: test failed, to rerun pass `%s`" % p["rerun"])
            r = subprocess.run(
            re.search("^given: $", o, re.MULTILINE),
            return [stand_in("busy", '[ "$1" ] && { %s; }; %s' % (second, first))]
            return int(re.search(pattern, pathlib.Path(file).read_text())[1])
            return None
            return outcome([some, plain], "--ignored", str(names_tests))
            return r.returncode, r.stdout
            return {
            s == 0
            s == 0 and "given: --ignored --exact m::a\n" in o,
            s == 0 and "given: --ignored --exact m::a\n" in o,
            s == 0 and "passed alone: " + calm in o and "error:" not in o,
            s == 1
            s == 1
            s == 1 and "it could not be started" in o and "Traceback" not in o,
            s == 2 and "ended with status 3 when asked" in o,
            s, o = outcome(programs)
            status = status or 1
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stop(
            stop(
            stop(
            stop("%s could not be asked for its tests: %s" % (name, e))
            stop("%s names no test under '[%s]'" % (path, name))
            stop("%s:%d: a test's name stands before any line '[PROGRAM]'" % (path, n))
            str(names_tests),
            tell(p, status, said)
            tests = found.setdefault(line[1:-1], [])
            tests.append(line)
            told = "".join(
            took[p["name"]] = round(seconds, 1)
            wrong.append(what)
            {
            }
            }
        "   %d test programs built%s"
        "   %d test programs, %d at a time: %.0f s by the clock; their own times add up to %.0f s"
        "   par_tests.py: %s"
        "--skip does not take unit tests", choose(arts, names, ["a:a"])[1] == ["a:a"]
        "--skip leaves out that package's target alone",
        "--skip that names nothing is reported",
        "each says what runs it again",
        "executable": exe,
        "manifest_path": "/w/%s/Cargo.toml" % pkg,
        "profile": {"test": test},
        "reason": "compiler-artifact",
        "slow-first.txt names each program once",
        "target": {
        "unit tests are shown as cargo shows them",
        # (a name that the program does not know would run nothing)
        # (With --exact a name is matched whole, so it cannot also match a longer name that contains this one.)
        % ("%d case(s) wrong" % len(wrong) if wrong else "its own cases pass")
        % (len(programs), ", without " + " ".join(skips) if skips else "")
        % (len(programs), pool, wall, sum(took.values()))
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
        )
        )
        )
        )
        )
        )
        )
        ):
        ):
        ):
        == "-p a --bin tool",
        [
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        [json.loads(l) for l in made.stdout.splitlines() if l.startswith("{")],
        [p["name"] for p in got] == ["a:a (unit tests)", "b:slow"] and not unmet,
        [p["rerun"] for p in got] == ["-p a --lib", "-p b --test slow"]
        ],
        _, status, said, _ = run_one(p)
        after = stand_in("after", "sleep 0.3; echo ran-after-the-failure")
        and choose([art("a", "tool", "bin")], names, [])[0][0]["rerun"]
        and got[1]["shown"] == "tests/slow.rs",
        arguments = ["--ignored", "--exact", *tests]
        art("a", "a", "bin", test=False),
        art("a", "a", "lib"),
        art("a", "dep", "lib", exe=None),
        art("a", "slow", "test"),
        art("b", "slow", "test"),
        bad = stand_in("bad", "echo broken; exit 101")
        build(sys.argv[2:])
        calm, other = "m::a", "m::b"
        cases()
        choose(arts, names, ["a:gone"])[1] == ["a:gone"],
        def fails(*tests, count=None, second='echo "ok. 1 passed;"; exit 0'):
        def ignored(text):
        def outcome(programs, *more):
        def stand_in(name, body):
        done = subprocess.run(
        done.returncode,
        done.stdout.decode("utf8", "replace"),
        elif status != 0:
        elif tests is None:
        else:
        except (OSError, TypeError):
        except OSError as e:
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect(
        expect("a failing program: status 1", s == 1)
        expect("a name before any program: status 2", ignored("m::a\n")[0] == 2)
        expect("a pool of none: status 2", s == 2)
        expect("an empty list: status 2", s == 2)
        expect("it is named at the end", "TEST PROGRAMS FAILED (1 of 3): p:bad" in o)
        expect("it says how many ran", "   with the 1 ignored test(s) that" in o)
        expect("its output follows a line 'Running'", "     Running tests/ok.rs (" in o)
        expect("one passing program: status 0", s == 0)
        expect("the others still run", "ran-after-the-failure" in o)
        folder = os.path.dirname(m["manifest_path"])
        for job in concurrent.futures.as_completed(
        for l in (HERE / "slow-first.txt").read_text().splitlines()
        for what, programs in (
        free = min(
        gone = [t for t in tests if t not in has]
        gone = dict(ok, program=str(pathlib.Path(d) / "not-there"))
        got[0]["shown"] == "unittests src/lib.rs"
        has = {
        if "ok. %d passed;" % len(p["again"]) not in said:
        if (
        if asked.returncode != 0:
        if gone:
        if is_test and key in skips:
        if l.strip() and not l.startswith("#")
        if line.startswith("[") and line.endswith("]"):
        if not line or line.startswith("#"):
        if not ok:
        if not tests:
        if p is None:
        if second:
        is_test = "test" in target["kind"]
        key = package + ":" + target["name"]
        key=lambda p: listed.index(p["name"]) if p["name"] in listed else len(listed),
        killed = stand_in("killed", "kill -9 $$")
        l.strip()
        len(slow_first()) == len(set(slow_first())) and slow_first(),
        line = line.strip()
        lines = pathlib.Path(path).read_text().splitlines()
        names,
        names_tests = pathlib.Path(d) / "ignored.txt"
        names_tests.write_text("[p:some]\nm::a\n")
        names_tests.write_text("[p:some]\nm::c\n")
        names_tests.write_text("[p:unwell]\nm::a\n")
        not options.get("--pool", "16").isdigit()
        ok = stand_in("ok", 'echo "in $(pwd) at $CARGO_MANIFEST_DIR"')
        or int(options.get("--pool", "16")) < 1
        or len(options) != len(argv) // 2
        or {"--ignored", "--without"} <= set(options)
        p = by_name.get(name)
        p,
        package, target = names[m["manifest_path"]], m["target"]
        passed += p["again"] * (status == 0)
        plain = stand_in("plain", 'echo "plain is given: $*"')
        print(
        print(
        print(
        print(
        print("     Running %s (%s)" % (p["shown"], p["program"]))
        print("   failed beside the others, and passed alone: " + " ".join(passed))
        print("par_tests.py --cases: WRONG: " + w)
        print(said, end="" if said.endswith("\n") else "\n")
        programs += ignored
        programs = json.loads(pathlib.Path(argv[0]).read_text())
        programs,
        programs.append(
        return None
        return None
        return p, 127, "it could not be started: %s\n" % e, 0.0
        run(sys.argv[2:])
        s, o = ignored("# why\n[p:some]\nm::a\n")
        s, o = ignored("[p:some]\nm::ab\n")
        s, o = outcome(
        s, o = outcome([])
        s, o = outcome([bad, after, ok], "--pool", "1")
        s, o = outcome([gone, ok])
        s, o = outcome([killed, ok])
        s, o = outcome([ok])
        s, o = outcome([ok], "--pool", "0")
        s, o = outcome([some], "--pool", "2", "--ignored", str(names_tests))
        s, o = outcome([some], "--without", str(names_tests))
        s, o = outcome(fails(calm))
        second = None if "again" in p else second_run(p, status, said)
        set(options) - {"--pool", "--ignored", "--without"}
        shown = os.path.relpath(target["src_path"], folder)
        skips,
        some = stand_in(
        starts.append(
        stdout=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stop(
        stop(
        stop("%s cannot be read: %s" % (argv[0], e))
        stop("%s cannot be read: %s" % (path, e))
        stop("'cargo metadata' failed")
        stop("cargo built no test program for: " + " ".join(scope))
        stop("the test programs did not build: cargo's messages are above")
        stop("usage: par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...")
        stop("usage: par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...")
        stop(argv[0] + " names no program")
        stop(usage)
        stop(usage)
        stop(usage)
        sys.exit(1)
        sys.stdout.flush()
        tell(p, status, said)
        text=True,
        text=True,
        time.monotonic() - start,
        try:
        try:
        {"reason": "build-finished"},
        }
        },
    """A second start of each program that the file names, with the arguments that run those tests alone."""
    """Stand-ins for test programs: shell scripts."""
    """The program with the arguments that run its failed tests again, if all of them need a calm machine."""
    """The programs to run, from cargo's JSON messages, and the skips that met none. 'names' maps a manifest's path to its package's name."""
    """The tests that the file names under each line '[PROGRAM]'."""
    # (a container may have less than the machine)
    # (only a program that takes a good part of the whole run gains by an early start)
    # (the compiler's own messages go to the terminal as always; only the list of what was built is read)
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
    ):
    ):
    ]
    ]
    arguments = ["--include-ignored", "--test-threads=1", "--exact", *told]
    art = lambda pkg, name, kind, test=True, exe="/x": {
    arts = [
    began, failed, took, again, passed = time.monotonic(), [], {}, [], []
    by_name, starts = {p["name"]: p for p in programs}, []
    count = re.findall(r"(?m)^test result: FAILED\. \d+ passed; (\d+) failed;", said)
    cut = argv.index("--")
    def expect(what, ok):
    def read(file, pattern):
    def tell(p, status, said):
    elif sys.argv[1:2] == ["build"]:
    elif sys.argv[1:2] == ["run"]:
    else:
    env = dict(os.environ, CARGO_MANIFEST_DIR=p["folder"])
    except (OSError, ValueError) as e:
    except OSError as e:
    except OSError as e:
    expect(
    expect(
    expect(
    expect(
    expect(
    expect(
    for m in artifacts:
    for n, line in enumerate(lines, 1):
    for name, tests in sections(path).items():
    for p in again:
    for w in wrong:
    found, tests = {}, None
    free = 1 << 40 if free is None else free << 10
    free = read("/proc/meminfo", r"MemAvailable: +(\d+)")
    got, unmet = choose(arts, names, ["a:slow"])
    if "--" not in argv or not argv or argv[0].startswith("-"):
    if "--ignored" in options:
    if (
    if (
    if any(CALM not in words for words in told.values()):
    if failed:
    if late:
    if len(options) % 2 or any(o != "--skip" for o in options[::2]) or not scope:
    if limit:
    if made.returncode != 0:
    if meta.returncode != 0:
    if names_tests:
    if not argv or len(argv) % 2 == 0:
    if not programs:
    if not programs:
    if passed:
    if status != 101 or count[-1:] != [str(len(told))]:
    if sys.argv[1:] == ["--cases"]:
    if unmet:
    ignored = ignored_tests(programs, names_tests) if names_tests else []
    late = [n for n, s in longest if s > 60 and s > wall / 3 and n not in listed]
    limit = read("/sys/fs/cgroup/memory.max", r"(\d+)")
    listed = slow_first()
    longest = sorted(took.items(), key=lambda x: -x[1])
    made = subprocess.run(
    meta = subprocess.run(
    names = {"/w/a/Cargo.toml": "a", "/w/b/Cargo.toml": "b"}
    names = {p["manifest_path"]: p["name"] for p in json.loads(meta.stdout)["packages"]}
    names_tests = options.get("--ignored") or options.get("--without")
    options = dict(zip(argv[1::2], argv[2::2], strict=False))
    ordered = sorted(
    ours = getattr(os, "sched_getaffinity", None)
    out, options, scope = argv[0], argv[1:cut], argv[cut + 1 :]
    par_tests.py --cases                                                 test this tool on stand-ins; builds nothing
    par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...       build the programs, write what to run to LIST
    par_tests.py run LIST [--pool N] [--ignored FILE | --without FILE]   run them, N at a time
    pathlib.Path(out).write_text(json.dumps(programs, indent=1))
    pool = int(options.get("--pool") or pool_that_fits())
    print(
    print(
    print(
    print("   the longest: " + "; ".join("%s %.0f s" % x for x in longest[:5]))
    print("par_tests.py: " + words, file=sys.stderr)
    processors = len(ours(0)) if ours else os.sysconf("SC_NPROCESSORS_ONLN")
    programs, met = [], set()
    programs, unmet = choose(
    return (
    return [
    return dict(p, arguments=arguments, shown=p["shown"] + ", again", again=list(told))
    return found
    return max(1, min(16, processors // 2, free >> 31))
    return programs, unmet
    return starts
    skips = options[1::2]
    start = time.monotonic()
    sys.exit(1 if wrong else 0)
    sys.exit(2)
    told = dict(re.findall(r"(?ms)^---- (\S+) stdout ----$(.*?)(?=^---- |\Z)", said))
    try:
    try:
    try:
    unmet = sorted(set(skips) - met)
    usage = "usage: par_tests.py run LIST [--pool N] [--ignored FILE | --without FILE]"
    wall = time.monotonic() - began
    with concurrent.futures.ThreadPoolExecutor(pool) as workers:
    with tempfile.TemporaryDirectory() as d:
    wrong = []
    }
"""
"""Runs the workspace's test programs side by side instead of one after another.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
'cargo test' builds every test program and then runs them in a row. When the workspace had 245, the
--ignored also runs single tests that are marked #[ignore], in a second start of their program. FILE holds, under
--skip leaves out one test target (a file under PACKAGE's tests/). One that names no such target is an error:
--without checks FILE in the same way and runs none of its tests, so that a run without them still finds a stale name.
241 of them that print their time took 46 minutes so, on a machine whose 76 processors stood mostly idle. All 245,
A failed program is told in cargo's words too: 'error: test failed, to rerun pass ...'.
a line '[PACKAGE:TARGET]' or '[PACKAGE:LIBRARY (unit tests)]', the whole names of that program's tests, one a line.
A line that starts with '#' is a comment. The program is asked for its ignored tests first. A name that it does not
An assertion that bounds a time or needs free memory may say '[needs a calm machine]' in its message. If a program fails in
and a program with no name under it.
and then let the programs run in the background while it goes on with its other steps.
As under cargo: each program runs in its package's folder, with CARGO_MANIFEST_DIR set to it, and its output
CALM = "[needs a calm machine]"
def build(argv):
def cases():
def choose(artifacts, names, skips):
def ignored_tests(programs, path):
def pool_that_fits():
def run(argv):
def run_one(p):
def second_run(p, status, said):
def sections(path):
def slow_first():
def stop(words):
Exit status: 0, every program passed, at once or in that second run. 1, at least one failed. 2, nothing can be said: wrong usage, the build
failed, a --skip or a line of FILE names nothing, or there is no program to run.
follows a line '     Running PATH (PROGRAM)'. Cargo's other variables (CARGO, CARGO_PKG_NAME and so on) are not set:
HERE = pathlib.Path(__file__).resolve().parent
if __name__ == "__main__":
If it is out of date the run takes longer and says so; nothing is skipped.
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
it would otherwise skip nothing and look as if it had.
list is an error: it would otherwise run nothing and look as if it had passed. So is a program that is not in LIST,
no test of this workspace reads one when it runs; what env!() reads was fixed when the program was built.
Not run here: doc-tests, which are not programs. 'cargo test --doc' runs those.
Otherwise than under cargo: every program runs, also after one has failed, and the failed ones are named
programs named in slow-first.txt, beside this file, start first, in that order. That list only orders the work.
SCOPE is what 'cargo test' takes to say which packages: --workspace, or -p NAME.
sixteen at a time, took nine and a half.
such assertions alone, those tests run once more after all programs have ended, one at a time, and that run decides.
They are two commands so that devloop.sh can build in the foreground, where a build that fails stops it at once,
together at the end. A program's output is printed when it ends, so the order differs from run to run. The
Unless told, 16 run at a time, or fewer on a small machine: half as many as it has processors or GiB of free memory.
