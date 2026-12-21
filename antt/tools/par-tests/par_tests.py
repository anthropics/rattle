#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Runs the workspace's test programs side by side instead of one after another.

'cargo test' builds every test program and then runs them in a row. When the workspace had 245, the
241 of them that print their time took 46 minutes so, on a machine whose 76 processors stood mostly idle. All 245,
sixteen at a time, took nine and a half.

    par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...       build the programs, write what to run to LIST
    par_tests.py run LIST [--pool N] [--ignored FILE | --without FILE]   run them, N at a time
    par_tests.py --cases                                                 test this tool on stand-ins; builds nothing

SCOPE is what 'cargo test' takes to say which packages: --workspace, or -p NAME.

They are two commands so that devloop.sh can build in the foreground, where a build that fails stops it at once,
and then let the programs run in the background while it goes on with its other steps.

As under cargo: each program runs in its package's folder, with CARGO_MANIFEST_DIR set to it, and its output
follows a line '     Running PATH (PROGRAM)'. Cargo's other variables (CARGO, CARGO_PKG_NAME and so on) are not set:
no test of this workspace reads one when it runs; what env!() reads was fixed when the program was built.
A failed program is told in cargo's words too: 'error: test failed, to rerun pass ...'.
Otherwise than under cargo: every program runs, also after one has failed, and the failed ones are named
together at the end. A program's output is printed when it ends, so the order differs from run to run. The
programs named in slow-first.txt, beside this file, start first, in that order. That list only orders the work.
If it is out of date the run takes longer and says so; nothing is skipped.
Unless told, 16 run at a time, or fewer on a small machine: half as many as it has processors or GiB of free memory.
An assertion that bounds a time or needs free memory may say '[needs a calm machine]' in its message. If a program fails in
such assertions alone, those tests run once more after all programs have ended, one at a time, and that run decides.
Not run here: doc-tests, which are not programs. 'cargo test --doc' runs those.

--skip leaves out one test target (a file under PACKAGE's tests/). One that names no such target is an error:
it would otherwise skip nothing and look as if it had.

--ignored also runs single tests that are marked #[ignore], in a second start of their program. FILE holds, under
a line '[PACKAGE:TARGET]' or '[PACKAGE:LIBRARY (unit tests)]', the whole names of that program's tests, one a line.
A line that starts with '#' is a comment. The program is asked for its ignored tests first. A name that it does not
list is an error: it would otherwise run nothing and look as if it had passed. So is a program that is not in LIST,
and a program with no name under it.
--without checks FILE in the same way and runs none of its tests, so that a run without them still finds a stale name.

Exit status: 0, every program passed, at once or in that second run. 1, at least one failed. 2, nothing can be said: wrong usage, the build
failed, a --skip or a line of FILE names nothing, or there is no program to run.
"""

import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
CALM = "[needs a calm machine]"


def stop(words):
    print("par_tests.py: " + words, file=sys.stderr)
    sys.exit(2)


def choose(artifacts, names, skips):
    """The programs to run, from cargo's JSON messages, and the skips that met none. 'names' maps a manifest's path to its package's name."""
    programs, met = [], set()
    for m in artifacts:
        if (
            m.get("reason") != "compiler-artifact"
            or not m.get("executable")
            or not m.get("profile", {}).get("test")
        ):
            continue
        folder = os.path.dirname(m["manifest_path"])
        package, target = names[m["manifest_path"]], m["target"]
        is_test = "test" in target["kind"]
        key = package + ":" + target["name"]
        if is_test and key in skips:
            met.add(key)
            continue
        shown = os.path.relpath(target["src_path"], folder)
        programs.append(
            {
                "name": key if is_test else key + " (unit tests)",
                "shown": shown if is_test else "unittests " + shown,
                "rerun": "-p %s %s"
                % (
                    package,
                    "--test " + target["name"]
                    if is_test
                    else "--bin " + target["name"]
                    if "bin" in target["kind"]
                    else "--lib",
                ),
                "program": m["executable"],
                "folder": folder,
            }
        )
    unmet = sorted(set(skips) - met)
    return programs, unmet


def build(argv):
    if "--" not in argv or not argv or argv[0].startswith("-"):
        stop("usage: par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...")
    cut = argv.index("--")
    out, options, scope = argv[0], argv[1:cut], argv[cut + 1 :]
    if len(options) % 2 or any(o != "--skip" for o in options[::2]) or not scope:
        stop("usage: par_tests.py build LIST [--skip PACKAGE:TARGET]... -- SCOPE...")
    skips = options[1::2]
    meta = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        stdout=subprocess.PIPE,
        text=True,
    )
    if meta.returncode != 0:
        stop("'cargo metadata' failed")
    names = {p["manifest_path"]: p["name"] for p in json.loads(meta.stdout)["packages"]}
    # (the compiler's own messages go to the terminal as always; only the list of what was built is read)
    made = subprocess.run(
        [
            "cargo",
            "test",
            *scope,
            "--no-run",
            "--message-format=json-render-diagnostics",
        ],
        stdout=subprocess.PIPE,
        text=True,
    )
    if made.returncode != 0:
        stop("the test programs did not build: cargo's messages are above")
    programs, unmet = choose(
        [json.loads(l) for l in made.stdout.splitlines() if l.startswith("{")],
        names,
        skips,
    )
    if unmet:
        stop(
            "--skip names no test target that was built (renamed or removed?): "
            + " ".join(unmet)
            + ". In devloop.sh these come from the list LANDING_SKIP at its top: correct it there."
        )
    if not programs:
        stop("cargo built no test program for: " + " ".join(scope))
    pathlib.Path(out).write_text(json.dumps(programs, indent=1))
    print(
        "   %d test programs built%s"
        % (len(programs), ", without " + " ".join(skips) if skips else "")
    )


def slow_first():
    return [
        l.strip()
        for l in (HERE / "slow-first.txt").read_text().splitlines()
        if l.strip() and not l.startswith("#")
    ]


def pool_that_fits():
    def read(file, pattern):
        try:
            return int(re.search(pattern, pathlib.Path(file).read_text())[1])
        except (OSError, TypeError):
            return None

    free = read("/proc/meminfo", r"MemAvailable: +(\d+)")
    free = 1 << 40 if free is None else free << 10
    # (a container may have less than the machine)
    limit = read("/sys/fs/cgroup/memory.max", r"(\d+)")
    if limit:
        free = min(
            free, limit - (read("/sys/fs/cgroup/memory.stat", r"anon (\d+)") or 0)
        )
    ours = getattr(os, "sched_getaffinity", None)
    processors = len(ours(0)) if ours else os.sysconf("SC_NPROCESSORS_ONLN")
    return max(1, min(16, processors // 2, free >> 31))


def second_run(p, status, said):
    """The program with the arguments that run its failed tests again, if all of them need a calm machine."""
    told = dict(re.findall(r"(?ms)^---- (\S+) stdout ----$(.*?)(?=^---- |\Z)", said))
    count = re.findall(r"(?m)^test result: FAILED\. \d+ passed; (\d+) failed;", said)
    if status != 101 or count[-1:] != [str(len(told))]:
        return None
    if any(CALM not in words for words in told.values()):
        return None
    arguments = ["--include-ignored", "--test-threads=1", "--exact", *told]
    return dict(p, arguments=arguments, shown=p["shown"] + ", again", again=list(told))


def run_one(p):
    env = dict(os.environ, CARGO_MANIFEST_DIR=p["folder"])
    start = time.monotonic()
    try:
        done = subprocess.run(
            [p["program"], *p.get("arguments", [])],
            cwd=p["folder"],
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
    except OSError as e:
        return p, 127, "it could not be started: %s\n" % e, 0.0
    return (
        p,
        done.returncode,
        done.stdout.decode("utf8", "replace"),
        time.monotonic() - start,
    )


def sections(path):
    """The tests that the file names under each line '[PROGRAM]'."""
    found, tests = {}, None
    try:
        lines = pathlib.Path(path).read_text().splitlines()
    except OSError as e:
        stop("%s cannot be read: %s" % (path, e))
    for n, line in enumerate(lines, 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            tests = found.setdefault(line[1:-1], [])
        elif tests is None:
            stop("%s:%d: a test's name stands before any line '[PROGRAM]'" % (path, n))
        else:
            tests.append(line)
    return found


def ignored_tests(programs, path):
    """A second start of each program that the file names, with the arguments that run those tests alone."""
    by_name, starts = {p["name"]: p for p in programs}, []
    for name, tests in sections(path).items():
        p = by_name.get(name)
        if p is None:
            stop(
                "%s names the program '%s', which is not among those to run (renamed or removed?)"
                % (path, name)
            )
        if not tests:
            # (given no name, the program would run every ignored test it has)
            stop("%s names no test under '[%s]'" % (path, name))
        try:
            asked = subprocess.run(
                [p["program"], "--list", "--ignored", "--format", "terse"],
                cwd=p["folder"],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                text=True,
            )
        except OSError as e:
            stop("%s could not be asked for its tests: %s" % (name, e))
        if asked.returncode != 0:
            stop(
                "'%s' ended with status %d when asked for its tests with --list; its messages are above"
                % (name, asked.returncode)
            )
        has = {
            l[: -len(": test")]
            for l in asked.stdout.splitlines()
            if l.endswith(": test")
        }
        gone = [t for t in tests if t not in has]
        if gone:
            stop(
                "%s names tests that '%s' does not list as ignored (renamed, removed, or without #[ignore]?): %s"
                % (path, name, " ".join(gone))
            )
        # (With --exact a name is matched whole, so it cannot also match a longer name that contains this one.)
        arguments = ["--ignored", "--exact", *tests]
        starts.append(
            dict(
                p,
                name=name + " --ignored",
                shown=p["shown"] + " --ignored",
                tests=len(tests),
                arguments=arguments,
                rerun=" ".join([p["rerun"], "--", *arguments]),
            )
        )
    return starts


def run(argv):
    usage = "usage: par_tests.py run LIST [--pool N] [--ignored FILE | --without FILE]"
    if not argv or len(argv) % 2 == 0:
        stop(usage)
    options = dict(zip(argv[1::2], argv[2::2], strict=False))
    if (
        set(options) - {"--pool", "--ignored", "--without"}
        or {"--ignored", "--without"} <= set(options)
        or len(options) != len(argv) // 2
    ):
        stop(usage)
    if (
        not options.get("--pool", "16").isdigit()
        or int(options.get("--pool", "16")) < 1
    ):
        stop(usage)
    pool = int(options.get("--pool") or pool_that_fits())
    try:
        programs = json.loads(pathlib.Path(argv[0]).read_text())
    except (OSError, ValueError) as e:
        stop("%s cannot be read: %s" % (argv[0], e))
    if not programs:
        stop(argv[0] + " names no program")
    names_tests = options.get("--ignored") or options.get("--without")
    ignored = ignored_tests(programs, names_tests) if names_tests else []
    if "--ignored" in options:
        programs += ignored
    listed = slow_first()
    ordered = sorted(
        programs,
        key=lambda p: listed.index(p["name"]) if p["name"] in listed else len(listed),
    )
    began, failed, took, again, passed = time.monotonic(), [], {}, [], []

