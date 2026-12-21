































                    ["check", "--allow-holes", "-j", str(a.j), "."],
                    a.antt,
                    ANTT_CACHE_DIR=cache,
                    project,
                "",
                "not read"
                (twin, folder, str(f.relative_to(folder)), cache) for f in files[k::n]
                )
                else "no report",
                ended,
                f for f in folder.rglob("*.antt") if not f.name.endswith(".core.antt")
                f"{folder}:{file}",
                f"{text}, {f'under {flips}' if flips else 'its first reading'}: {why}\n"
                firsts,
                for text, flips, _, why in lost
                if ended in ("exit status 1", "exit status 3")
                lambda folder: first_reading(a.antt, firsts[folder], folder, WHOLE),
                run(
                {k: int(n) for k, n in (part.split("=") for part in line[3].split(";"))}
               A text that is refused or meets a limit before it has a first reading is counted as `not read`
            "".join(
            "\n".join(failed)
            (single, pathlib.Path(folder), file, " ".join(flags).split(), sets, a.cache)
            )
            )
            )
            ),
            + "\nSECOND-READING: a control failed, so nothing else was run"
            [
            ]
            ]
            antt, report, first, folder, words, flips, **variables
            cache = a.out / f"cache-{number}"
            counts.update(
            end="",
            f"SECOND-READING: {len(lost)} run(s) gave no report, or did not read their project whole"
            f"with the lists reversed the controls give {dict(lists)}, not {UNDER_LISTS}"
            f"with their blanks written out the controls give {dict(written)}, not one line `body open` (if the fault this text shows is cured, plant another text)"
            files = sorted(
            for k, (job, *rest) in enumerate(jobs)
            for project in sorted({project_of(f) for f in files}):
            jobs += [
            k.split()[1] for k, n in counts.items() if k.startswith("acted") and not n
            kinds[kind(line)] += 1
            pool.map(
            pool.submit(job, a.antt, a.out / f"run-{k}", *rest)
            second_reading(antt, out / "control", first, folder, WHOLE, "lists")
            twin(antt, out / "control", folder, "Lib.antt", out / "cache")
        ", ".join(
        "ANTT_CACHE_DIR": cache,
        "ANTT_READING_OF": f"{of}." if of else "",
        "ANTT_READING_SHUTS_THE_CACHE": 1,
        "of the controls' declarations all but the one with a hole must be admitted"
        (second_reading, first, folder, WHOLE, flips)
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
        )[0]
        **variables,
        ["info", file],
        ["report", "--allow-holes", *flags, file],
        [words[0], *flags, *words[1:]],
        ]
        ]
        and ("admitted=0;" in said[-1] or "modules stopped=0;" not in said[-1])
        and said[-1].startswith("count")
        antt,
        antt,
        ANTT_CACHE_DIR=cache,
        ANTT_FLIP=on,
        ANTT_READING_IN=first,
        ANTT_READING_REPORT=report,
        ANTT_READING_SHUTS_THE_CACHE=1,
        ANTT_READING_TWIN=scratch,
        description=__doc__,
        done = [
        elif line[4:5] != ["below"]:
        else [f"no report\t{ended}"]
        else f"SECOND-READING clean: {told}"
        f"SECOND-READING moved: {len(read)} line(s) on what a text can read, in {a.out / 'lines.tsv'}; {told}"
        f"the flip `{k.split()[1]}` never acted in the controls"
        failed.append(
        failed.append(
        first.unlink(missing_ok=True)
        folder for folder in file.parents if (folder / "antt-project.json").exists()
        folder,
        folder,
        folder, file, *flags = line.split("\t")
        for flips in EVERY.split(";")
        for flips in EVERY.split(";")
        for flips in sets
        for flips in sets
        for folder, first in firsts.items()
        for k, n in counts.items()
        for line in second_reading(
        for line in second_reading(antt, out / "control", first, empty, WHOLE, flips)
        for line in second_reading(antt, out / "control", first, folder, WHOLE, flips)
        for number, folder in enumerate(a.projects):
        for part in word.split("=")
        for word in flips.split(",")
        formatter_class=argparse.RawDescriptionHelpFormatter,
        if k.startswith("acted") and n <= anyway[k]
        if line[2] == "count":
        if read
        if report.exists()
        if word.startswith("-")
        jobs.append(
        k, n = map(int, a.twin.split("/"))
        kinds, counts = tally(line for line in lines if line[1] == flips)
        line
        line
        line
        line[2] in ("count", "not read")
        lines = [line for it in done for line in it.result()]
        list(
        lists := tally(
        or "none"
        or at_a_limit
        or kind(line).endswith(" shut")
        or line[1] == "lists"
        or line[4:5] == ["below"]
        p.error("--texts and --cache go together")
        part
        print(
        print(
        print(
        print("SECOND-READING: nothing was admitted in any run")
        print("SECOND-READING: the controls passed")
        print(f"{flips}: {dict(kinds) or 'nothing moved'}; {dict(counts)}")
        report.read_text(errors="replace").splitlines()
        report.with_suffix(".first"),
        return "stopped after an hour"
        return 0
        return 2
        return 2
        return 2
        return [
        return [[f"{folder}:{file}", "twin", "not read", ended]]
        return f"exit status {subprocess.run([antt, *words], cwd=folder, env=env, timeout=3600, **quiet).returncode}"
        said.append("no report\tnothing was admitted, or a module stopped")
        text.endswith(":.")
        usage=argparse.SUPPRESS,
        written := tally(
    """The kinds of line, but for those that follow from another; and the sums of the counts."""
    "body open": 1,
    "body shut": 1,
    "body unfoldable": 1,
    "body unfolded": 1,
    "data": 1,
    "fell": 2,
    "record": 1,
    "type": 2,
    "verdict": 1,
    # (a project of which nothing was admitted, or a module stopped, has not been read whole)
    # (some flips act in the prelude too, so the counts are held to those of an empty text)
    # (status 2: the file is no module of the project)
    (a.out / "lines.tsv").write_text("".join("\t".join(line) + "\n" for line in lines))
    (empty / "antt-project.json").write_text('{"name": "empty", "src": "."}')
    (empty / "Lib.antt").write_text("")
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
    ) != UNDER_LISTS:
    ) != {"body open": 1}:
    ):
    )[1]
    ]
    ]
    ]
    ]
    ] * (counts["rows"] != counts["admitted"] + len(EVERY.split(";")))
    a = p.parse_intermixed_args()
    a.out.mkdir(parents=True, exist_ok=True)
    anyway = tally(
    at_a_limit = line[2] in ("verdict", "fell") and "(a limit)" in line[4] + line[5]
    empty = out / "empty"
    empty.mkdir(exist_ok=True)
    ended = first_reading(antt, first, folder, words, **variables)
    ended = run(
    ended = run(
    env = {**os.environ, "ANTT_FLIP": "", **{k: str(v) for k, v in variables.items()}}
    except subprocess.TimeoutExpired:
    failed += [
    failed += [
    failed += [f"with no list reversed, the controls give a line `{k}`" for k in plain]
    first, words = (
    first.unlink()
    first.unlink(missing_ok=True)
    first_reading(antt, first, folder, WHOLE)
    firsts = {folder: a.out / f"first-{k}" for k, folder in enumerate(a.projects)}
    flags = [
    folder, failed, first = HERE / "controls", [], out / "control.first"
    for first in firsts.values():
    for flips in dict.fromkeys(line[1] for line in lines):
    for line in a.texts.read_text().splitlines() if a.texts else []:
    for line in lines:
    idle = (
    if (
    if (
    if (
    if a.twin:
    if bool(a.texts) != bool(a.cache):
    if ended == "exit status 2":
    if failed := controls(a.antt, a.out):
    if lost := [line for line in lines if line[2] == "no report"]:
    if not a.projects and not a.texts:
    if not counts["admitted"]:
    if not first.exists():
    jobs = [
    kinds, counts = collections.Counter(), collections.Counter()
    kinds, counts = tally(line for line in lines if line[1] != "lists")
    lines = [
    of = json.loads((folder / "antt-project.json").read_text()).get("name")
    on = ",".join(word for word in flips.split(",") if not word.startswith("-"))
    p = argparse.ArgumentParser(
    p.add_argument("--cache", type=lambda it: pathlib.Path(it).resolve())
    p.add_argument("--flips", default=EVERY + ";lists")
    p.add_argument("--texts", type=pathlib.Path)
    p.add_argument("--twin")
    p.add_argument("-j", type=int, default=8)
    p.add_argument("antt", type=lambda it: pathlib.Path(it).resolve())
    p.add_argument("out", type=lambda it: pathlib.Path(it).resolve())
    p.add_argument("projects", nargs="*", type=pathlib.Path)
    passed = ", ".join(f"{n} {k}" for k, n in kinds.items()) or "none"
    plain, counts = tally(
    print(
    print("".join("\t".join(line)[:400] + "\n" for line in read[:40]), end="")
    quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
    read = [line for line in lines if is_read(line) and line[2] != "no report"]
    report.unlink(missing_ok=True)
    report.unlink(missing_ok=True)
    return [[text, flips, *line.split("\t")] for line in said]
    return f"{line[2]} {line[5]}" if line[2] in ("body", "undecided") else line[2]
    return failed
    return int(bool(read))
    return kinds, counts
    return lines
    return next(
    return not (
    return run(antt, words, folder, ANTT_READING_OUT=first, **variables)
    return taken(report, f"{folder}:{words[-1]}", flips, ended)
    return taken(scratch, f"{folder}:{file}", "twin", ended)
    said = (
    scratch.unlink(missing_ok=True)
    sets = a.flips.split(";")
    sys.exit(main())
    told = f"{len(jobs)} job(s), {counts['admitted']} of {counts['rows']} declarations admitted over all runs; lines: {passed}; flips that never acted: {idle}"
    try:
    variables = {
    with concurrent.futures.ThreadPoolExecutor(a.j) as pool:
    }
  --flips      sets with ; between, flips with , between; a set may hold flags of antt check, as in --step-limit=100000000
  --texts LIST single texts, a line each: folder, file, flags, with tabs between. Their imports come from DIR, which is not written.
  --twin K/N   each Nth file below the projects' folders, from number K on (the first is 0), is also read with its blanks written out
  PROJECT      a folder with an antt-project.json: it is checked whole, with no cache, plainly and then under each set of flips
"""
"""run.py ANTT OUT [-j N] [--flips SETS] [--twin K/N] [--texts LIST --cache DIR] [PROJECT…]
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# With a tactic's list reversed a text says something else, so these lines must come.
#!/usr/bin/env python3
def controls(antt, out):
def first_reading(antt, first, folder, words, **variables):
def is_read(line):
def kind(line):
def main():
def project_of(file):
def run(antt, words, folder, **variables):
def second_reading(antt, report, first, folder, words, flips, **variables):
def single(antt, report, folder, file, flags, sets, cache):
def taken(report, text, flips, ended):
def tally(lines):
def twin(antt, scratch, folder, file, cache):
EVERY = "nodes,share,cases,faces,waits,leave;alone"
Exit status: 0 nothing moved that a text can read, 1 something did, 2 a control failed or a run gave no report.
HERE = pathlib.Path(__file__).resolve().parent
if __name__ == "__main__":
import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys
README.md beside this file says what the flips and the lines mean. The lines go to OUT/lines.tsv.
Reads each text twice with ANTT, a build with tools/cfg/second-reading.toml, and has the kernel hold the two readings together.
UNDER_LISTS = {
WHOLE = ["check", "--no-cache", "--allow-holes", "-j", "1", "."]
}
