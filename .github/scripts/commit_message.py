#!/usr/bin/env python3
# Copyright 2026 Rattle CN contributors
# SPDX-License-Identifier: Apache-2.0
"""Enforce Rattle CN's commit message format.

A commit message here is written for someone reading `git log` in five years,
so it has a subject of the form

    <area>: <summary>

where `area` is the part of the tree (`rattle/compiler`, `rattle/logic`,
`docs`, `ci`, `site-pages`, ...) and the summary is a plain sentence in the
imperative or in the project's working language (简体中文 is fine), at most
90 characters. Then a body whose first paragraph starts with `Why:` and says
what was wrong or missing and how it showed up, and then any trailers
(`Fixes #N`, `Reported-by:`, `Tested-by:`, `Assisted-by:`).

The `Why:` paragraph may be left out for areas whose commits are mechanical
by nature (`docs`, `ci`, `site-pages`, `tests`), which is what
`--allow-no-why` defaults to.

    python3 -B .github/scripts/commit_message.py --check            # origin/main..HEAD
    python3 -B .github/scripts/commit_message.py --check --base SHA
    python3 -B .github/scripts/commit_message.py --message-file MSG
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

SUBJECT = re.compile(r"^([a-z0-9][a-z0-9/_-]*): (\S.*)$")
TRAILER = re.compile(r"^[A-Z][A-Za-z-]+: \S")
# The summary must say what changed. These say nothing.
EMPTY = {
    "update", "updated", "fix", "fixed", "fixes", "wip", "misc", "stuff", "changes",
    "cleanup", "clean up", "tidy", "improve", "improved", "more", "minor",
    "更新", "修复", "修改", "改动", "临时", "调整", "优化", "完善", "补充",
}
# Mechanical areas where a `Why:` paragraph is not expected.
NO_WHY_AREAS = {"docs", "ci", "site-pages", "tests", "test"}
MAX_SUBJECT = 90
MAX_LINE = 110


def split(message):
    """Return (subject, body, trailers) of one commit message."""
    lines = message.replace("\r\n", "\n").split("\n")
    while lines and not lines[-1].strip():
        lines.pop()
    subject = lines[0] if lines else ""
    rest = lines[1:]
    while rest and not rest[0].strip():
        rest.pop(0)
    # Trailers are the last paragraph, when every line looks like `Token: value`.
    trailers = []
    if rest:
        last = []
        for line in reversed(rest):
            if not line.strip():
                break
            last.append(line)
        last.reverse()
        # `Why:` looks like a trailer but is the body; never treat it as one.
        if last and all(TRAILER.match(line) and not line.lower().startswith("why:") for line in last):
            trailers = last
            rest = rest[: len(rest) - len(last)]
            while rest and not rest[-1].strip():
                rest.pop()
    return subject, rest, trailers


def problems(subject, body, allow_no_why=NO_WHY_AREAS):
    """Every reason this subject/body is not a Rattle CN commit message."""
    found = []
    match = SUBJECT.match(subject)
    if not match:
        return ["subject must be `<area>: <summary>`, as in `docs: rewrite the guide's first page`"]
    area, summary = match.group(1), match.group(2)
    if len(subject) > MAX_SUBJECT:
        found.append(f"subject is {len(subject)} characters; keep it at most {MAX_SUBJECT}")
    if summary.strip().lower().rstrip(".") in EMPTY:
        found.append(f"summary {summary!r} says nothing; say what changed and why")
    for index, line in enumerate([subject] + list(body), start=1):
        if len(line) > MAX_LINE:
            found.append(f"line {index} is {len(line)} characters; wrap at about 72")
        if line != line.rstrip():
            found.append(f"line {index} has trailing whitespace")
    if not body and area not in allow_no_why:
        found.append("no body; add a paragraph that starts with `Why:`")
    elif body and not body[0].lstrip().lower().startswith("why:"):
        if area not in allow_no_why:
            found.append("the first paragraph of the body must start with `Why:`")
    return found


def commits(base):
    """The commit messages in `base..HEAD`, oldest first, as (sha, message)."""
    out = subprocess.run(
        ["git", "-C", str(ROOT), "log", "--format=%H%x00%B%x00", f"{base}..HEAD"],
        check=True, capture_output=True, text=True,
    ).stdout
    parts = [it for it in out.split("\x00") if it.strip()]
    return [(parts[i], parts[i + 1]) for i in range(0, len(parts) - 1, 2)]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="check a range of commits")
    parser.add_argument("--base", default="origin/main", help="the commit the range starts after")
    parser.add_argument("--message-file", help="check one message file instead of a range")
    parser.add_argument("--allow-no-why", default=",".join(sorted(NO_WHY_AREAS)),
                        help="comma-separated areas whose commits may leave `Why:` out")
    args = parser.parse_args(argv)

    allow = {it.strip() for it in args.allow_no_why.split(",") if it.strip()}
    if args.message_file:
        message = Path(args.message_file).read_text(encoding="utf-8")
        subject, body, _ = split(message)
        found = problems(subject, body, allow)
        for line in found:
            print(f"commit message: {line}")
        return 1 if found else 0
    if not args.check:
        parser.error("choose --check or --message-file")

    try:
        found_any = False
        checked = 0
        for sha, message in commits(args.base):
            checked += 1
            subject, body, _ = split(message)
            for line in problems(subject, body, allow):
                found_any = True
                print(f"{sha[:12]} {subject}\n    {line}")
        if not checked:
            print(f"no commits in {args.base}..HEAD")
        return 1 if found_any else 0
    except subprocess.CalledProcessError as error:
        print(f"git log failed: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())