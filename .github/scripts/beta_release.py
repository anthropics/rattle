#!/usr/bin/env python3
"""Plan and describe a beta release: the next version, and the notes.

    python3 -B .github/scripts/beta_release.py plan
    python3 -B .github/scripts/beta_release.py notes DIR VERSION
    python3 -B .github/scripts/beta_release.py checksums DIR

`plan` prints the two lines the workflow writes to its step output:

    version=v0.0.N
    skip=true

The version is never typed by a person. It is one more than the highest
`v0.0.N` already published, so the first release is v0.0.1 and two runs cannot
pick the same number. A run whose commit already has a beta release is skipped:
re-running a workflow, or pushing the same commit twice, must not publish the
same build twice.

`notes` writes the release body. It carries a File / SHA-256 table, the way
HMCL's releases do, so a reader can check what they downloaded instead of
trusting the page that served it.
"""
import hashlib
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# The marker a release carries so a later run can tell that this commit is
# already out. Invisible in the rendered notes.
MARKER = "beta-sha: {sha}"


def gh(*args):
    return subprocess.run(["gh", *args], capture_output=True, text=True, check=True).stdout


def repo():
    return os.environ.get("GH_REPO") or gh("repo", "view", "--json", "nameWithOwner", "--jq", ".nameWithOwner").strip()


def published():
    """Every release body, as one string."""
    out = gh("api", f"repos/{repo()}/releases", "--paginate", "--jq", ".[].body // \"\"")
    return out


def plan():
    sha = os.environ.get("GITHUB_SHA", "").strip()
    if not sha:
        raise SystemExit("beta_release: GITHUB_SHA is not set; run this from a workflow")
    forced = os.environ.get("FORCE", "").strip().lower() in ("true", "1", "yes")
    if not forced and MARKER.format(sha=sha) in published():
        print("skip=true")
        print("version=")
        return
    want = os.environ.get("WANT_VERSION", "").strip()
    if want:
        version = want if want.startswith("v") else "v" + want
    else:
        highest = 0
        for tag in gh("api", f"repos/{repo()}/releases", "--paginate", "--jq", ".[].tag_name").split():
            found = re.fullmatch(r"v0\.0\.(\d+)", tag)
            if found:
                highest = max(highest, int(found.group(1)))
        version = f"v0.0.{highest + 1}"
    print("skip=false")
    print(f"version={version}")


def checksums(directory):
    rows = []
    for path in sorted(Path(directory).iterdir()):
        if not path.is_file():
            continue
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        rows.append((path.name, digest))
    return rows


def notes(directory, version):
    sha = os.environ.get("GITHUB_SHA", "").strip()
    rows = checksums(directory)
    if not rows:
        raise SystemExit(f"beta_release: {directory} holds no files to publish")
    base = f"https://github.com/{repo()}/releases/download/{version}"
    lines = [
        f"**Beta build of `{sha[:12]}`** — {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')}",
        "",
        "Pre-release. Built by the `beta-release` workflow from the commit above;",
        "nothing here is a stable release.",
        "",
        "| File | SHA-256 Checksum |",
        "| --- | --- |",
    ]
    for name, digest in rows:
        lines.append(f"| [{name}]({base}/{name}) | `{digest}` |")
    lines += [
        "",
        "<details>",
        "<summary>How to check a download</summary>",
        "",
        "```sh",
    ]
    for name, digest in rows:
        lines.append(f"echo '{digest}  {name}' | sha256sum -c -")
    lines += [
        "```",
        "",
        "On macOS the same check is `shasum -a 256 -c`; on Windows,",
        "`Get-FileHash -Algorithm SHA256 <file>` prints the same string.",
        "</details>",
        "",
        f"<!-- {MARKER.format(sha=sha)} -->",
        "",
    ]
    return "\n".join(lines)


def main(argv):
    if not argv:
        raise SystemExit(__doc__)
        return 2
    command, rest = argv[0], argv[1:]
    if command == "plan":
        plan()
    elif command == "notes" and len(rest) == 2:
        sys.stdout.write(notes(rest[0], rest[1]))
    elif command == "checksums" and len(rest) == 1:
        for name, digest in checksums(rest[0]):
            print(f"{digest}  {name}")
    else:
        raise SystemExit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
