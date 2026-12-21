#!/usr/bin/env python3
"""Refresh site-pages/stats.json from GitHub, for the page's live numbers.

    python3 -B .github/scripts/site_stats.py [OWNER/REPO]

The page's "most active Rattle fork" block reads stats.json in the browser and
says how old the numbers are, so a stale file is visible rather than a lie. This
script rewrites it after a deploy.

Best effort by design: on any failure — no token, a rate limit, an outage, a
repository that moved — it leaves the committed file alone and exits 0. A number
that cannot be read must never fail a deploy, and the committed file is already
a real reading with a real timestamp.
"""
import json
import re
import os
import sys
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "site-pages" / "stats.json"
API = "https://api.github.com"

# The fork whose work this repository carries. Change this one line to measure
# another repository; the page's label follows it.
DEFAULT_REPO = "openrattleorg/rattle"
UPSTREAM = "anthropics/rattle"


def get(url, token):
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "User-Agent": "rattle-pages-stats",
        **({"Authorization": f"Bearer {token}"} if token else {}),
    })
    with urllib.request.urlopen(request, timeout=30) as response:
        body = json.load(response)
        return body, response.headers


def stars(repo, token):
    body, _ = get(f"{API}/repos/{repo}", token)
    return int(body["stargazers_count"])


def contributors(repo, token):
    # One page of one, then read the last page number off the Link header.
    _, headers = get(f"{API}/repos/{repo}/contributors?per_page=1&anon=1", token)
    # The last page number is the count. Read the page= that follows a ? or &,
    # never the one inside per_page=, which comes first in the same URL.
    for part in headers.get("Link", "").split(","):
        if 'rel="last"' in part:
            found = re.search(r"[?&]page=(\d+)", part)
            if found:
                return int(found.group(1))
    return 1


def merged_pull_requests(repo, token):
    body, _ = get(f"{API}/search/issues?q=repo:{repo}+is:pr+is:merged&per_page=1", token)
    return int(body["total_count"])


def commits_ahead(repo, token):
    # Compare the upstream default branch with the fork's, across the fork
    # boundary: the base names its owner, the head is this repository.
    base = UPSTREAM.split("/")[0] + ":main"
    body, _ = get(f"{API}/repos/{repo}/compare/{base}...main", token)
    return int(body["ahead_by"])


def main(argv):
    repo = argv[0] if argv else DEFAULT_REPO
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
    try:
        stats = {
            "repository": repo,
            "commits_ahead": commits_ahead(repo, token),
            "contributors": contributors(repo, token),
            "pull_requests_merged": merged_pull_requests(repo, token),
            "stars": stars(repo, token),
            "updated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
    except (urllib.error.URLError, KeyError, ValueError, TimeoutError) as error:
        print(f"site-stats: leaving {OUT.relative_to(ROOT)} alone ({error})")
        return 0
    OUT.write_text(json.dumps(stats, indent=2) + "\n", encoding="utf-8")
    print(f"site-stats: {repo} — {stats['commits_ahead']} ahead, "
          f"{stats['contributors']} contributors, {stats['pull_requests_merged']} merged PRs, "
          f"{stats['stars']} stars")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
