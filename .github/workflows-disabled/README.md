# Workflows that are switched off in this fork

GitHub runs every `*.yml` directly under `.github/workflows/`. These files live
one level deeper, so GitHub ignores them. Nothing here is deleted: move a file
back up to switch it on again.

They came from the merged Open Rattle branch and are written for a repository
with outside contributors, a Cloudflare account, and a bot that merges pull
requests. This fork is one person's checkout, so each one either does nothing
here or does something the owner does not want done automatically.

| File | What it does where it came from | Why it is off here |
|---|---|---|
| `automerge.yml` | Every 10 minutes: approves a first-time contributor's CI run, then merges any PR whose every path is ownerless in `.github/CODEOWNERS`, and reconciles `REDTEST-CHECKLIST.yaml` | It merges without a review. On a personal fork that is a way to lose work, not a convenience. The gate it leans on (`.github/scripts/automerge_gate.py`) is still there if you ever want it back |
| `pages.yml` | Builds the merged branch's page (`site/`) for Cloudflare Pages, daily and on every change to `site/` | It never publishes: the Cloudflare secrets live on the maintainer's Mac, not in GitHub. It would burn a runner every day to build a page this fork does not serve. This fork's page is `site-pages/`, deployed by `github-pages.yml` |
| `upstream-sync.yml` | Mondays: merges new commits from `anthropics/rattle` into a branch and opens a PR or an issue | Upstream is frozen at `3237c149`, so it exits with "nothing new" every week. If you ever want a weekly sync, the useful upstream is `openrattleorg/rattle`: change the `git remote add upstream` line and the PR titles |
| `welcome.yml` | Greets a first-time issue or PR, and scans open PRs every 30 minutes for someone to greet | There is no first-time contributor to greet, and the 30-minute scan spends minutes for nothing |
| `claim.yml` | `/claim` and `/release` on an issue, rustbot style | There is nobody to hand issues to |
| `release-stale-claims.yml` | Mondays: unassigns issues labelled `claimed` that have been quiet for 30 days | Same as above, once a week |
| `ci-sweep.yml` | Every 10 minutes: cancels runs nobody is waiting for, so the free-runner queue cannot grow | The queue is one person's pushes. It exists to protect a shared queue that this fork does not fill |

## What stays on

`antt.yml` (the proof gate, about an hour), `trusted-base.yml`, `platforms.yml`,
`x86-run.yml`, `stack-cloud.yml`, `windows-tests.yml`, `slow-kernel.yml`,
`pr-closed.yml`, and this fork's own `github-pages.yml`.

`antt.yml` is the expensive one: it runs on every push to `main`. That is the
price of the project's actual check, and it is the one to shorten first if the
minutes matter more than the gate.

## The other thing that did not fit

`.github/CODEOWNERS` named `@noler-projects` and the `@openrattleorg/core-maintainers`
team as owners. Neither exists in this fork, and GitHub refuses to open a pull
request that names a code owner it cannot find. Every owner is now
`@xiaohuangbo`.
