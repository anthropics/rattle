# Rattle CN — GitHub Pages, English and 简体中文

This directory is the whole site. It is static: no build step, no Jekyll, no
Node. `.github/workflows/github-pages.yml` uploads it as a Pages artifact and
deploys it, so a change to any file here is live after the workflow finishes.

- `index.html` — English page (`lang="en"`)
- `zh/index.html` — 简体中文 page (`lang="zh-CN"`)
- `assets/style.css` — one stylesheet for both languages
- `assets/site.js` — the language switcher (remembers the choice, never redirects)
- `assets/logo.svg` — copied from `site/logo.svg`, so this site stays self-contained
- `assets/live-stats.js` — reads `stats.json` in the browser and fills the four numbers
- `stats.json` — the snapshot those numbers come from; rewritten by the workflow

## Rules that keep it working

- **Custom domain.** `CNAME` holds `rattle.fur0.com`, so the published site is
  served there and every absolute URL in the pages, the sitemap and the JSON-LD
  uses `https://rattle.fur0.com/`. Relative asset paths still work: a custom
  domain serves the site from the root, and `./` and `../` resolve the same way.
- **Both pages carry `hreflang` alternates** pointing at each other's absolute URL,
  so a search engine can index either one.
- **No `functions/`, no `_worker.js`, no build script.** The site is what the
  folder holds. If a page needs a number that changes, load it in the browser.

## Deploy

`.github/workflows/github-pages.yml` runs on a push to `main` that touches
`site-pages/` or the workflow itself, and on `workflow_dispatch`. It needs
**Settings → Pages → Build and deployment → Source = GitHub Actions** on the
repository, once: a branch source makes `deploy-pages` fail and fight the
built-in Pages workflow. The custom domain is set in the same place, and `CNAME`
carries the same name.

The `build` job does three things before anything is published:

1. **Preflight** — `CNAME` must be non-empty; `index.html`, `zh/index.html`,
   `assets/style.css` and `assets/site.js` must exist and be non-empty; no page
   may name a `*.github.io` host; and `index.html` must name
   `https://rattle.fur0.com/`. A failure stops the deploy.
2. **Live numbers** — `python3 -B .github/scripts/site_stats.py` rewrites
   `stats.json` from the GitHub API. It never fails the deploy: a number that
   cannot be read must not take the page down with it.
3. **Publish** — `configure-pages`, then `upload-pages-artifact` with
   `path: site-pages`. There is no build step: the folder is the artifact.

The `deploy` job runs `deploy-pages` after that. One deployment at a time, and
never cancelled mid-deploy (`concurrency: github-pages`,
`cancel-in-progress: false`), because a cancelled deploy leaves the deployment
half-written; a newer push waits its turn.

```sh
# local check: serve it the way Pages will
python3 -m http.server 8080 --directory site-pages
# http://localhost:8080/            English
# http://localhost:8080/zh/         简体中文
```

`site/` is a different site — the merged Open Rattle branch's own page, built by
`.github/scripts/build_site.sh` for Cloudflare Pages. This one does not touch it.
