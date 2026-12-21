# GitHub Pages for this fork — English and 简体中文

This directory is the whole site. It is static: no build step, no Jekyll, no
Node. `.github/workflows/github-pages.yml` uploads it as a Pages artifact and
deploys it, so a change to any file here is live after the workflow finishes.

- `index.html` — English page (`lang="en"`)
- `zh/index.html` — 简体中文 page (`lang="zh-CN"`)
- `assets/style.css` — one stylesheet for both languages
- `assets/site.js` — the language switcher (remembers the choice, never redirects)
- `assets/logo.svg` — copied from `site/logo.svg`, so this site stays self-contained

## Rules that keep it working

- **Relative paths only.** A project site is served at
  `https://<user>.github.io/<repo>/`, so `assets/style.css` and `../assets/style.css`
  are correct and `/assets/style.css` is not.
- **Both pages carry `hreflang` alternates** pointing at each other's absolute URL,
  so a search engine can index either one.
- **No `functions/`, no `_worker.js`, no build script.** The site is what the
  folder holds. If a page needs a number that changes, load it in the browser.

## Deploy

The workflow runs on a push to `main` that touches `site-pages/`. It needs
**Settings → Pages → Source = GitHub Actions** on the repository, once.

```sh
# local check: serve it the way Pages will
python3 -m http.server 8080 --directory site-pages
# http://localhost:8080/            English
# http://localhost:8080/zh/         简体中文
```

`site/` is a different site — the merged Open Rattle branch's own page, built by
`.github/scripts/build_site.sh` for Cloudflare Pages. This one does not touch it.
