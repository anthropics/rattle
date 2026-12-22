























































                            f"{d['status']} {e.get('kind', '')}: {e.get('message', '')}"
                            self.name[j] for j in self.needs[i] if j in self.out
                            why = "uses what was refused"
                        "antt refused something outside the translated modules, or reached a limit",
                        )
                        )
                        3,
                        e = (d["errors"] or [{}])[0]
                        if d["status"] == "skipped":
                        keep.append(k)
                        self.out[i] = "uses " + next(
                        self.refuse(m, d.get("span"), why)
                        why = (
                    "modules import each other in a circle, at or below "
                    )
                    + todo[0].name,
                    3,
                    3,
                    continue
                    continue
                    else:
                    f"\n-- {labels[len(found)]}\n{''.join(body)}{recent[-1]}{line}"
                    f"antt couldn't write {x['name']} to the cache; is the disk full?",
                    f"antt gave no report (exit status {r.returncode}): {r.stderr[-300:]}"
                    f"{k - first} modules of the library, {size / 1e6:.0f} MB, {time.time() - t:.0f} s"
                    f.writelines(f"pub mod {k}\n" for k in sorted(kids))
                    fail(
                    fail(3, f"two drafts have the name {names[0]}")
                    fail(r.returncode if r.returncode == 2 else 3, "antt can't run")
                    fail(status_of(r.returncode), f"antt didn't accept {where}")
                    if d["status"] != "admitted":
                    if self.out.keys().isdisjoint(self.needs[i]):
                    order.append(m)
                    print(r.stdout[-2000:] + r.stderr[-2000:])
                    seen.add(m)
                    self.lean.append(lean)
                    self.name.append(name)
                    self.out[len(self.name)] = "not translated"
                    self.refuse(m, span, "stopped: " + stop["message"])
                    self.refuse(modules[0], None, "no report: " + r.stderr[-200:])
                    self.wanted.add(len(self.name))
                    span = stop.get("matter", {}).get("opened_at") or stop.get("span")
                    todo += [(m, True), *((x, False) for x in sorted(imports[m]))]
                    where = f"the library, between {order[first]} and {m}"
                (self.top / "src/All.antt").write_text(uses, "utf-8")
                )
                )
                )
                )
                )
                body = [x for x in recent if x.startswith(heads)]
                by.setdefault(home, set()).add(" as ".join([*there, name]))
                doc = json.loads(r.stdout)
                elif m not in seen:
                f = next(files, None)
                f"{len(modules)} modules, {size:.0f} MB, {time.time() - t:.0f} s: {len(self.out) - before} refused"
                f"{self.lean[i]}\t{self.name[i]}\t{self.out[i]}\n" for i in out
                f.close()
                f.write(line)
                fail(
                fail(
                fail(3, f"a draft may not have this module name: {name!r}")
                fail(3, f"{run.file(m.name)} has fewer declarations than drafts")
                first, size = k, 0
                for d in x["declaration_reports"]:
                found.add(next((h for h in heads if h in files), None))
                found.append(
                group = (x for x in order[first:k] if not (x + ".").startswith(private))
                group, size = [], 0
                half = len(modules) // 2
                heads = (".".join(parts[:k]) for k in range(len(parts), 0, -1))
                heads = (f'{named}" = ', f'{named}ᵖ" = ', f'{named}ᵖ.@unfolding" = ')
                i = len(self.name)
                ids.update((n, i) for n in names)
                if doc["verdict"] not in ("accepted", "accepted:with-axioms"):
                if done:
                if i in self.wanted and i not in self.out:
                if len(modules) == 1:
                if name not in drafted:
                if not ids.keys().isdisjoint(names):
                if not m or not x["name"].startswith(LIB + "."):
                if r.returncode == 2 or not any(m.kept for m in modules):
                if r.returncode:
                if stop and not stop.get("import_refused"):
                items = line.split()[1]
                jobs.append(m)
                m = self.modules.get(x["name"].removeprefix(LIB + "."))
                m, done = todo.pop()
                m.ids.append(i)
                m.kept = keep
                m.level = level
                named = recent[-1].split(" : ", 1)[1].strip()[:-1]
                needs.append(uses)
                path = self.file(name or "Lib")
                path.parent.mkdir(parents=True, exist_ok=True)
                print(f"  {self.lean[i] or self.name[i]}: {self.out[i][:150]}")
                r = self.antt(self.top, "check")
                return
                return self.batch(modules[half:])
                say(
                say(
                self.batch(modules[:half])
                self.home.append(name)
                self.kids.setdefault(".".join(parts[:k]), set()).add(parts[k])
                self.lean.append(lean)
                self.name.append(names[0])
                self.out[i] = "not translated"
                self.size.append(size)
                stop = x.get("stopped")
                t = time.time()
                uses = "".join(f"from {BASE}.{x} use\n" for x in group)
                with open(path, "a", encoding="utf-8") as f:
                yield group
            ".".join(p.relative_to(src).with_suffix("").parts): p
            "reals": str(antt / "lib/reals"),
            "reals_classical": str(antt / "lib/reals-classical"),
            # --allow-holes lets one run report every refusal. The last checks allow no holes.
            (m.path, self.file(m.name), sorted(self.kids.get(m.name, ())), m.kept)
            (self.top / "src/All.antt").write_text(uses, "utf-8")
            )
            )
            base = TOP / "tools/translate/base/src"
            before, t = len(self.out), time.time()
            call, cwd=folder, env=self.env, capture_output=True, text=True
            clear(folder)
            clear(self.work / "coded")
            clear(self.work / "library")
            except ValueError:
            f = x["checked_file"]
            f"and {len(out) - first} more use those ({self.work}/left-out.tsv)"
            f"{kept} are kept; {first} weren't translated or were refused, "
            f.writelines(
            fail(3 if limit else 1, "not proved: " + (", ".join(lost[:20]) or "all"))
            fail(3, "the drafts don't have each name once: " + ", ".join(names))
            fail(3, f"there are no drafts in {work}/out/draft")
            fail(status_of(r.returncode), f"antt didn't accept {folder}")
            for i in list(self.out)[before : before + 5]:
            for k in range(len(parts)):
            for k, i in enumerate(m.ids):
            for lean, _, _, name in (row.rstrip("\n").split("\t") for row in f):
            for m in jobs
            for m in ready:
            for names, lean, size, uses in rows:
            for p in src.rglob("*.antt")
            for parts in (p.split(".") for p in paths):
            for x in doc["modules"]:
            found = [ids.get(n, -1) for n in uses.split("\n")] if uses else []
            found = f["found"] in ("held", "stands-as-judged")
            found = set()
            group.append(m)
            if admitted[f"{LIB}.{m.name}"] < len(m.kept):
            if f:
            if f["in_part"] or not (found or f["wrote"] == "a-checked-file"):
            if group and size + own > BATCH:
            if home not in ("Prim", f"{LIB}.{module}"):
            if keep != m.kept:
            if len(self.out) == before:
            if line.startswith("-- it rests on"):
            if line.startswith("checked: "):
            if line.startswith(("-- it rests on", "native extensions enabled")):
            if name not in self.modules:
            if not plain or name in self.modules:
            if not ready:
            if not self.size[i] or -1 in found:
            if size > BATCH or k == len(order):
            keep = []
            level += 1
            level[m] = 1 + max((level.get(x, 0) for x in imports[m]), default=0)
            limit = any("ResourceLimit" in w or "no report" in w for w in why)
            m = self.modules[name] = Module(path, name, imports)
            m.imports = [self.modules[x] for x in m.imports if x in self.modules]
            m.starts = starts
            needs[i] = None
            new = [j for j in self.needs[todo.pop()] if j not in seen]
            own = sum(self.size[m.ids[k]] for k in m.kept)
            parts = name.split(".")
            plain = re.fullmatch(r"(?i)(?!base\b|lib$)[\w'-]+(\.[\w'-]+)*", name)
            print(r.stdout[-2000:] + r.stderr[-2000:])
            r = self.antt(folder, "check")
            r = self.antt(self.top, "report", "--allow-holes")
            ready = [m for m in todo if all(x.level is not None for x in m.imports)]
            recent.append(line)
            return found - {None}
            run.batch(group)
            run.library()
            say(
            say(f"{len(run.wanted)} declarations in {len(run.order)} modules")
            seen.update(new)
            self.below = {**self.mounts, "coded": str(work / "coded")}
            self.count_failures()
            self.mounts = {**self.mounts, BASE: str(work / "library")}
            self.mounts |= self.reals | {"solver": str(antt / "lib/solver")}
            self.needs.append(array("i", (j for j in found if j not in (i, -1))))
            self.out.setdefault(m.ids[k], " ".join(why.split())[:300])
            self.project(self.work / "coded", "coded", {"std": self.mounts["std"]})
            self.project(self.work / "library", BASE, self.below)
            self.renew(self.order)
            shutil.copy(base / "Base.antt", self.tree / "src")
            shutil.copy(TOP / "grh/over" / name, folder / "src")
            shutil.copytree(base / "Base", self.tree / "src/Base")
            shutil.copytree(TOP / "coded/src", self.work / "coded/src")
            shutil.copytree(TOP / "src", self.work / "library/src")
            size += files[m].stat().st_size
            size += own
            size = sum(self.size[m.ids[k]] for m in modules for k in m.kept) / 1e6
            todo += new
            todo = [(root, False)]
            todo = [m for m in todo if m.level is None]
            try:
            uses = "".join(f"from {LIB}.{m.name} use\n" for m in modules)
            while todo:
            why = self.out.values()
        """A new tree and an empty cache: the base or a copy of the library, the modules that hold only others, then the drafts."""
        """Checks the folder with no holes, and makes sure that antt-core will find each module in the cache.
        """Checks the modules of the library that the drafts need, or all of them, each after those that it imports."""
        """Checks the modules until antt refuses nothing of what is kept."""
        """Counts what the translator gave up on and wrote no draft for."""
        """Keeps what the roots need."""
        """Leaves out the declaration at this place, or the whole module if the place is in none."""
        """Leaves out what uses something left out, and writes the modules that change. The modules come in order of imports."""
        """Lists what is left out, and fails if that has something that was asked for. Gives the count in words."""
        # A private module can't be imported from outside. It is checked with its parent.
        # The library must check under antt's default step limit, as it does for its users.
        # The other statements mention definitions of the library that are too large for antt-core to print.
        (folder / "antt-project.json").write_text(json.dumps({**doc, "axioms": AXIOMS}))
        (self.top / "src").mkdir()
        (self.top / "src/Lib.antt").write_text("pub mod All\n")
        (self.tree / "src").mkdir(parents=True)
        (self.tree / "src/Lib.antt").write_text("" if OVER else "pub mod Base\n")
        )
        )
        ]
        admitted = run.last(run.tree)
        admitted = run.last(work / "coded") | run.last(work / "library")
        call = ["antt", command, *LIMITS, *([] if OVER else STEPS), *flags, "src"]
        clear(folder)
        clear(folder)
        counts = [n for m, n in admitted.items() if m.split(".")[0] in (BASE, "coded")]
        def modules(paths):
        del files["Lib"]
        doc = json.loads(r.stdout)
        doc = {"name": name, "mounts": mounts, "native-extensions": EXTENSIONS}
        drafted = set(self.name)
        drafts = self.pool.map(named, [self.file(m) for m in self.modules])
        else:
        f"PASSED: {passed}; each kernel checked {items} items. "
        f"The axioms and statements, with all that they mention, are in {work}/statements"
        fail(1, "a theorem rests on the axiom ac, which is there for eps_exists")
        fail(1, "grh doesn't have the type that grh/src/Statement.antt states")
        fail(1, "the axiom eps doesn't have the type that eps_exists justifies")
        fail(3, "check.py stopped at the error above")
        fail(3, "two of the names have one translation")
        fail(status_of(status), "antt-core didn't pass")
        files = {
        first = sum(not self.out[i].startswith("uses ") for i in out)
        first, size = 0, 0
        folder = self.work / "bridge"
        folder = self.work / "examples"
        folder.mkdir(parents=True, exist_ok=True)
        for folder in (self.tree, self.top, self.cache):
        for group in () if ALONE else run.batches():
        for i, uses in enumerate(needs):
        for k in gone:
        for k, m in enumerate(order, 1):
        for line in p.stdout:
        for m in modules:
        for m in order:
        for m in run.order:
        for m in self.modules.values():
        for m in self.order:
        for m, starts in zip(jobs, self.pool.map(write, work), strict=True):
        for name in ("Facts.antt", "Riemann.antt") if OVER else ():
        for name in self.modules:
        for name, home, *there in ds[k]["uses"] + ds[k]["term_uses"]:
        for name, kids in self.kids.items():
        for path, name, rows, imports in self.pool.map(index, files):
        for root in sorted({*roots, "Base.Choice"}):
        for x in doc["modules"]:
        found = dict(zip(files, found, strict=True))
        found = self.pool.map(named, files.values(), chunksize=50)
        Gives the number of admitted declarations by module."""
        gone = [m.kept[k]] if k >= 0 else m.kept
        group, size = [], 0
        ids, needs = {}, []
        if lost or len(out) == len(self.wanted):
        if not (run.name or ALONE):
        if not ALONE:
        if not roots:
        if OVER:
        if OVER:
        if OVER:
        if r.returncode:
        if sorted(run.lean[i] for i in roots) != sorted(names):
        imports = {m: modules(x[0]) - {m} | kids[m] for m, x in found.items()}
        imports.update(u[1][len(LIB) + 1 :] for u in made)
        jobs = []
        k = bisect.bisect_right(m.starts, span["start"][0]) - 1 if span else -1
        kept = f"{len(self.wanted) - len(out)} of {len(self.wanted)} declarations"
        kids = {m: {f"{m}.{k}" for k in x[1]} & files.keys() for m, x in found.items()}
        level = 0
        level = {}
        line += t.count("\n") + 2
        lost = [self.lean[i] for i in (out if whole else roots) if i in self.out]
        made = [u for u in uses if not u[1].startswith(BASE + ".Base.")]
        mounts = {**self.mounts, **self.reals, LIB: str(self.tree)}
        names = [d["name"], *d.get("names", [])]
        open(folder / f"{x}.txt", "w", encoding="utf-8") for x in ["axioms", *labels]
        order, seen = [], set()
        order.sort(key=lambda m: level[m])
        out = sorted(i for i in self.out if i in self.wanted)
        passed = f"{sum(counts)} declarations in {len(counts)} modules of the library"
        passed = run.tally(roots, whole)
        print("By the translator's count, which isn't checked:\n" + held)
        print(__doc__, file=sys.stderr)
        private = tuple(k + "." for ks in kids.values() for k in ks)
        r = self.antt(folder, "report")
        return 2
        return d["sig"]
        return folder
        return folder
        return json.loads(next(f))["module"], [json.loads(line) for line in f]
        return kept
        return self.tree / "src" / (name.replace(".", "/") + ".antt")
        return subprocess.run(
        return True
        return {x["name"]: x["counts"]["admitted"] for x in doc["modules"]}
        roots = [i for i, n in enumerate(run.lean) if n in names]
        roots = files if ALONE else modules(p for x in drafts for p in x[0])
        rows.append((names, d["lean"], size, "\n".join({u[0] for u in made})))
        run = Run(work, antt, pool)
        run.last(run.bridge())
        run.last(run.examples())
        run.lay()
        run.load([] if ALONE else sorted((work / "out/draft").glob("*.jsonl")))
        run.narrow(roots or range(len(run.name)))
        say(
        say(f"antt report {folder}, over this run's cache: exit status {r.returncode}")
        seen, todo = set(roots), list(roots)
        self.env = {**os.environ, "ANTT_CACHE_DIR": str(self.cache), "TERM": "dumb"}
        self.ids, self.kept, self.starts, self.level = [], None, [], None
        self.kids = {}
        self.modules, self.out = {}, {}  # out: what is left out, and why
        self.mounts = {"std": str(antt / "lib"), "native": str(antt / "lib/native")}
        self.name, self.lean, self.size, self.home, self.needs = [], [], [], [], []
        self.order = sorted(self.modules.values(), key=lambda m: (m.level, m.name))
        self.path, self.name, self.imports = path, name, imports
        self.project(folder, "bridge", mounts)
        self.project(folder, "examples", self.mounts)
        self.project(self.top, "top", {**self.mounts, LIB: str(self.tree)})
        self.project(self.tree, LIB, self.mounts)
        self.reals = {
        self.renew(self.order)
        self.tree, self.top, self.cache = work / "tree", work / "top", work / "cache"
        self.wanted = seen
        self.work, self.pool = work, pool
        shown = {n: x for n, x in shown.items() if x in ("eps_exists", "Final.grh")}
        shown["bridge.Riemann.grh"] = "grh"
        shutil.copytree(TOP / "examples/src", folder / "src")
        shutil.copytree(TOP / "grh/src", folder / "src")
        shutil.rmtree(folder)
        size = len(text.encode()) if text else 0
        src = self.work / "library/src"
        starts.append(line)
        sys.exit(main(sys.argv[1:]))
        text = text_of(d) if compares(d) else None
        texts.append(text_of(ds[k]))
        todo = list(self.modules.values())
        traceback.print_exc()
        uses = [u for u in d["uses"] + d["term_uses"] if u[1].startswith(LIB + ".")]
        while todo:
        while todo:
        while True:
        with open(self.work / "left-out.tsv", "w", encoding="utf-8") as f:
        with open(self.work / "out/fail.tsv", encoding="utf-8") as f:
        work = [
        yield group
        }
        }
    """False if the draft held-type-X doesn't list the library's X among its uses: a test for slips.
    """Our exit status for a run of antt or antt-core that didn't pass."""
    """Runs antt-core, and files its output: the axioms, then one file for each label.
    """The declaration's text, or None if the translator gave no body."""
    """The module's name, and its declarations in order."""
    """The paths into the library that the file mentions, and its private child modules."""
    """Writes one module with the declarations that are kept. Gives the first line of each."""
    (work / "left-out.tsv").unlink(missing_ok=True)
    )
    )
    A numeric X stands for a row of port/base/NAMES.tsv and isn't tested."""
    args = args[OVER:]
    axioms = (work / "statements/axioms.txt").read_text("utf-8")
    BATCH = int(os.environ.get("BATCH_MB") or 400) * 10**6
    body = d.get("term") or d.get("body")
    by, texts = {}, []
    call += ["--allow-axioms", ",".join(AXIOMS)]
    call += ["--arena-nodes", "1073741823", "--allow-native-ext", ",".join(EXTENSIONS)]
    call += [x for n in shown for x in ("--show", n)] + [str(run.cache)]
    call = ["antt-core", "--kernel", "both", *LIMITS, *STEPS]
    clear(work / "statements")
    def __init__(self, path, name, imports):
    def __init__(self, work, antt, pool):
    def antt(self, folder, command, *flags):
    def batch(self, modules):
    def batches(self):
    def bridge(self):
    def count_failures(self):
    def examples(self):
    def file(self, name):
    def last(self, folder):
    def lay(self):
    def library(self):
    def load(self, files):
    def narrow(self, roots):
    def project(self, folder, name, mounts):
    def refuse(self, m, span, why):
    def renew(self, modules):
    def tally(self, roots, whole):
    else:
    except Exception:
    f, found, recent, line, items = next(files), [], deque(maxlen=40), "", ""
    files = (
    folder.mkdir()
    for d in ds:
    for k in keep:
    for t in texts:
    Gives the exit status, the last line, the number of items, and for each label the theorem with the definition that its type names."""
    head += [f"from {m} use {', '.join(sorted(by[m]))}" for m in sorted(by)]
    head = [f"pub mod {k}" for k in kids]
    held = (work / "held.txt").read_text("utf-8") if OVER and whole else ""
    if "Final.grh" in names and GRH not in found[-1]:
    if "Final.grh" in names:
    if ALONE:
    if any(AXIOMS[0] in x.splitlines()[-1] for x in found[1:]):
    if d["kind"] in ("data", "text"):
    if EPS not in axioms or EPS_EXISTS not in found[0] or 'eps"' in found[0]:
    if folder.exists():
    if held:
    if len(args) < 2 or (ALONE and len(args) > 2):
    if len(shown) != 1 + len(roots):
    if OVER:
    if status or last != "passed\n" or len(found) != len(shown):
    if x == d["name"] or x.isdigit():
    JOBS = int(os.environ.get("JOBS") or len(os.sched_getaffinity(0)))
    labels = list(shown.values())
    line, starts = len(head) + 2, []
    module, ds = draft(path)
    module, ds = draft(path)
    names = [] if whole else names
    path, target, kids, keep = job
    paths = re.findall(rf"(?<![\w.'-]){BASE}\.([^\s(){{}}⦃⦄,;]+)", text)
    print(
    print("".join(found))
    print("FAILED: " + text, flush=True)
    print("JOBS and BATCH_MB must be whole numbers", file=sys.stderr)
    print(f"[{time.time() - START:.0f} s] {text}", flush=True)
    return 0
    return any(u[0] == x and u[1].startswith(BASE + ".") for u in uses)
    return code if code in (1, 2) else 3
    return d["sig"] + "\n" + body if body else None
    return p.returncode, line, items, found
    return path, module, rows, imports - {module}
    return set(paths), re.findall(r"^mod (\S+)$", text, re.M)
    return starts
    rows, imports = [], set()
    say(f"antt-core, the check with no elaborator, ended with exit status {status}")
    shown = {f"{BASE}.Base.Choice.eps_exists": "eps_exists"}
    shown |= {f"{LIB}.{run.home[i]}.{run.name[i]}": run.lean[i] for i in roots}
    status, last, items, found = recheck(call, work / "statements", labels)
    sys.exit(2)
    sys.exit(status)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("\n".join(head) + "\n\n" + "\n\n".join(texts) + "\n", "utf-8")
    text = path.read_text("utf-8")
    try:
    uses = d["uses"] + d["term_uses"]
    whole = names == ["--all"]
    with open(path, encoding="utf-8") as f:
    with ProcessPoolExecutor(JOBS) as pool:
    with subprocess.Popen(call, stdout=subprocess.PIPE, encoding="utf-8") as p:
    work, antt, names = Path(args[0]).resolve(), Path(args[1]).resolve(), args[2:]
    x = d["name"].removeprefix("held-type-")
  check.py --library WORK ANTT
  check.py [--over] WORK ANTT [--all | LEAN_NAME...]
"""
"""Lays the translator's drafts out as an AnTT library, has antt check it, and prints the verdict.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The library of the drafts, and the library that has Base.
# The module that declares eps
# What the kernel must print of eps: its type, and that this type merely has an element by the other two axioms.
#!/usr/bin/env python3
A declaration that was not translated, or that antt refuses, is left out with all that uses it (WORK/left-out.tsv).
ALONE = sys.argv[1:2] == ["--library"]
AXIOMS = ["Prim.Axiom.ac", "Prim.Axiom.lem", CHOICE + ".eps"]
CHOICE = "coded.Choice" if OVER else "ml.Base.Choice"
class Module:
class Run:
def clear(folder):
def compares(d):
def draft(path):
def fail(status, text):
def index(path):
def main(args):
def named(path):
def recheck(call, folder, labels):
def say(text):
def status_of(code):
def text_of(d):
def write(job):
Environment: JOBS (threads), BATCH_MB (text for one run of antt), STEPS and TASK_MEMORY (limits of one task; over the library, STEPS is for antt-core alone).
EPS = f'axiom "{CHOICE}.eps" {{ℓ}} : "{CHOICE}.Eps" {{ℓ}}\n'
EPS_EXISTS = f' : "Prim.∥◌∥₁" {{ℓ + 1}} ("{CHOICE}.Eps" {{ℓ}})\n'
except ValueError:
Exit status: 0 passed; 1 what was asked for wasn't translated, or antt refused it; 2 called wrongly; 3 no verdict: a limit was reached, or a program failed.
EXTENSIONS = ["nat"]
from array import array
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
GRH = '"bridge.Riemann.grh" : "bridge.Statement.GeneralizedRiemannHypothesis"\n'
if __name__ == "__main__":
If Final.grh is among them, grh/src is checked too, and its theorem grh is shown. With --over, its Facts and Riemann are those of grh/over, and of the names only Final.grh is shown.
import bisect
import json
import os
import re
import shutil
import subprocess
import sys
import time
import traceback
LIB, BASE = ("proof", "mathlib") if OVER else ("ml", "ml")
LIMITS = ["-j", str(JOBS), "--memory-limit", os.environ.get("TASK_MEMORY", "8GiB")]
Nothing stands in for it: no hole, and no axiom but the three in AXIOMS.
OVER = ALONE or sys.argv[1:2] == ["--over"]
START = time.time()
STEPS = ["--step-limit", os.environ.get("STEPS", "500000000")]
TOP = Path(__file__).resolve().parent.parent
try:
With --over, the drafts import the library in ../src, which mounts ../coded, and the modules that they need are checked first. --library checks the whole library and ../examples, and reads no drafts.
With names, only what they need is checked, and each must be proved. With none, all is checked; with --all, all must pass.
WORK/out/draft holds the drafts. ANTT is antt's folder, for its libraries; the programs antt and antt-core come from PATH.
