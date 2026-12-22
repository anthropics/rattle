















































































































                                [--threads J] [--process-memory SIZE] [--timeout S]
                            found.append((path, name))
                            work, tree, os.path.realpath(options.rattle_logic)
                        "declaration_reports": [{"errors": [{"kind": "Internal"}]}],
                        "long": long,
                        "Rattle's logic",
                        "steps": long * 28 // 10 + 60_000,
                        "stopped": {"kind": "Parse"},
                        "tactic": tactic,
                        "wide": "(q (λ x. %s))" % wide(0, 4096),
                        ),
                        continue
                        if header_of(f.read())[0] is not None:
                        lay_rattles_logic(
                        name, options.only
                    "%s, %s: the line does not say %r: %s" % (how, mode, says, line)
                    "body": body,
                    "long": long,
                    "names": " ".join("a%d" % i for i in range(fields)),
                    "no time" if run.exit is None else "exit %d" % run.exit,
                    "types": " → ".join(["ℕ"] * fields),
                    "values": " ".join(["n"] * fields),
                    % {
                    (
                    )
                    ):
                    + [text]
                    + flags_of(ladder, rung)
                    [options.antt, "report", "--no-cache"]
                    AFTER_WORDS
                    f.write(text)
                    if not file.endswith(".antt") or not fnmatch.fnmatch(
                    m for m, c in run.contents.items() if its.get(m, c) != c
                    name = os.path.relpath(path, root)[: -len(".antt")]
                    path = os.path.join(at, file)
                    raise CannotRun("%s has no antt-project.json" % at)
                    run.blamed(),
                    run.name(),
                    with open(path, encoding="utf-8") as f:
                    {
                    }
                    }
                "",
                "%s steps %d" % (tactic, long * k // 2)
                "%s, %s: the status" % (how, mode),
                "%s, %s: the word" % (how, mode),
                "--antt",
                "--antt",
                "--antt",
                "--antt",
                "--antt",
                "--antt",
                "--jobs",
                "--only",
                "--rattle-logic",
                "--rattle-logic",
                "--tree",
                "--tree",
                "--tree",
                "--tree",
                "--tree",
                "--tree",
                "--work",
                "--work",
                "--work",
                "--work",
                "--work",
                "--work",
                "4",
                "a ladder never bit, so it checked nothing: --arena-nodes",
                "a ladder never bit, so it checked nothing: --memory-limit, --arena-nodes, --step-limit",
                "a ladder never bit, so it checked nothing: --step-limit",
                "caught",
                "caught": [{}],
                "core/A at --step-limit 4 [a panic or an internal error] and at 16 more",
                "core/A at --step-limit 4 [blames the text: Internal] and at 16 more",
                "core/A at --step-limit 4 [exit 3 and no ResourceLimit shown] and at 21 more",
                "declarations": [{"errors": [{"kind": "ResourceLimit"}]}],
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "FAULT",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "fixtures",
                "hangs",
                "import",
                "lib at the default limits [a panic or an internal error]",
                "LIMIT-LADDER " + word,
                "modules": [
                "never-bites",
                "never-bites",
                "none/*",
                "not 0 at the default limits 2 (core/A, core/B)",
                "not 0 at the default limits 2 (lib, port/toy)",
                "noted",
                "projects",
                "projects",
                "projects",
                "projects",
                "projects",
                "projects",
                "runs not clean 4, of 2 texts (lib at --step-limit 5000 [ran out of time] and at 1 more, port/toy at",
                "silent-3",
                "stopped": {"kind": "Scope"},
                "the control failed: %s ended in %s with %d errors counted as blaming a text, so a clean sweep would say nothing"
                "unaccepted",
                "unaccepted",
                "usage",
                % (
                ("the control", wrong, "default", ""),
                ("the control", wrong, "step-limit", CONTROL_STEPS),
                ("what imports the control", imports, "default", ""),
                (n, at, ladder, rung)
                (os.path.basename(os.path.normpath(p)), os.path.realpath(p))
                )
                )
                )
                )
                )
                )[:8]
                ],
                antt,
                antt,
                antt,
                antt,
                antt,
                argv + (["--timeout", "3"] if how == "hangs" else []),
                argv = (
                control.append(run)
                f.write(
                f.write("-- expect: accept\n\nx : T\n")
                f.write("{}\n")
                f.write("{}\n")
                f.write(how)
                for file in sorted(files):
                for it in CHOICE_PLACES
                for k in (2, 3, 6)
                for ladder, rungs in options.rungs.items()
                for lr in (("default", ""), ("step-limit", CONTROL_STEPS))
                for n, at in projects
                for p in options.project
                for r in rs
                for rs in pool.map(lambda pn: one_fixture(options, *pn), found)
                for rung in rungs
                for tactic in CHOICE_TACTICS
                found = [it for it in found if fnmatch.fnmatch(it[1], options.only)]
                found = lay_the_choices(work)
                found.append((path, name))
                head = f.read(1 << 20).split(b"\n--@ head ")[0]
                heads[file[: -len(".oantt")]] = (content.group(1), imports)
                hold("%s, %s: line.txt" % (how, mode), f.read().strip(), line)
                if not os.path.isfile(os.path.join(at, "antt-project.json")):
                imports = re.findall(rb"^--@ import (\S+)", head, re.M)
                it.replace("DEAR", dear).replace("LONG", str(long))
                its = by_default[run.what]
                kinds,
                line.split(":")[0],
                logic,
                mode,
                name = "C%d_%d_%d" % (fields, long, k)
                one_project(options, "the control", folder, *lr)
                os.path.join(top, "none"),
                os.path.join(top, "work"),
                os.path.join(top, "work"),
                os.path.join(top, "work"),
                os.path.join(tree, "w"),
                os.path.join(tree, p, "antt-project.json"), "w", encoding="utf-8"
                path = os.path.join(folder, name + ".antt")
                projects.append(
                quiet=True,
                r
                read_report(run, out, err)
                run = Run(what, ladder, rung)
                run.exit, out, err = call(argv, work, options.timeout)
                run.moved = sorted(
                self.amiss(),
                self.ladder,
                self.rung,
                self.what,
                shown,
                shutil.copyfile(os.path.join(at, file), os.path.join(to, file))
                status,
                str(self.blamed()),
                str(self.own_faults),
                text = CHOICE % {
                toy=toy,
                tree,
                tree,
                tree,
                tree,
                tree,
                tree,
                with open(path, "w", encoding="utf-8") as f:
                work,
                work,
                wrong.append(
                {"CLEAN": CLEAN, "FAULT": FAULT, "COULD NOT RUN": COULD_NOT_RUN}[word],
                }
            " and at %d more" % (times[what] - 1) if times[what] > 1 else "",
            "(cons %d x)" % a
            "--%s: runs %d, exit 0 %d, bit (exit 3) %d, %d of them with no ResourceLimit shown"
            "--no-cache",
            "--process-memory",
            "a ladder never bit, so it checked nothing: "
            "every 0",
            "fixtures 2, 0 of them import a module; runs 46; not 0 at the default limits 0 (none); --step-limit: runs 34, exit 0 0, bit (exit 3) 34, 0 of them with no ResourceLimit shown;"
            "nothing to sweep",
            "projects 3; runs 21;" not in line
            "Rattle's logic as laid",
            "report",
            "the control failed: under --step-limit %s no ResourceLimit was counted in the text that is wrong on purpose"
            "the default limits"
            "the link",
            "work in the tree",
            # (the only error that blames anything stands in an imported module, and the exit status is 3)
            # (under --arena-nodes such a run is clean: 2 projects, 2 rungs of each of the other two ladders)
            % (ladder, len(mine), sum(1 for r in mine if r.exit == 0), bit, whole)
            % CONTROL_STEPS
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("blind", "fixtures", "COULD NOT RUN", "the control failed"),
            ("blind", "projects", "COULD NOT RUN", "the control failed"),
            ("good", "fixtures", "CLEAN", ""),
            ("good", "projects", "CLEAN", ""),
            ("no-imports", "fixtures", "COULD NOT RUN", "what imports the control"),
            ("panics", "fixtures", "FAULT", "a panic or an internal error"),
            ("panics", "projects", "FAULT", "a panic or an internal error"),
            ("refuses", "fixtures", "FAULT", "blames the text: NotStructural"),
            ("refuses", "projects", "FAULT", "exit 1"),
            ("silent-3", "projects", "FAULT", "runs not clean 8, of 2 texts"),
            (COULD_NOT_RUN, True),
            (COULD_NOT_RUN, True),
            (COULD_NOT_RUN, True),
            (status, "--every wants a number from 1 up" in line),
            (status, "--work lies in the tree" in line),
            (status, "nothing to sweep" in line),
            )
            )
            )
            )
            ) as f:
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ):
            + ", ".join("--" + l for l in idle),
            0,
            1 for r in at_default if r.modules
            [
            [
            [
            [
            [
            [
            ["env", "ANTT_CACHE_DIR=" + cache] + argv + flags_of(ladder, rung) + ["."],
            ["lib", "port/toy"],
            ["rattle/logic/antt-project.json", "rattle/logic/src/L.antt"],
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ],
            ],
            ],
            ],
            ],
            and not self.kinds["ResourceLimit"]
            and self.ladder != "arena-nodes"
            argv + flags + flags_of(ladder, rung) + [path],
            argv = [
            argv,
            bodies = ["first_of (%s, search only any)" % it for it in tactics] + [
            bounded = [
            break
            by_default = {r.what: r.contents for r in runs if r.ladder == "default"}
            content = re.search(rb"^--@ content (\S+)", head, re.M)
            control = [
            control = []
            cwd=cwd,
            dear = "ln (mk %d nil) 0" % long
            else "(two %s %s)" % (wide(a, half), wide(half, b))
            else "--%s %s" % (self.ladder, self.rung)
            f.write("good")
            f.write("mod A\nmod B\n")
            f.write(line + "\n")
            f.write(run.name() + "\n" + run.output)
            f.write(run.row() + "\n")
            f.write(STAND_IN)
            flags = line[len("-- flags:") :].split()
            folder,
            for at, _, files in sorted(os.walk(root)):
            for at, _, fs in os.walk(os.path.join(work, "rattle"))
            for f in fs
            for k, body in enumerate(bodies):
            for module, head in heads.items()
            for name, at in projects:
            for run in runs:
            for what, text, ladder, rung in (
            found = []
            found = found[:: options.every]
            found.append((path, name))
            hold(
            hold(
            idle.append(ladder)
            if all(i.decode() in heads or i.startswith(b"Prim") for i in head[1])
            if b - a == 1
            if content and not re.search(rb"^--@ (refused|skipped) \[.+\]", head, re.M):
            if file == "antt-project.json" or file.endswith(".antt"):
            if options.mode == "choices":
            if options.rattle_logic:
            if says not in line:
            if self.ladder == "default"
            jobs += [
            jobs = [(n, at, "default", "") for n, at in projects]
            laid,
            module: head
            n for n in (task.get("elaboration") or 0, task.get("kernel") or 0) if n > 8
            name = "W%d_%d" % (long, k)
            not in line
            options.antt,
            options.process_memory,
            options.projects, options.rungs = toy
            options.timeout,
            options.timeout,
            options.work,
            or "--arena-nodes: runs 6, exit 0 0, bit (exit 3) 6, 0 of them" not in line
            os.makedirs(os.path.join(tree, p))
            os.path.join(work, "out", "kept", "%04d.txt" % k), "w", encoding="utf-8"
            os.path.realpath(os.path.join(work, "rattle", "antt")),
            os.path.realpath(tree),
            os.path.relpath(os.path.join(at, f), work)
            others = sorted(kind for kind in self.kinds if kind not in BLAMELESS)
            path = os.path.join(folder, name + ".antt")
            projects = [(p, os.path.join(tree, p)) for p in options.projects] + [
            quiet=True,
            quiet=True,
            quiet=True,
            quiet=True,
            quiet=True,
            r.amiss(),
            r.name(),
            raise CannotRun(
            raise CannotRun("--%s wants a number from 1 up" % name)
            return {module: head[0] for module, head in heads.items()}
            root = os.path.join(tree, "fixtures", "surface", "accept")
            run.output = out + err
            runs = [
            runs = list(pool.map(lambda j: one_project(options, *j), jobs))
            self.exit == 3
            start_new_session=True,
            status, line = run_and_say(
            stderr=subprocess.PIPE,
            stdout=subprocess.PIPE,
            sum(r.blamed() for r in runs),
            swept, ladders = len(found), ["step-limit", "memory-limit"]
            swept, ladders = len(projects), list(options.rungs)
            tactics = ("assumption", "cc", *CHOICE_TACTICS, *bounded)
            the_control_is_blamed(control)
            the_control_is_blamed(control)
            total["DependsOnUnadmitted"],
            total["ResourceLimit"],
            toy=toy,
            under("memory-limit", size)
            under("step-limit", str(n))
            why.append("a panic or an internal error")
            why.append("another term: " + ",".join(self.moved))
            why.append("blames the text: " + ",".join(others))
            why.append("exit %d" % self.exit)
            why.append("exit 3 and no ResourceLimit shown")
            why.append("no report")
            why.append("ran out of time")
            why.append("stops below its own figure: " + ",".join(self.early))
            with open(
            with open(os.path.join(accept, name + ".antt"), "w", encoding="utf-8") as f:
            with open(os.path.join(cache, file), "rb") as f:
            with open(os.path.join(logic, file), "w", encoding="utf-8") as f:
            with open(os.path.join(top, "how"), "w", encoding="utf-8") as f:
            with open(os.path.join(work, "out", "line.txt"), encoding="utf-8") as f:
            with open(path, "w", encoding="utf-8") as f:
            work = os.path.join(top, "work")
            wrong.append("%s: got %r, want %r" % (what, got, want))
            wrong.append("the counts of a clean sweep of projects: " + line)
            wrong.append("the counts of a clean sweep: " + line)
            yield from declared.get("errors") or []
            yield from declared.get("notes") or []
            yield part["stopped"]
            {
            {"steps": {"largest_task": {"elaboration": 32, "kernel": 8}}},
            {"steps": {}},
            {ladder: rungs[-2:] for ladder, rungs in RUNGS.items()},
            }
        """argparse would exit with 2, which is no status of this tool's."""
        """How many errors blame the text."""
        """Why this run of a right text is not clean, in words; empty if it is."""
        "",
        "",
        "%s [%s]%s"
        "--process-memory",
        "--tree",
        "-j",
        "100000",
        "1000000",
        "10000000",
        "128MiB",
        "16MiB",
        "1MiB",
        "200000",
        "2000000",
        "20000000",
        "256MiB",
        "2MiB",
        "32MiB",
        "4MiB",
        "500000",
        "5000000",
        "50000000",
        "64MiB",
        "65536",
        "8MiB",
        "a/B.antt:1:2: ResourceLimit: x\nsrc/C.antt:10:20: TypeMismatch: y: z\n  note: Scope: no\nsrc/C.antt: 3 declaration(s) admitted\n",
        "check",
        "declarations": [
        "errors shown: ResourceLimit %d, DependsOnUnadmitted %d, others %d"
        "header",
        "kinds of a report",
        "limit_ladder.py --cases: %s"
        "no flags",
        "not 0 at the default limits %d (%s)"
        "runs not clean %d, of %d texts (%s)" % (len(amiss), len(first), listed(named))
        # (A limit that was met shows its error, so a 3 without one came of something else. Not so where the term arena is full: antt then ends the whole run with one line.)
        # (a session of its own, so that the copies of itself that antt forks end with it when the time runs out)
        # (and a third, laid beside a link to the tree, with its texts and nothing else)
        # (antt goes by an error's "limit", whatever its kind)
        # (two fixtures, each at the default limits and under the seventeen rungs of a task of 32 steps and the five of memory; the file of "mod" lines is none)
        # (two projects, each at the default limits and under two rungs of each of the three ladders)
        # the exit status; negative for a signal; None if the time ran out
        % (
        % (
        % ("%d wrong" % len(wrong) if wrong else "all pass")
        % (len(not_accepted), listed(r.what for r in not_accepted))
        ("accept", []),
        ("accept-with-holes", ["--allow-holes"]),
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
        ) as f:
        ),
        ):
        ):
        ):
        ]
        ]
        ]
        _, flags = header_of(f.read())
        _, line = run_and_say(
        _, line = run_and_say(
        accept = os.path.join(tree, "fixtures", "surface", "accept", "core")
        add_help=True,
        and "name" in d
        and any(e.get("limit") == ladder for e in d.get("errors") or [])
        and took.get(d["name"], int(rung) + 1) <= int(rung)
        antt = os.path.join(top, "antt")
        argv = [
        argv = ["fixtures", "--antt", antt, "--work", os.path.join(top, "work")]
        at = (
        bit = sum(1 for r in mine if r.exit == 3)
        chooses = options.mode == "choices"
        costs.update(
        d
        d["name"]
        d["name"]: (d["kernel"]["interface_hash"], d["kernel"]["body_hash"])
        default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."),
        description="right texts under ladders of small limits; see README.md",
        dict(run.kinds),
        elif self.exit not in (0, 3):
        else:
        err.decode("utf-8", "replace"),
        Exception
        expected = [
        f.write("".join("mod %s\n" % name for _, name in found))
        f.write("mod Wrong\nmod Imports\n")
        f.write("what\tladder\trung\texit\tblaming\town faults\tkinds\tamiss\n")
        f.write('{"name":"choices","src":".","native-extensions":["nat"]}\n')
        f.write('{"name":"control"}\n')
        f.write(IMPORTS_THE_WRONG)
        f.write(WRONG_ON_PURPOSE)
        first.setdefault(r.what, r)
        for d in (report or {}).get("declarations") or []
        for d in (report or {}).get("declarations") or []
        for d in admitted
        for declared in part.get(key) or []:
        for declared in part.get(key) or []:
        for file in ("antt-project.json", "src/L.antt", "src/notes.md"):
        for file in files:
        for how, mode, word, says in expected:
        for k, tactic in enumerate(("cc only", "simp", "grind_qf only")):
        for long in (60_000, 220_000, 300_000, 450_000, 800_000):
        for n in CHOICE_STEPS if chooses else rungs_of(report):
        for name in ("A", "B"):
        for p in toy[0]:
        for run in control + runs:
        for size in CHOICE_MEMORY if chooses else FIXTURE_MEMORY:
        for what, r in first.items()
        found[d.get("name")] = max([steps.get("generated") or 0, *tasks])
        half = (a + b) // 2
        header_of("-- expect: accept-with-holes\n-- flags: --allow-holes\n\nx : A\n"),
        header_of("-- expect: accept\n-- why\n\n-- flags: --no\n"),
        heads = whole
        hold(
        hold(
        hold(
        hold(
        hold(
        hold("no program", (status, "cannot be run" in line), (COULD_NOT_RUN, True))
        if (
        if (
        if (
        if d.get("status") == "admitted" and d.get("kernel")
        if file.endswith(".oantt"):
        if getattr(options, name) is not None and getattr(options, name) < 1:
        if got != want:
        if ladder == "step-limit"
        if len(whole) == len(heads):
        if line.startswith("-- flags:"):
        if not bit and (mode, ladder) != ("fixtures", "memory-limit"):
        if not line.startswith("-- "):
        if options.mode != "projects":
        if part.get("stopped"):
        if run.amiss():
        if run.exit != 1 or not run.blamed():
        if self.blamed():
        if self.early:
        if self.exit is None:
        if self.moved:
        if self.own_faults:
        if self.unread:
        if toy:
        json.dumps(
        kinds = " ".join("%s=%d" % kn for kn in sorted(self.kinds.items()))
        laid = sorted(
        logic = os.path.join(top, "theirs", "logic")
        mine = [r for r in runs if r.ladder == ladder]
        n = n * 9 // 10
        options = parsed(argv)
        options.antt,
        options.process_memory,
        or os.path.realpath(work) == tree
        os.chmod(antt, os.stat(antt).st_mode | stat.S_IXUSR)
        os.killpg(run.pid, signal.SIGKILL)
        os.makedirs(accept)
        os.makedirs(os.path.join(logic, "src"))
        os.makedirs(os.path.join(work, "out"), exist_ok=True)
        os.makedirs(to, exist_ok=True)
        os.path.realpath(options.tree) + os.sep
        os.path.realpath(work).startswith(tree + os.sep)
        out, err = run.communicate(timeout=seconds)
        out.decode("utf-8", "replace"),
        parts.append(
        parts.insert(
        parts[0] += ", %d of them import a module" % sum(
        print("limit_ladder.py --cases: WRONG: " + w)
        print(line)
        raise CannotRun(
        raise CannotRun("%s cannot be run: %s" % (argv[0], e)) from e
        raise CannotRun("%s has no antt-project.json" % logic)
        raise CannotRun("--work lies in the tree")
        raise CannotRun(message)
        report = json.loads(out)
        report = read_report(run, out, err) if run.exit is not None else None
        return "%s at %s" % (self.what, at)
        return "; ".join(why)
        return "\t".join(
        return "COULD NOT RUN", COULD_NOT_RUN, ["nothing to sweep"] + parts
        return "FAULT", FAULT, parts
        return "none"
        return (
        return cases()
        return None
        return None, "", ""
        return None, []
        return report
        return sum(n for kind, n in self.kinds.items() if kind not in BLAMELESS)
        run = Run(name, ladder, rung)
        run = subprocess.Popen(
        run,
        run,
        run.communicate()
        run.contents = contents_of(cache)
        run.early = stopped_early(report, took, ladder, rung)
        run.exit, out, err = call(
        run.exit, out, err = call(
        run.kinds["ResourceLimit" if e.get("limit") else e.get("kind", "?")] += 1
        run.moved = sorted(n for n in terms if by_default.get(n, terms[n]) != terms[n])
        run.output = out + err
        run.returncode,
        run.unread = True
        rungs.add(n - 1)
        rungs.add(n)
        rungs.update(n * k // 8 for k in range(1, 8))
        runs.append(run)
        said = "this script failed: %s: %s" % (type(e).__name__, e)
        self.contents = {}  # contents_of
        self.early = []  # what meets a limit that lies above what it took at the default limits
        self.exit = None
        self.kinds = collections.Counter()  # the errors shown, by kind
        self.modules = 0  # how many imported modules the report lists
        self.moved = []  # what is admitted as another term than at the default limits
        self.output = ""  # kept only for a run that is not clean
        self.own_faults = 0  # signs of a fault of antt's own
        self.unread = False  # "antt report" gave nothing that can be read
        self.what, self.ladder, self.rung = what, ladder, rung
        shown = "timeout" if self.exit is None else str(self.exit)
        shutil.rmtree(os.path.join(work, sub), ignore_errors=True)
        status, line = run_and_say(
        status, line = run_and_say(
        status, line = run_and_say(
        status, line = run_and_say(argv + ["--tree", tree, "--every", "0"], quiet=True)
        steps = d.get("steps") or {}
        str(options.threads),
        task = (declared.get("steps") or {}).get("largest_task") or {}
        tasks = (steps.get("largest_task") or {}).values()
        terms = terms_of(report)
        to = os.path.join(top, "logic", os.path.relpath(at, logic))
        total.update(r.kinds)
        toy = (
        tree = os.path.join(top, "tree")
        whole = sum(1 for r in mine if r.exit == 3 and not r.kinds["ResourceLimit"])
        whole = {
        why = []
        with open(
        with open(antt, "w", encoding="utf-8") as f:
        with open(os.path.join(accept, "..", "core.antt"), "w", encoding="utf-8") as f:
        with open(os.path.join(top, "how"), "w", encoding="utf-8") as f:
        with open(os.path.join(work, "out", "line.txt"), "w", encoding="utf-8") as f:
        word, status, parts = "COULD NOT RUN", COULD_NOT_RUN, [said]
        word, status, parts = "COULD NOT RUN", COULD_NOT_RUN, [str(e)]
        word, status, parts = sweep(options)
        work = options.work
        work = os.path.join(top, "work")
        {"ResourceLimit": 1, "Scope": 1, "Internal": 1, "Parse": 1},
        }
       limit_ladder.py --cases
       limit_ladder.py choices --antt PROGRAM --work DIR [--jobs N] [--every K] [--timeout S]
       limit_ladder.py projects --antt PROGRAM --work DIR [--tree TREE] [--project DIR]... [--rattle-logic DIR] [--jobs N]
    """
    """
    """
    """A fixture at the default limits, and then under each rung of its ladder."""
    """A surface fixture's verdict and flags, from its header; (None, []) for a file of "mod" lines, which has none."""
    """A sweep by its arguments. Gives the exit status and the last line, which it prints, and writes to DIR/out/line.txt if it knows DIR.
    """By name, the steps of the dearest task, by which the cache tells under which limits a declaration may be taken again."""
    """Every error of a report of "antt report": the file's own and its imports', and what stopped either.
    """Every note of a report of "antt report", the file's own and its imports'."""
    """Fills run from what "antt check" printed."""
    """Fills run from what "antt report" printed. Gives the report, or None."""
    """One run of antt: what it was run on, under which rung of which ladder, and how it ended."""
    """Rattle's logic as a project that can be checked over this tree. Its project file names antt's libraries as ../antt/…, so its texts are copied
    """Runs argv. Gives the exit status (None if the time ran out), standard output, and standard error."""
    """The control's runs: the wrong text at the default limits, and under a limit that bites beside the fault; for "fixtures", also the file that
    """The declarations that met the step limit, though they took less at the default limits."""
    """The hash of what each module holds, off the heads of the files that a check has written; of the modules that reach no refusal."""
    """The kernel's hashes of each admitted declaration, by name."""
    """The project of the text that is wrong on purpose and the file that imports it. Gives its folder and the two texts' paths."""
    """The run cannot begin or cannot be believed; its words go into the last line."""
    """The step limits under which a fixture is run, read off its own report at the default limits.
    """The texts of "choices", each with its name."""
    """The word, the exit status and the counts of a sweep whose control held. swept: how many fixtures or projects; ladders: those that must have bitten."""
    "%dMiB" % n for n in (8, 12, 16, 18, 20, 22, 24, 32, 48, 64, 96, 128, 256, 512)
    "arena-nodes": [
    "elim zero [ zero ↦ first_of (assumption, search only any) | suc k ↦ q1 ]",
    "first_of (assumption (let x : Q LONG = h in x), search only any)",
    "first_of (first_of (cc, assumption), search only any)",
    "first_of (rw (let e : Path ℕ LONG (DEAR) = λ i. LONG in e), search only any)",
    "first_of (search only (let x : Q LONG = h in x), search only any)",
    "first_of (simp (let e : Path ℕ LONG (DEAR) = λ i. LONG in e), search only any)",
    "found\n  where\n    found : Q LONG\n    found = looked_up\n\nabbrev v : Q (DEAR) → Q LONG\nv h = ?",
    "go h\n  where\n    go : Q (DEAR) → Q LONG\n    go g = first_of (assumption, search only any)",
    "let n : ℕ = _ in let x : Q n = first_of (assumption, search only any) in x",
    "lib",
    "lib/native",
    "lib/native-text",
    "memory-limit": [
    "port/collections",
    "port/cubical",
    "port/seplogic",
    "step-limit": ["1000000", "100000", "20000", "5000", "1000"],
    # (each text once, with its first such run: one text is often refused at many rungs)
    # (the folder's name holds the word "control", which once made the stand-in take every run for the control's)
    # a fixture's header
    # the ladder of a fixture
    # what is read out of a check's output
    # what is read out of a report: an import's errors, a stop, and what was caught count too
    # whole sweeps, over a toy tree, with the stand-in
    (h : Path L (g (mk2 %(long)d a)) %(wide)s) → Path L (g (mk %(long)d a)) %(wide)s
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
    ) as e:  # (whatever goes wrong in here, there is a last line, and it is not CLEAN)
    ):
    ):
    *) kinds="$kinds ConstructorOfWrongType"; code=1 ;;
    *Imports.antt) theirs=ConstructorOfWrongType; code=1 ;;
    ]
    ]
    ],
    ],
    admitted = [
    amiss = [r for r in runs if r.amiss() and r not in not_accepted]
    argv = [
    at_default = [r for r in runs if r.ladder == "default"]
    began, work = time.time(), None
    below = [4, 8, 12, 16, 17, 19, 20, 22, 24, 25, 28, 31, 32]
    blind*) ;;
    by_default, took = {}, {}
    by_default.update(terms_of(report))
    caught) echo "thread 'main' panicked at src/x.rs:1:1" >&2 ;;
    costs = set()
    def __init__(self, what, ladder, rung):
    def amiss(self):
    def blamed(self):
    def error(self, message):
    def hold(what, got, want):
    def name(self):
    def row(self):
    def under(ladder, rung):
    def wide(a, b):
    except (
    except CannotRun as e:
    except OSError as e:
    except subprocess.TimeoutExpired:
    except ValueError:
    first = {}
    fixtures = options.mode != "projects"
    flags = []
    folder = os.path.join(work, "choices")
    folder = os.path.join(work, "control")
    folder, wrong, imports = lay_the_control(work)
    for at, _, files in os.walk(logic):
    for d in (report or {}).get("declarations") or []:
    for declared in report.get("declarations") or []:
    for e in errors_of(report):
    for fields in (1, 12, 30):
    for file in os.listdir(cache):
    for k, run in enumerate(r for r in runs if r.output):
    for ladder in ladders:
    for line in lines[1:]:
    for long in range(20_000, 60_001, 1_000):
    for n in costs:
    for name in ("jobs", "threads", "every", "timeout"):
    for part, key in parts:
    for part, key in parts:
    for r in amiss:
    for r in runs:
    for run in runs:
    for sub in ("control", "rattle", "choices", "out"):
    for w in wrong:
    For what the dearest task of each declaration takes, in elaboration and in the kernel: one step less, and each eighth of it. And from
    found = []
    found = {}
    hangs--step-limit) sleep 600 ;;
    heads = {}
    hold(
    hold(
    hold(
    hold("blamed", run.blamed(), 1)
    hold("caught", run.own_faults, 1)
    hold("kinds of a check", dict(run.kinds), {"ResourceLimit": 1, "TypeMismatch": 1})
    hold("mod lines", header_of("mod A\nmod B\n"), (None, []))
    hold("modules", run.modules, 1)
    hold("no rungs", rungs_of({"declarations": []}), [])
    hold("rungs", rungs_of(report), below + [64, 15_000, 105_000, 900_000])
    hold("time", run.amiss(), "ran out of time")
    hold("unread", run.amiss(), "no report; exit 3 and no ResourceLimit shown")
    idle = []
    if (
    if argv == ["--cases"]:
    if idle:
    if mode == "fixtures":
    if not lines[0].startswith("-- expect: "):
    if not names:
    if not os.path.isfile(os.path.join(logic, "antt-project.json")):
    if not quiet:
    if not runs[1].kinds["ResourceLimit"]:
    if not swept:
    if not_accepted or amiss or idle:
    if run.amiss():
    if runs[0].exit == 0 and report is not None:
    if work and not os.path.realpath(work).startswith(
    import--step-limit) theirs=Internal ;;
    imports = os.path.join(folder, "src", "Imports.antt")
    imports it. Raises unless this tool counts each as blamed."""
    left out where few steps are left.
    line = "LIMIT-LADDER %s: %s; %d s" % (word, "; ".join(parts), time.time() - began)
    lines = text.split("\n")
    more = "" if len(names) <= most else " and %d more" % (len(names) - most)
    n = max(costs, default=0)
    named = (
    names = list(names)
    never-bites*) kinds=; code=0 ;;
    no-imports*Imports.antt) code=1 ;;
    not_accepted = [r for r in at_default if r.exit != 0]
    noted--step-limit) notes='{"kind":"internal","message":"internal: something"}' ;;
    options = parser.parse_args(argv)
    options.antt = os.path.abspath(options.antt)
    options.jobs = options.jobs or (12 if fixtures else 4)
    options.process_memory = options.process_memory or ("6GiB" if fixtures else "24GiB")
    options.projects, options.rungs = PROJECTS, RUNGS
    options.timeout = options.timeout or (120 if fixtures else 1500)
    options.work = os.path.abspath(options.work)
    os.makedirs(folder)
    os.makedirs(os.path.join(folder, "src"))
    os.makedirs(os.path.join(work, "out", "kept"))
    os.symlink(tree, os.path.join(top, "antt"))
    panics--memory-limit | panics--step-limit) echo "thread 'main' panicked at src/x.rs:1:1" >&2 ;;
    parser = Arguments(
    parser.add_argument(
    parser.add_argument("--antt", required=True)
    parser.add_argument("--every", type=int, default=1)
    parser.add_argument("--jobs", type=int)
    parser.add_argument("--only", default="*")
    parser.add_argument("--process-memory", default=None)
    parser.add_argument("--project", action="append", default=[])
    parser.add_argument("--rattle-logic", default=os.environ.get("ANTT_RATTLE_LOGIC"))
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--timeout", type=int)
    parser.add_argument("--work", required=True)
    parser.add_argument("mode", choices=["fixtures", "choices", "projects"])
    parts += [(m, "declaration_reports") for m in report.get("modules") or []]
    parts += [(m, "declaration_reports") for m in report.get("modules") or []]
    parts = ["%s %d" % (mode, swept), "runs %d" % len(runs)]
    parts = [(report, "declarations")]
    parts = [(report, "declarations")]
    parts.append(
    parts.append(
    parts.append(
    print(
    read_check(
    read_check(run, out, err)
    read_report(
    read_report(run, "not json", "")
    refuses--step-limit) kinds="$kinds NotStructural"; code=1 ;;
    report = under("default", "")
    report = {
    return ", ".join(names[:most]) + more
    return "CLEAN", CLEAN, parts
    return (
    return [] if ladder == "default" else ["--" + ladder, rung]
    return FAULT if wrong else CLEAN
    return folder, wrong, imports
    return found
    return found
    return lines[0][len("-- expect: ") :].split()[0], flags
    return options
    return os.path.join(top, "logic")
    return report
    return run
    return run_and_say(argv)[0]
    return runs
    return sorted(
    return sorted(n for n in rungs if n >= 4)
    return status, line
    return verdict(options.mode, swept, runs, ladders)
    return {
    run = Run("f", "step-limit", "5")
    run = Run("f", "step-limit", "5")
    run = Run("f", "step-limit", "5")
    run = Run("p", "step-limit", "5")
    run = Run(name, ladder, rung)
    run.exit = 3
    run.kinds.update(ERROR_LINE.findall(text))
    run.modules = len(report.get("modules") or [])
    run.own_faults += len(report.get("caught") or [])
    run.own_faults += sum(1 for n in notes_of(report) if n.get("kind") == "internal")
    run.own_faults = len(OWN_FAULT.findall(out + err))
    run.own_faults = len(OWN_FAULT.findall(text))
    rungs = set()
    rungs.update(above for above in (2 * n, *ABOVE) if above > n > 0)
    runs = []
    silent-3--*) kinds= ;;
    spare the next; the second the limits that stop a task half-way. And above the dearest: twice that, and ABOVE, for a try that is
    sys.exit(main(sys.argv[1:]))
    text = out + err
    the dearest of all downward, each rung nine tenths of the last. The first finds the limits that stop one declaration and
    The file's declarations stand under "declarations"; those of an imported module, an entry of "modules", under "declaration_reports".
    times = collections.Counter(r.what for r in amiss)
    to a folder of their own beside a link "antt" to the tree. Gives the copy's folder."""
    took.update(figures_of(report))
    top = os.path.join(work, "rattle")
    total = collections.Counter()
    toy: for --cases, the projects and the rungs to sweep in place of PROJECTS and RUNGS.
    tree = os.path.realpath(options.tree)
    try:
    try:
    try:
    try:
    unaccepted) kinds=TypeMismatch; code=1 ;;
    usage--arena-nodes) echo "usage: too few nodes" >&2; exit 2 ;;
    while n >= 16:
    while True:
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
    with open(imports, "w", encoding="utf-8") as f:
    with open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8") as f:
    with open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8") as f:
    with open(os.path.join(folder, "Lib.antt"), "w", encoding="utf-8") as f:
    with open(os.path.join(folder, "src", "Lib.antt"), "w", encoding="utf-8") as f:
    with open(os.path.join(work, "out", "rows.tsv"), "w", encoding="utf-8") as f:
    with open(path, encoding="utf-8") as f:
    with open(wrong, "w", encoding="utf-8") as f:
    with tempfile.TemporaryDirectory(dir=options.work) as cache:
    with tempfile.TemporaryDirectory(prefix="limit-ladder-cases-control-") as top:
    work = options.work
    wrong = []
    wrong = os.path.join(folder, "src", "Wrong.antt")
    }
    }
  case "$how $*" in
  case "$how$limit" in
  case $a in --step-limit | --memory-limit | --arena-nodes) limit=$a ;; esac
  cons : %(types)s → L → L
  cons : ℕ → L → L
  echo "{\"declarations\":[{\"errors\":[$errors],\"notes\":[$notes],\"steps\":{\"largest_task\":{\"elaboration\":32,\"kernel\":0}}}],\"modules\":[$modules],\"stopped\":null,\"caught\":[]}"
  errors=
  esac
  esac
  false true : Bool
  for k in $kinds $theirs; do echo "src/X.antt:3:1: $k: words" >&2; done
  for k in $kinds; do errors="$errors${errors:+,}{\"kind\":\"$k\"}"; done
  if [ -f "$a/src/Wrong.antt" ] || [ -f "$(dirname -- "$a")/Wrong.antt" ]; then control=yes; fi
  if [ -n "$theirs" ]; then modules="{\"declaration_reports\":[{\"errors\":[{\"kind\":\"$theirs\"}]}],\"stopped\":null}"; fi
  it : Q n
  modules=
  nil : L
  nil : L
  q1 q2 : Q n
  refl : Id A a a
  suc : ℕ → ℕ
  two : L → L → L
  zero : ℕ
"""
"""
"""
"""
"""
"""
"""limit_ladder.py: runs texts that are right under ladders of small limits, and fails if antt calls one of them refused.
#   blind        as good, but it finds nothing wrong in the control
#   caught       as good, but at the default limits it prints a panic and still ends in 0
#   good         0 at the default limits; under a limit, 3 with a ResourceLimit and a DependsOnUnadmitted
#   hangs        as good, but under --step-limit it does not end
#   import       as good, but under --step-limit an imported module has an internal error, and it still ends in 3
#   never-bites  0 under every limit
#   no-imports   as good, but its report leaves an imported module's errors out
#   noted        as good, but under --step-limit its report has a note of the kind "internal"
#   panics       as good, but under --memory-limit and under --step-limit it panics and still ends in 3
#   refuses      as good, but under --step-limit it calls the right text refused
#   silent-3     as good, but under a limit it ends in 3 and shows no error
#   unaccepted   1 at the default limits
#   usage        as good, but --arena-nodes is a usage error
# "choices": a tactic that is dear to a bound of its own, and another way behind it. No limit may choose between them.
# (the control is known by its text, which no other project has: a word in a path could stand in any temporary folder's name)
# ---------------------------------------------------------------------------------------------------------------- the tool's own cases
# A file with no fault of its own, which imports the one above: the only error that blames a text is an imported module's.
# A row whose first call is refused in long words, before a call that holds much.
# A sign of a fault of antt's own in what a run prints.
# A stand-in for antt, for --cases. What it does is set by the word in the file "how" beside it:
# An error's line in what "antt check" prints: FILE:LINE:COLUMN: Kind: words.
# Copyright 2026 Anthropic PBC
# Other places where the dear work is done: DEAR computes to LONG.
# SPDX-License-Identifier: Apache-2.0
# Steps enough for everything in the control but "dear".
# The control: "dear" takes over 100,000 steps, and "bad" is wrong at every limit.
# The kinds of error that blame nobody's text: a limit was met, or the declaration rests on one that was not admitted.
# The ladders of "projects". antt refuses --arena-nodes under 65536 as a usage error, so that is the lowest rung.
# The memory limits under which each fixture is run. Few fixtures meet them, so they need not bite.
# The projects of the tree that "projects" runs, each by its path below the tree.
# The rungs of "fixtures" that are the same for every fixture whose tasks take fewer steps.
#!/usr/bin/env python3
)
-- flags: --allow-holes
--cases runs this tool's own cases, which need no antt.
]
]
abbrev add : ℕ → ℕ → ℕ
abbrev any : (n : ℕ) → Q n
abbrev even : ℕ → Bool
abbrev ln : L → ℕ → ℕ
abbrev looked_up : {n : ℕ} ⦃c : C n⦄ → Q n
abbrev mk : ℕ → L → L
abbrev mk : ℕ → L → L
abbrev mk2 : ℕ → L → L
abbrev mul : ℕ → ℕ → ℕ
abbrev u : (any : (x y : L) → Path L x y) (g : L → L) (q : (L → L) → L) (a : L) (e : (x : L) → Path L (g (cons 0 x)) x)
abbrev u : Q (ln (mk %(long)d nil) 0) → Q %(long)d
ABOVE = (15_000, 105_000, 900_000)
add (suc m) n = suc (add m n)
add zero n = n
AFTER_WORDS = """-- expect: accept
any n = q2
bad : ℕ
bad = true
BLAMELESS = ("ResourceLimit", "DependsOnUnadmitted")
CHOICE = """-- expect: accept
CHOICE_MEMORY = [
CHOICE_PLACES = (
CHOICE_STEPS = [n * 100_000 for n in (3, 7, 10, 13, 14, 17, 20, 25, 33, 45, 70, 120)]
CHOICE_TACTICS = ("search", "grind", "grind_qf")
class Arguments(argparse.ArgumentParser):
class CannotRun(Exception):
class Run:
CLEAN, FAULT, COULD_NOT_RUN = 0, 1, 3
command=$1; limit=; control=
CONTROL_STEPS = "10000"
data Bool : Type 0 where
data L : Type 0 where
data L : Type 0 where
data Q (n : ℕ) : Type 0 where
dear : Id Bool (even (mul 300 300)) true
dear = record { it = q1 }
dear = refl
def call(argv, cwd, seconds):
def cases():
def contents_of(cache):
def errors_of(report):
def figures_of(report):
def flags_of(ladder, rung):
def header_of(text):
def lay_rattles_logic(work, tree, logic):
def lay_the_choices(work):
def lay_the_control(work):
def listed(names, most=12):
def main(argv):
def notes_of(report):
def one_fixture(options, path, name):
def one_project(options, name, folder, ladder, rung):
def parsed(argv):
def read_check(run, out, err):
def read_report(run, out, err):
def run_and_say(argv, quiet=False, toy=None):
def rungs_of(report):
def stopped_early(report, took, ladder, rung):
def sweep(options):
def terms_of(report):
def the_control_is_blamed(runs):
def verdict(mode, swept, runs, ladders):
done
else
else
ERROR_LINE = re.compile(r"^[^\s:][^\s]*:\d+:\d+: ([A-Z][A-Za-z]+):", re.M)
even (suc (suc n)) = even n
even (suc zero) = false
even zero = true
exit $code
fi
fi
fine : ℕ → ℕ
fine n = n
FIXTURE_MEMORY = ("1MiB", "2MiB", "4MiB", "8MiB", "16MiB")
for a in "$@"; do
from Prim.Native.Nat use ℕ, zero, suc
from Prim.Native.Nat use ℕ, zero, suc, ◌+◌
how=$(cat "$(dirname "$0")/how")
if [ "$command" = report ]; then
if [ -f "$PWD/src/Wrong.antt" ]; then control=yes; fi
if [ -n "$control" ]; then
if [ -n "$limit" ]; then kinds="ResourceLimit DependsOnUnadmitted"; code=3; fi
if __name__ == "__main__":
import argparse
import collections
import concurrent.futures
import fnmatch
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
IMPORTS_THE_WRONG = """from control.Wrong use ℕ
instance abbrev dear : C (ln (mk %(long)d nil) 0)
instance abbrev other : C (suc %(long)d)
kinds=; theirs=; notes=; code=0
ln (cons %(names)s r) x = ln r (x + 1)
ln nil x = x
looked_up ⦃c⦄ = c.it
mk (suc n) a = mk n (cons %(values)s a)
mk (suc n) a = mk n (cons n a)
mk zero a = a
mk zero a = a
mk2 (suc n) a = mk2 n (cons n a)
mk2 zero a = a
mul (suc m) n = add n (mul m n)
mul zero n = zero
other = record { it = q2 }
OWN_FAULT = re.compile(r"panicked at|internal error")
PROJECTS = [
pub data ℕ : Type 0 where
README.md beside this file says what each mode runs, what the last line means, and which controls a run carries.
record C (n : ℕ) : Type 0 where
RUNGS = {
STAND_IN = r"""#!/bin/sh
u any g q a e h = first_of (%(tactic)s (e nil), search only h steps %(steps)d, search only any)
u h = %(body)s
usage: limit_ladder.py fixtures --antt PROGRAM --work DIR [--tree TREE] [--jobs N] [--only GLOB] [--every K] [--timeout S]
WRONG_ON_PURPOSE = """data Id (A : Type 0) (a : A) : A → Type 0 where
}
