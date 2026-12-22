





























































































































                "  pub f{f} : v (slow 3000 (n + {})) ≤ v (slow 3000 (n + {}))\n",
                "left",
                "left",
                "left, (let k : ℕ = elim r [ nil ↦ 0 | cons b s ↦ b ] in k)",
                "let k : (i : 𝕀) → [ i = 0 ] → In n xs = λ i. {call} in left _ _ (left _ _ (left _ _ p))"
                "t n xs nil h p = {call}\nt n xs (cons a r) h p = search (member, left, t 0 xs r)"
                "t n xs ys h p = elim ys [ nil ↦ {call} | cons a nil ↦ {call} | cons a (cons b r) ↦ {call} ]"
                "{} {}",
                &format!("left, (let k : (m : ℕ) → m < 2 ^ 63 → {fact} = λ m. t m nil r in k)"),
                2 * f + 1
                2 * f,
                e["advice"].as_str().unwrap_or("")
                e["message"].as_str().unwrap_or(""),
             from Prim.Native.Nat.Arith use arith\n\ng : {lists}ℕ → Bool\ng {blanks}= true\n\nrecord Holds (P : Type 0) : Type 0 where\n  it : P\n\n\
             {above}abbrev Need : ℕ → Type 0\nNeed n = Holds ({goal}) → {goal}\n{below}{calls}"
            "'{}' check '{}' > /dev/null; echo $?; times",
            "axiom k : ℕ\naxiom known : ℕ → (k ≤ 3) × Unit {0}\nt : k ≤ 5\nt = search (mine, known 0)\n",
            "axiom k : ℕ\naxiom small : (n : ℕ) → k ≤ n + 3\nt : k ≤ 5\nt = search (mine, small 0)\n",
            "axiom k : ℕ\naxiom small : k ≤ 3\nt : k ≤ 5\nt = search (mine, small)\n",
            "axiom k : ℕ\naxiom three : k ≡ 3\nt : k ≤ 5\nt = search (mine, ← three)\n",
            "axiom v : ℕ → ℕ\naxiom u : ℕ\n\nabbrev slow : ℕ → ℕ → ℕ\nslow zero m = m\nslow (suc n) m = slow n m\n\nrecord R (n : ℕ) : Type 0 where\n{fields}\nrecord Near : Type 0 where\n  pub near : u ≤ v 0\n\nt : {binders}(c : Near) → {goal}\nt {names}c = search arith\n"
            "cases",
            "clause-binder",
            "clause-elim",
            "clause-face",
            "clause-open",
            "clauses",
            "data Two {ℓ} : Type (ℓ + 1) where
            "field",
            "field",
            "four",
            "from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\nfrom std.Bool use Bool, true\nfrom std.List use List, [], ◌∷◌\n\
            "level",
            "listed",
            "marked",
            "nested",
            "one-more",
            "parts",
            "record Four (A : Type 0) (n i : ℕ) (x z : A) : Type 0 where\n  pub one : A\n  pub two : n < i + 1\n  pub three : x ≡ z\n  pub four : n ≤ i\n\nt : (A : Type 0) (a x y z : A) (n i : ℕ) → n ≤ i → x ≡ y → y ≡ z → Four A n i x z\nt A a x y z n i h p q = search (arith, a)\n",
            "record R (A B : Type 0) : Type 0 where\n  pub f : A → B\n\nt : (A B : Type 0) (r : R A B) (n i : ℕ) → n ≤ i → (A → B) × (n < i + 1)\nt A B r n i h = search (arith, r.f)\n",
            "record",
            "recursion",
            "short",
            "t : (A : Type 0) (a : A) (n i : ℕ) → n ≤ i → (A × (n < i + 1)) × (A × (n < i + 2))\nt A a n i h = search (arith, a)\n",
            "t : (A : Type 0) (a : A) (n i : ℕ) → n ≤ i → A × (n < i + 1)\nt A a n i h = search (arith, a)\n",
            "t : (a : ℕ) → (a ≤ a) × (a ≤ a + 2)\nt a = search mine\n",
            "t : (a b c : ℕ) → (a ≤ b) × (b ≤ c) → a ≤ c\nt a b c h = search mine\n",
            "term",
            "{head}shut : ℕ\nshut = 0\n\nt : {of}\nt n xs nil h p = left _ _ (left _ _ (left _ _ p))\nt n xs (cons a r) h p = {body}\n"
            "{head}t : (n : ℕ) (xs : List) → n < 2 ^ 63 → And (And (And ({fact}) ℕ) ℕ) ℕ → {goal}\nt n xs h p = search ({list}, left)\n"
            "{head}t : (x : Z) → x ≡ cz 50000000 → {goal}\nt x e = search (arith, hv) fits 100\n"
            && !said.contains("A deeper search would find nothing either")
            && said.contains("`omega` was tried too, since the list holds its set, and was given up after 3000000 steps, which is what `search` gives it."),
            && said.contains("`omega`, which found this proof"),
            && said.contains("A fact that `member` yields, and maybe others, was left out"),
            &format!("{before}t : (k : ℕ) → {goal}\nt k = {by}\n"),
            &json!("nothing-found")
            &json!("omega-goal-does-not-follow"),
            )
            )
            ),
            ),
            ),
            ),
            ),
            .arg("check")
            .arg(dir.join("Lib.antt"))
            .as_array()
            .clone()
            .collect();
            .env("ANTT_CACHE_DIR", cache)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("LC_ALL", "C")
            .expect("antt runs");
            .expect("sh runs");
            .expect("t is reported");
            .find(|d| d["name"] == "t")
            .find(|pass| pass["form"] == "omega");
            .into_iter()
            .map(|k| format!("t{k} : Need {k}\nt{k} h = search arith\n\n"))
            .output()
            .output()
            .unwrap_or_else(|| panic!("{matter}"))
            call.replace(
            call.replace(
            common::antt_program(),
            dir.join("Lib.antt").display()
            false => (big("", "abbrev "), "\n".to_string()),
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("axiom up : (a : ℕ) → a ≤ a + 1\nt : {goal}\nt {args} = search ({set}, up)\n")
            format!("let y : P _ = step _ p0 in let x : In n xs = {call} in let z : P 1 = y in x"),
            format!("t n xs nil h p = {call}\nt n xs (cons a r) h p = {call}"),
            let (m, s) = (t.trim_end_matches('s').split_once('m')).expect("minutes and seconds");
            m.parse::<f64>().expect("minutes") * 60.0 + s.parse::<f64>().expect("seconds")
            true => (String::new(), format!("  where\n{}", big("    ", ""))),
            |lead: &str, mark: &str| format!("{lead}{mark}big : List ℕ\n{lead}big = {cells}[]\n\n");
         axiom end : T {a} {b} {c} → ℕ → P 7\n\nt : ℕ → And (And (And (T {a} {b} {c}) ℕ) ℕ) ℕ → P 7\nt n p = search (left, s1, s2, end)\n"
         axiom g1 : In 0 (cons 4000 (cons 4001 (cons 4002 (cons 4003 nil)))) → ℕ → R 0 0\naxiom g2 : P 1 → ℕ → R 0 0\naxiom g0 : R 0 0\n\n\
         t : (a b n i : ℕ) (l : L) → R n → cons a l ≡ cons b l → (a ≤ b) × (i < n)\nt a b n i l r e = search arith\n",
         t : P 1 → And (And (In 0 (upto 0 (2 ^ 63))) ℕ) ℕ → R 0 0\nt e p = search (left, bad)\n"
         t : ℕ → And (And (In 0 (cons (count 4000) (cons (count 4001) (cons (count 4002) (cons (count 4003) nil))))) (P 1)) ℕ → R 0 0\n\
         t zero p = search (left, right, g1, g2)\nt (suc n) p = g0\n"
        !said.contains("from_false") && !said.contains("`omega` was tried too"),
        "`b` = 1, `a` = 0",
        "`omega` was tried too, since the list holds its set, and it found no proof. In its own words: ",
        "`omega` was tried too, since the list holds its set, and it found no proof. In its own words: `omega`: the goal does not follow from what it read",
        "`search`: no proof of `A × i < n` was found. ",
        "`search`: no proof of `b ≤ a` was found",
        "At a goal of arithmetic `omega` is tried too, since the list holds its set",
        "axiom F : (n : ℕ) → 1 ≤ n + 1 → Type 0\nt : (n : ℕ) → F n (search mine) → ℕ\nt n f = n\n",
        "axiom k0 : ℕ\naxiom known : ℕ → (k0 ≤ 3) × Unit {{0}}\n\nt : (n z w : ℕ) (c : (z ≤ w) × Unit {{0}}) → z ≤ w\nt n z w c = let a1 = n + n in {lets}search (mine, known a26)\n"
        "d-refused",
        "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nR : ℕ → Type 0\nR n = L\n\n\
        "It read 1 hypothesis about numbers.",
        "parts-after-grind",
        "parts-false",
        "parts-false-twice",
        "refused",
        "Searched for by itself, the first part that is left is `.1`, `i < n`. ",
        "signature",
        "t : (A : Type 0) (a : A) (n i : ℕ) → n ≤ i → A × (i < n)\nt A a n i h = search (arith, a)\n",
        "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = search mine\n",
        "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = search mine\n",
        "t : (n i : ℕ) → n ≤ i → (n ≤ i) × (i < n)\nt n i h = search arith\n",
        "{head}abbrev count : ℕ → ℕ\ncount zero = zero\ncount (suc n) = suc (count n)\n\n\
        "{head}axiom T : List → List → List → Type 0\naxiom s1 : (a b c : List) → T a b c → T b a c\naxiom s2 : (a b c : List) → T a b c → T a c b\n\
        "{head}data Empty : Type 0 where\n\naxiom bad : In 0 nil → P 1 → Empty\n\n\
        "{head}data W : Type 0 where
        "{head}t : (n : ℕ) (xs : List) → n < 2 ^ 63 → In n nil → In n xs\nt n nil h p = p\nt n (cons a r) h p = let ih : In n r = t n r h p in {call}\n"
        "{head}t : And ({one}) (And ({other}) (And (And (P 7) ℕ) ℕ)) → P 7\nt p = search (left, right)\n"
        "{held}"
        "{held}"
        "{refused}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{steps}: {said}"
        "{}",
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
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("a-goal", "In n xs", "In n xs", "member"),
        ("a-premise", "P n", "P n", "member, empty"),
        ("admitted", true),
        ("alone", "search arith"),
        ("an-argument", "In n xs", "In n xs", "strict, next"),
        ("an-unknown", "In n (cons 3 xs)", "P n", "member, some"),
        ("beside", "search (outer, p0)"),
        ("by-a-lemma", "(a : ℕ) → a ≤ a + 1", "a"),
        ("clause-unfold", format!("unfold shut in {call}")),
        ("each-other", "P n", "P n", "member, again"),
        ("f (k + 1) ≡ f (suc k)", "cc", "cc (LAW _)"),
        ("f (k + 1) ≡ k", "rw (e k)", "rw (LAW, e k)"),
        ("f (k + 1) ≡ k", "rw e", "rw (LAW, e)"),
        ("hypothesis", "(a b : ℕ) → a ≤ b → a ≤ b", "a b h"),
        ("its-type", "P n", "P n", "all"),
        ("nested", "search outer"),
        ("set", "search mine"),
        ("written", "search (p0, arith)"),
        (&held["code"], &held["class"]),
        (&held["found"]["atoms"], &held["found"]["at_zero"]),
        (&json!("refused"), &json!("TacticRefused")),
        (&json!(2), &json!(1)),
        (&refused["form"], &refused["refusal"]["kind"]),
        (status.as_str(), steps < 250_000),
        (steps("elaboration"), steps("kernel")),
        )
        )
        )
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        .arg("check")
        .arg("check")
        .arg("report")
        .arg("report")
        .arg(dir.join("Lib.antt"))
        .arg(dir.join("Lib.antt"))
        .arg(dir.join("Lib.antt"))
        .arg(dir.join("Lib.antt"))
        .as_array()
        .canonicalize()
        .chain(t["notes"].as_array().into_iter().flatten())
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .env("ANTT_CACHE_DIR", cache)
        .env("ANTT_CACHE_DIR", cache)
        .env("ANTT_CACHE_DIR", cache)
        .env("ANTT_CACHE_DIR", cache)
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("passes");
        .expect("t is reported");
        .expect("t is reported");
        .filter(|it| it.1)
        .find(|d| d["name"] == "t")
        .find(|d| d["name"] == "t")
        .join("../..")
        .join(format!("search-omega-cache-{}", std::process::id()));
        .join(format!("search-omega-{tag}-{}", std::process::id()));
        .map(|at| &at["value"])
        .map(|e| {
        .map(|f| {
        .map(|h| format!("(h{h} : R {}) ", 100 + 40 * h))
        .map(|it| it.0)
        .map(|i| format!("let a{i} = a{} + a{} in ", i - 1, i - 1))
        .output()
        .output()
        .output()
        .output()
        .replace("\nt : ℕ", "\nshut : ℕ\nshut = 0\n\nt : ℕ")
        .replace("p = search", "p = unfold shut in search");
        .unwrap();
        .zip(offered)
        // (a lemma with a level, at calls that compute the level away)
        // (a listed name; a listed term; one with the mark, which counts for the rewriting alone; a listed record's field)
        // (each field of another kind: a listed term, arithmetic, a path by the closure, a hypothesis)
        // (inside a set that is itself an entry, at any depth, and beside other entries)
        // (no entry is told as idle: each served some part, or `omega` proved one, of which that is not known)
        // (the children's line, `0m1.23s 0m0.04s`: in user code, in the system)
        // (the lemmas of the list lay idle, and the kit is no lemma: nothing is said of either)
        1,
        asked("d-not-read", not_read),
        asked("d-plain", "axiom Q : Type 0\nt : Q\nt = search plain\n"),
        assert!(!of(goal, "rw e").1.contains(told), "{goal}");
        assert!(out.status.success(), "{name}: {out:?}");
        assert!(said.contains(told), "{refused}: {said}");
        assert!(said.contains(words), "{words}: {said}");
        assert!(said.contains(words), "{words}: {said}");
        assert!(steps < 250_000, "{tag}: {steps} steps");
        assert!(steps < 250_000, "{tag}: {steps}");
        assert_eq!(lines[0], "0", "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(matter["tactic"]["spelled"], "search", "{matter}");
        assert_eq!(of(goal, mended).0, "admitted", "{mended}");
        assert_eq!(proved, d["name"] != "apart", "{d}");
        assert_eq!(said, "", "{call}");
        assert_eq!(said, "", "{tag}");
        assert_eq!(status, "admitted", "{call}: {said}");
        assert_eq!(status, "admitted", "{said}");
        assert_eq!(status, "admitted", "{tag}: {said}");
        assert_eq!(status, "admitted", "{tag}: {said}");
        assert_eq!(status, "admitted", "{tag}: {said}");
        assert_eq!(status, "admitted", "{tag}: {said}");
        assert_eq!(status, "admitted", "{tag}: {said}");
        assert_eq!(with, all_of_t(&format!("{tag}-plain"), &text("plain")));
        assert_eq!(with.0, "admitted", "{}", with.1);
        at("lib"),
        at("lib/native"),
        format!(
        format!(
        format!("abbrev L{i} : (Two → Type 0) → Two → Type 0\nL{i} P y = ({case} → {case}) → L{below} P y\n\n")
        format!("t : (a b c d e f g h : ℕ) → {goal}\nt a b c d e f g h = search mine\n")
        format!("{head}shut : ℕ\nshut = 0\n\nt : {of}\nt n xs ys h p = unfold shut in {call}\n");
        let (_, said) = of(goal, refused);
        let (above, below) = match hidden {
        let (dir, cache) = project(tag, &text);
        let (lists, blanks) = ("List ℕ → ".repeat(16), "_ ".repeat(17));
        let (status, said) = of_t("seven", &text(&goal));
        let (status, said) = of_t(&format!("parts-{tag}"), text);
        let (status, said) = of_t(tag, &format!("{GROWS}{call}\n"));
        let (status, said) = of_t(tag, &format!("{head}t : {of}\n{clauses}\n"));
        let (status, said) = of_t(tag, text);
        let (status, said, (steps, _)) = all_of_t(tag, &text);
        let (status, said, (steps, _)) = all_of_t(tag, &text);
        let _ = std::fs::remove_dir_all(&dir);
        let below = i - 1;
        let big =
        let by = by.replace("LAW", "native.Numerals.add-one");
        let calls: String = (0..30)
        let cells: String = (0..600).map(|k| format!("{} ∷ ", k % 97)).collect();
        let goal = format!("g {}n ≡ true", "big ".repeat(16));
        let lines: Vec<&str> = said.lines().collect();
        let matter = &t["errors"][0]["matter"];
        let of = |t: &str| {
        let omega = passes(tag, text)
        let out = (Command::new("sh").args(["-c", &run]))
        let out = Command::new(common::antt_program())
        let passes = &matter["found"]["searched"]["passes"];
        let proved = d["status"] == "admitted" || d["status"] == "axiom";
        let report = report(tag, text);
        let run = format!(
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        let t = (report["declarations"].as_array().unwrap().iter())
        let text = format!(
        let text = format!(
        let text = format!(
        let text = |set: &str| {
        let with = all_of_t(&format!("{tag}-kit"), &text("mine"));
        lines[2].split_whitespace().map(of).sum::<f64>()
        None
        of_t(
        omega.map(|pass| pass["came_to"].clone())
        out.status.success(),
        passes
        r#"{{ "name": "scratch", "src": ".", "native-extensions": ["nat"],
        said.contains("`search` stands in a signature")
        said.contains("`search`: no proof of `v 0 ≤ u` was found")
        said.contains("is `.1`, `i < n`. `omega` was tried too"),
        said.contains("Not every way was tried")
        said.contains("Not every way was tried") && said.contains("A fact that `left` yields"),
        said.matches("In its own words: `omega`").count(),
        said.split_whitespace().collect::<Vec<_>>().join(" "),
        Some(json!({ "form": "goal-is-not-read" }))
        status == "rejected" && said.contains("A fact that `member` yields"),
        status == "rejected" && said.contains("the goal fails, at"),
        std::fs::write(dir.join("Lib.antt"), text.replace("NAME", name)).unwrap();
        String::from_utf8_lossy(&out.stdout)
        t["status"].as_str().unwrap().to_string(),
        })
        })
        };
        };
        };
    (
    (dir, cache)
    (status, said)
    )
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("it was asked");
    .replace("CASE", case)
    .replace("RULES", &rules.collect::<String>());
    // (a fact at such a numeral that computes nothing is used)
    // (a fact that only the look for an empty type leaves out is told of)
    // (a list as long as the kit, with nothing of the kit in it)
    // (a note's first line ends in its declaration's name; the offer stands below it)
    // (after `grind`'s words, which are of another part here)
    // (also where the call names a `where` function)
    // (and so in a clause: beside an `unfold … in`, an `elim` in the list, a recursive call under a binder, an open type, a face)
    // (and under `unfold … in`, and where a refusal is made again for its words)
    // (and under `unfold … in`, with a look that is dear the first time alone)
    // (at the next parts it has few steps, which the last one needs)
    // (both readings of a clause have one term)
    // (half of it at half the default `fits`)
    // (no statement of arithmetic in the goal: `omega` is not tried)
    // (no word says that it was asked at a goal that it does not read)
    // (nor do lemmas that go round spend the steps on such facts)
    // (one cache for the whole test program: the libraries are elaborated once)
    // (one name of the kit in a short list: a lemma like any other)
    // (so in a clause, and in a case of an `elim`)
    // (so too where it meets the call's ceiling on nesting: the task computes on after that stop)
    // (the first run fills the cache with the libraries)
    // (the kit's theorems are no lemmas of the search's: `from_false : (G : Type 0) → ⊥ → G` would fit this goal)
    // (the same as data)
    // (what lies behind two facts that are dear to tell apart is reached)
    // (What the first two searches prove keeps its proof and its steps, at a goal of arithmetic too: here by a hypothesis, and by a lemma.)
    // (where `omega` has refused the whole goal too, its words are told once, of the part)
    // (without the kit it is not asked)
    // Its refusal is held whole, with its own matter: the counterexample is there as data.
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!said.contains("`omega` was tried too"), "{said}");
    assert!(!said.contains("omega"), "{said}");
    assert!(!said.contains("omega"), "{said}");
    assert!(hidden < 5.0 * named, "{hidden} s against {named} s");
    assert!(out.status.success(), "{said}");
    assert!(passes.contains(&given_up), "{passes:?}");
    assert!(said.contains("`search` went on without it"), "{said}");
    assert!(said.contains("given up after 1500000 steps"), "{said}");
    assert!(said.contains(after), "{said}");
    assert!(status == "admitted" && steps < 250_000, "{steps}: {said}");
    assert!(steps + kernel < 20_000, "{steps}, {kernel}");
    assert!(steps < 20_000, "{steps}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(marked.count(), 4);
    assert_eq!(of_t("behind", &behind).0, "admitted");
    assert_eq!(of_t("kept", &format!("{head}{kept}")).0, "admitted");
    assert_eq!(offered, ["seen", "near", "public"], "{said}");
    assert_eq!(said, "");
    assert_eq!(said, "");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "admitted", "{said}");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected");
    assert_eq!(status, "rejected", "{said}");
    assert_eq!(t["status"], "admitted", "{t}");
    assert_eq!(values, [&json!("1"), &json!("0")], "{held}");
    for (goal, refused, mended) in [
    for (tag, body) in [
    for (tag, call) in [
    for (tag, clauses) in [
    for (tag, fact, goal, list) in [
    for (tag, goal, args) in [
    for (tag, text) in [
    for (tag, text) in [
    for d in report("eta", text)["declarations"].as_array().unwrap() {
    for goal in ["f (k + 2) ≡ k", "f (g (k + 2) k 1) ≡ k"] {
    for goal in [holds.clone(), format!("P 0 × ({holds})")] {
    for name in ["first", "renamed"] {
    for words in [
    for words in [
    let (_, said) = of_t(
    let (_, said) = of_t("share-half", &half);
    let (a, b, c) = ("(upto 0 9000)", "(upto 0 9001)", "(upto 0 9002)");
    let (dir, _) = project("late-fit", "");
    let (dir, cache) = project("bundle", text);
    let (dir, cache) = project("private", text);
    let (dir, cache) = project("unread", text);
    let (dir, cache) = project(tag, &format!("{HEAD}{text}"));
    let (named, hidden) = (seconds("named", false), seconds("hidden", true));
    let (one, other) = ("In 0 (upto 0 9000)", "In 0 (upto 0 9001)");
    let (status, said) = of_t(
    let (status, said) = of_t(
    let (status, said) = of_t(
    let (status, said) = of_t(
    let (status, said) = of_t("again", &again);
    let (status, said) = of_t("deep-omega", &deep.replace(" fits 100", ""));
    let (status, said) = of_t("empty", &empty);
    let (status, said) = of_t("left", text);
    let (status, said) = of_t("lemma", "t : P (0 + 1)\nt = search mine\n");
    let (status, said) = of_t("lifted", text);
    let (status, said) = of_t("long", &format!("{GROWS}{long}\n"));
    let (status, said) = of_t("long-omega", &text("up x ≡ up (cz 50000000)"));
    let (status, said) = of_t("long-omega-no", &refused);
    let (status, said) = of_t("long-omega-parts", &parts);
    let (status, said) = of_t("no-lemma", "axiom Q : Type 0\nt : Q\nt = search mine\n");
    let (status, said) = of_t("none", &format!("{head}{none}"));
    let (status, said) = of_t("part", &format!("{GROWS}search (p0, ◌+◌)\n"));
    let (status, said) = of_t("plain", &format!("{GROWS}search plain\n"));
    let (status, said) = of_t("read-back", text);
    let (status, said) = of_t("seven-false", &text(&format!("{seven} ≤ a + b")));
    let (status, said) = of_t("share", &text("u ≤ v 0"));
    let (status, said) = of_t("share-told", &text("v 0 ≤ u"));
    let (status, said) = of_t("twice", &twice);
    let (status, said) = of_t("twice-in-place", &in_place);
    let (status, said) = of_t("twice-where", &with_where);
    let (status, said, (steps, _)) = all_of_t("in-place", &unfolding);
    let (status, said, (steps, _)) = all_of_t("round", &round);
    let (status, said, (steps, kernel)) = all_of_t("field-read-back", &text);
    let (status, said, _) = all_of_t(tag, text);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let after = "`i` = `0`. At the first part that is left, `omega` was tried too";
    let again = format!(
    let all = report["declarations"].as_array().expect("declarations");
    let asked = |tag: &str, text: &str| -> Option<Value> {
    let at = |p: &str| root.join(p).display().to_string();
    let before = "axiom f : ℕ → ℕ\naxiom g : ℕ → ℕ → ℕ → ℕ\naxiom e : (n : ℕ) → f (suc n) ≡ n\n\n";
    let behind = format!(
    let binders: String = (0..63)
    let cache = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
    let call = "search (member, left)";
    let case = "P (elim y as M [ one ↦ w (w one) | two ↦ w (w two) ])";
    let deep = text("up x ≡ up (cz 50000000)").replace("≤ slow n", "≤ deep n");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
    let empty = format!(
    let fact = "And (And (And (In m nil) ℕ) ℕ) ℕ → In m nil";
    let fields: String = (0..20)
    let given_up = serde_json::json!({ "form": "omega", "came_to": { "form": "given-up", "after": 3_000_000 } });
    let half = text("v 0 ≤ u").replace("search arith", "search arith fits 500");
    let head = "\
    let head = "\
    let held = &refused["refusal"]["matter"];
    let holds = format!("{seven} ≤ a + b + c + d + e + f + g");
    let in_place = (twice.replace("400", "3000"))
    let kept = "t : (n : ℕ) → n < 2 ^ 63 → P n\nt n h = search (lt-R, R-P)\n";
    let lets: String = (2..=26)
    let long = format!("search ({})", ["p0"; 46].join(", "));
    let marked = notes.filter(|it| it.contains("‹private scratch.Other.R.shut›"));
    let names = "result component first computed seen near dear bound public".split(' ');
    let names: String = (0..63).map(|h| format!("h{h} ")).collect();
    let none = "t : (n : ℕ) (xs : List) → n < 2 ^ 63 → In n xs\nt n xs h = search (member)\n";
    let not_read = "axiom Q : Type 0\nt : Q\nt = search mine\n";
    let notes = said.split("`search` stands in").skip(1);
    let notes = said.split("`search` stands in").skip(1);
    let of = "(n : ℕ) (xs ys : List) → n < 2 ^ 63 → And (And (And (In n xs) ℕ) ℕ) ℕ → In n xs";
    let of = |goal: &str, by: &str| {
    let offered: Vec<&str> = names
    let offered: Vec<bool> = notes.map(|it| it.contains("write that term")).collect();
    let other = "from Prim.Native.Nat use ℕ, ◌≤◌, ◌+◌
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let parts = format!(
    let passes = t["errors"][0]["matter"]["found"]["searched"]["passes"]
    let passes = |tag: &str, text: &str| -> Vec<Value> {
    let project = format!(
    let refused = asked(
    let refused = text("slow 50000000 ≤ up x → up x ≡ 1").replace("t : (x", "abbrev t : (x");
    let report = report("share-data", &text("v 0 ≤ u"));
    let report = report(tag, text);
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
    let round = format!(
    let rules = (1..8).map(|i| {
    let said = said.join(" ");
    let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    let said: Vec<String> = (t["errors"].as_array().into_iter().flatten())
    let seconds = |tag: &str, hidden: bool| {
    let seven = "(a - b) + (c - d) + (e - f) + (g - h) + (b - a) + (d - c) + (f - e)";
    let steps = t["steps"]["elaboration"].as_u64().expect("steps");
    let steps = |which: &str| t["steps"][which].as_u64().unwrap();
    let t = (report["declarations"].as_array().unwrap().iter())
    let t = (report["declarations"].as_array().unwrap().iter())
    let t = all.last().expect("t");
    let text = "\
    let text = "data Fin : ℕ → Type 0 where
    let text = "data Two : Type 0 where
    let text = "from Prim.Native.Nat use ℕ
    let text = "from std.Logic use ◌↔◌
    let text = "mod Other
    let text = "record Big (A : Type 0) : Type 1 where
    let text = "record Box : Type 0 where
    let text = format!(
    let text = |goal: &str| {
    let text = |goal: &str| {
    let text = |goal: &str| {
    let told = "if `n + 1` is to meet `suc n`";
    let twice = format!(
    let unfolding =
    let values: Vec<&Value> = (held["found"]["fails_at"].as_array().unwrap().iter())
    let with_where = twice.replace("g1, g2)\n", "g1, g2, w)\n  where\n    w : ℕ\n    w = 3\n");
    seconds("libraries", false);
    serde_json::from_slice(&out.stdout).expect("a report")
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("Lib.antt"), text).unwrap();
    std::fs::write(dir.join("Other.antt"), other).unwrap();
    use serde_json::{Value, json};
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
    };
    };
    };
  "mounts": {{ "native": "{}", "std": "{}" }} }}"#,
  [] : Lst A
  a_premise : (Q : ℕ × ℕ → Type 0) → ((x y : ℕ) → Q (x, y) → P x) → Q p → P p.0
  a_premise Q at q = search
  abbrev f : Two → Two
  abbrev g : Two → Two
  after_the_others : ((x y : ℕ) → g (x, y) ≡ x) → g p ≡ 5 → g p ≡ 5
  after_the_others at m = simp (at, m)
  any : Type ℓ → Two
  apart : ((x : ℕ) → g (x, x) ≡ x) → g p ≡ p.0
  apart at = simp at
  arrow : ((A : Alg) (e : A.R) (a b : ℕ) → (K A e a → K A e b) ↔ K A e (a + b)) → K nat_alg e 1 → K nat_alg e 2
  arrow l = simp l h
  at : (i : ℕ) → i < a → i < b
  at_a_unit : (k : ℕ × Unit {0} → ℕ) (c : Unit {0}) (q : ℕ × Unit {0}) → ((x : ℕ) → k (x, c) ≡ x) → k q ≡ q.0
  at_a_unit k c q at = simp at
  base : Good (λ w. w)
  beside_a_late_fit : ((x y : ℕ) → g (x, y) ≡ x) → ((n : ℕ) → less n 0 ≡ n) → P (p.0 + a) → P (g p + less (suc a) 1)
  beside_a_late_fit at l q = search (at, l, q)
  by_hlevel : (R : ℕ × ℕ → Type 0) → ((x y : ℕ) → IsProp (R (x, y))) → IsProp (R p)
  by_hlevel R at = hlevel
  by_omega : ((x y : ℕ) → x ≤ g (x, y)) → p.0 ≤ g p + 1
  by_omega at = omega (arith, at)
  by_rw : ((x y : ℕ) → g (x, y) ≡ x) → g p ≡ p.0
  by_rw at = rw at (λ _. p.0)
  by_search : ((x y : ℕ) → P (g (x, y))) → P (g p)
  by_search at = search
  by_simp : ((x y : ℕ) → g (x, y) ≡ x) → g p ≡ p.0
  by_simp at = simp at
  cons : ℕ → List → List
  cz : ℕ → Z
  end link : Tag
  ensures : Below a new
  f x = elim x as M [ one ↦ h one | two ↦ h two ]
  fits : Big (new < 9)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  g x = elim x as M [ one ↦ h one | two ↦ h two ]
  handed_NAME : L7 P y
  handed_NAME r0 r1 r2 r3 r4 r5 r6 u = search
  high : ℕ
  it : A
  it : P
  low : ℕ
  more : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))
  more : ℕ
  new : ℕ
  next : Fin 3 → Fin 3
  nil : List
  nil : Two
  nil : W
  one : Call a
  one : One
  one two : Two
  op : ℕ → ℕ → Stmt
  p : ℕ → W → W
  pair : ((A : Alg) (e : A.R) (a b : ℕ) → (K A e a × K A e b) ↔ K A e (a + b)) → K nat_alg e 1 × K nat_alg e 2
  pair l = simp l h
  projected : ((c : ℕ × ℕ) → g (c.0, c.1) ≡ c.0) → g p ≡ p.0
  projected at = simp at
  pub seen : ℕ
  R : Type 0
  searched : b.low ≤ room b
  searched = search (enough _ h)
  shut : ℕ
  solved_in_part : b.low ≤ room b + 1
  solved_in_part = omega (arith, enough _ h)
  start : Fin 3
  stop : Fin 3
  the_long_way : ((x : ℕ) → g ((h x).0, (h x).1) ≡ x) → g (h a) ≡ a
  the_long_way at = simp at
  the_other_way : ((x : ℕ) → g (h x) ≡ x) → g ((h a).0, (h a).1) ≡ a
  the_other_way at = simp at
  told_later : (R : ℕ × ℕ → ℕ × ℕ → ℕ → Type 0) → ((c : ℕ × ℕ) (w : ℕ) → IsProp (R (c.0, w) c w)) → IsProp (R p (p.0, a) p.1)
  told_later R at = hlevel
  two : Call one.new
  ◌∷◌ : A → Lst A → Lst A
"
"
",
";
";
";
";
";
";
";
";
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search L` tries `omega` where `L` holds its kit (spec §4.13, "Arithmetic"), through the built binary, over the real libraries.
/// [`of_t`], and the steps that `t` took: to elaborate, and the kernel's.
/// `antt report` of a file with `HEAD` and `text`: the report.
/// `omega`'s attempt has a share of steps of its own, so that it does not end the call before the searches that come after it. Here it has 63 records of twenty facts to read, all their atoms
/// `omega`'s first look at a goal that it does not read costs no read-back of that goal. Here its head form is the eliminator of a function over `Mu`. Measured: 40,329 steps
/// `rw` and `cc` say that a native `n + 1` is no successor, and the law that they name serves.
/// a `where` block binds it, and in the other by a name that can be written. No step counts a print. Measured on release builds: 2.4 s against 0.15 s while `omega`'s first
/// A call that is admitted does not pay for the words of refusals that nobody hears. In one text the goal holds a long list sixteen times by a name that a print must unfold, since
/// A fact that a lemma yields forward and that computes at length is left out, and the search goes on.
/// A PART OF THE CALL'S OWN GOAL IS A GOAL OF THE CALL'S OWN. `omega` was asked at the whole goal and never at a part of a product, so a product with
/// A project of its own beside the libraries, whose one file is `text`: its folder, and the cache.
/// A proof that takes another module's private field of what a variable gives is not offered; it has the mark unless the variable's type has to be computed.
/// A read-back stops at the share too. The state after nine statements is a graph whose tree grows sixfold a statement: written out it does not fit in a call's ten million steps. A
/// calls of one function, each compared with every other. `search` gives the attempt up, and a search proves the goal by a field of the nearest hypothesis, with nothing said. Where no
/// hypothesis about it merely stands in reach. The goal is proved by a field, so by a search that comes after `omega`.
/// look and the early turn of `grind` printed the goal whole, and under twice the second since.
/// Many splits, at the goal and at a part of it beside one that takes a lemma. A false goal is refused with values.
/// Of the declaration `t`: its status, and all that is said of it, errors and notes, in one line.
/// One long computation inside `omega` does not end the `search` that asked it.
/// one part for a listed term and one for `omega` was refused, though the same list closes each part by itself.
/// search does, the refusal says that the attempt was given up.
/// The last try, which reads numerals as successors, finds the argument of a function field, also after that type was met under a field that was left.
/// The listed record's type is small, and its value holds a graph that `let`s have made, whose tree has 2²⁶ leaves. The goal is proved by a field of `c`.
/// The matcher that the tactics share reads a record value against a variable by η, either way round.
/// Two functions hold one node for equal cases or one each, by how they came into the session. No verdict turns on that.
/// Under `×` and `→` too, the type of an argument may project from a bundle that has unfolded.
/// What `omega` came to is data of `search`'s refusal: the pass `omega` among its `passes`, as `antt report` writes it.
/// Where a part is not proved, the goal's refusal goes on to say which, and what that part's own searches came to, `omega`'s words among it.
/// while the look read it back.
abbrev All : ℕ → Type 0
abbrev body : Lst Stmt
abbrev bound : All
abbrev by-tag : Tag → Sig {0} One
abbrev Cell : Type 0
abbrev component : (p : R × R) → Up p.0
abbrev computed : (g : (n : ℕ) → F n) → Up (g 2)
abbrev dear : (g : (n : ℕ) → F n) → (g 300000).seen ≤ (g 300000).seen + 1
abbrev deep : ℕ → ℕ
abbrev F : ℕ → Type 0
abbrev first : (p : (ℕ → R) × ℕ) → Up (p.0 0)
abbrev Fits : Box → Type 0
abbrev Flat : Mu One sigs one → Type 0
abbrev hd : St → Cell
abbrev L0 : (Two → Type 0) → Two → Type 0
abbrev len : List → ℕ
abbrev less : ℕ → ℕ
abbrev less : ℕ → ℕ → ℕ
abbrev M : Two → Type 0
abbrev nat_alg : Alg
abbrev near : (g : (n : ℕ) → F n) → (g 2).seen ≤ (g 2).seen + 1
abbrev onto : ℕ → ℕ → List → List
abbrev pub All : Type 0
abbrev pub Up : R → Type 0
abbrev public : (f : ℕ → R) → (f 0).seen ≤ (f 0).seen + 1
abbrev rd : ℕ → St → Cell
abbrev result : (f : ℕ → R) → Up (f 0)
abbrev run : Lst Stmt → St → St
abbrev seen : (g : (n : ℕ) → F n) → (g 2).seen ≤ (g 2).seen + 1
abbrev setV : ℕ → Cell → Cell
abbrev sigs : One → Sig {0} One
abbrev size {ℓ} : Two {ℓ} → ℕ → ℕ
abbrev slow : ℕ → ℕ
abbrev St : Type 0
abbrev tl : St → St
abbrev twice : ℕ → ℕ
abbrev upto : ℕ → ℕ → List
abbrev wr : ℕ → Cell → St → St
abbrev X : (ℕ → ℕ) → ℕ → ℕ → ℕ
All (suc n) = All n
All = (f : ℕ → R) → Up (f 0)
All zero = ℕ
axiom again : (a b : ℕ) → a < b → In a (upto 1 b)
axiom all : (a b : ℕ) → a < b → All b
axiom And : Type 0 → Type 0 → Type 0
axiom empty : (a : ℕ) → In a nil → P a
axiom hv : (n : ℕ) → up (cz n) ≤ slow n
axiom In : ℕ → List → Type 0
axiom left : (A B : Type 0) → And A B → A
axiom lt-R : (a b : ℕ) → a < b → R a b
axiom member : (a b : ℕ) → a < b → In a (upto 0 b)
axiom next : (a : ℕ) → P a → In a nil
axiom P : ℕ → Type 0
axiom p0 : P 0
axiom R : ℕ → ℕ → Type 0
axiom R-P : (a b : ℕ) → R a b → P a
axiom right : (A B : Type 0) → And A B → B
axiom small {ℓ} : (o : Two {ℓ}) (n : ℕ) → size o n ≤ 1
axiom some : (a b : ℕ) (xs : List) → In a (cons b xs) → a < 2 ^ 63 → P a
axiom step : (n : ℕ) → P n → P (n + 1)
axiom strict : (a b : ℕ) → a < b → P (suc (len (upto 0 b)))
axiom then : (a b c : ℕ) → Below a b → Below b c → Below a c
axiom up : Z → ℕ
body = op 0 3 ∷ op 1 4 ∷ op 2 5 ∷ op 3 6 ∷ op 4 7 ∷ op 0 8 ∷ op 1 3 ∷ op 2 4 ∷ op 3 5 ∷ []
bound = search arith
by-tag end = record { Shape = Unit {0}; count = λ _ n. n }
by-tag link = record { Shape = ℕ; count = λ _ n. one ∷ n }
Cell = ℕ × ℕ
component p = search arith
computed g = search arith
Cons x r = sup (link, x) (cons r nil)
const GROWS: &str = "t : (i n : ℕ) → i < n → i + i + 2 ≤ n + n\nt i n h = ";
const HEAD: &str = "\
data Good : (W → W) → Type 0 where
data List : Type 0 where
data Lst (A : Type 0) : Type 0 where
data One : Type 0 where
data Stmt : Type 0 where
data Tag : Type 0 where
data Z : Type 0 where
dear g = search arith steps 5000
deep (suc n) = less (deep n)
deep zero = 0
enough : (b : Box) → Fits b → b.low ≤ room b
enough b h = omega arith
F (suc n) = F n
F zero = R
first p = search arith
Fits b = b.low ≤ b.high
Flat (Cons x r) = (x ≡ 0) × Flat r
Flat Nil = Unit {0}
fn a_bundle_that_unfolds_is_read_under_binders() {
fn a_field_of_a_value_that_shares_costs_little() {
fn a_function_field_gives_its_argument_after_fields_were_left() {
fn a_goal_of_arithmetic_is_proved_where_the_list_holds_the_kit() {
fn a_goal_that_omega_does_not_read_is_not_read_back() {
fn a_goal_that_prints_long_takes_about_as_long_to_prove() {
fn a_look_at_a_fact_that_computes_at_length_is_broken_off() {
fn a_proof_with_a_private_field_is_not_offered() {
fn a_read_back_stops_at_the_share() {
fn a_record_that_holds_no_type_is_entered_whatever_its_universe() {
fn a_record_value_fits_a_variable_by_its_fields() {
fn a_refusal_gives_omegas_own_words() {
fn a_search_goes_on_without_an_omega_that_computes_too_long() {
fn a_verdict_does_not_turn_on_which_nodes_are_shared() {
fn all_of_t(tag: &str, text: &str) -> (String, String, (u64, u64)) {
fn an_attempt_that_takes_long_is_given_up_and_the_searches_go_on() {
fn in_a_signature_the_proof_is_told() {
fn it_has_the_hypotheses_their_fields_and_the_listed_statements() {
fn many_splits_at_the_goal_and_at_a_part() {
fn of_a_part_that_is_not_proved_omegas_own_words_are_told() {
fn of_t(tag: &str, text: &str) -> (String, String) {
fn omega_is_asked_at_each_part_of_a_goal_that_is_a_pair_or_a_record() {
fn one_more_is_told_from_a_successor() {
fn project(tag: &str, text: &str) -> (PathBuf, PathBuf) {
fn report(tag: &str, text: &str) -> serde_json::Value {
fn what_omega_came_to_is_data() {
fn what_the_search_proves_it_still_proves() {
fn without_the_kit_nothing_is_tried_and_nothing_is_said() {
from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌^◌, ◌≤◌, ◌<◌
from Prim.Native.Nat use ℕ, zero, suc, ◌≤◌, ◌+◌
from Prim.Native.Nat use ℕ, ◌+◌
from Prim.Native.Nat.Arith use arith
from Prim.Native.Nat.Arith use arith
from Prim.Native.Nat.Arith use arith
from scratch.Other use R, Up, All
from std.List use ◌∷◌
from std.Path use ◌≡◌
from std.Path use ◌≡◌
from std.Sorted use Sig, Mu, sup, nil, cons
hd (x ∷ xs) = x
hd [] = (0, 0)
infixr 5 ◌∷◌
L0 P y = Two → CASE
late_NAME : (h : Two → Two) (Q : Two → Type 0) → ((x : Two) → Q (f h x)) → (y : Two) → Q (g h y)
late_NAME h Q at y = search at
len (cons x xs) = suc (len xs)
len nil = 0
less (suc m) (suc n) = less m n
less (suc m) zero = suc m
less (suc n) = n
less zero = 0
less zero n = zero
M _ = Two
mod _ (b : Box) (h : Fits b) where
mod _ (g : ℕ × ℕ → ℕ) (h : ℕ → ℕ × ℕ) (p : ℕ × ℕ) (a : ℕ) where
mod _ (h : Two → Two) where
mod _ (K : (A : Alg) → A.R → ℕ → Type 0) (e : ℕ) (h : K nat_alg e 3) where
mod common;
nat_alg = record { R = ℕ }
near g = search arith steps 5000
Nil = sup (end, tt) nil
onto a (suc n) l = onto (a + 1) n (cons a l)
onto a zero l = l
pattern abbrev Cons : ℕ → Mu One sigs one → Mu One sigs one
pattern abbrev Nil : Mu One sigs one
pub record R : Type 0 where
public f = search arith
rd (suc n) u = rd n (tl u)
rd zero u = hd u
record Alg : Type 1 where
record Below (a b : ℕ) : Type 0 where
record Call (a : ℕ) : Type 1 where
record Calls (a : ℕ) : Type 1 where
record Holds (P : Type 0) : Type 0 where
record Walk : Type 0 where
result f = search arith
room : Box → ℕ
room b = b.high + b.more
ruleset mine = (p0, step, arith)
ruleset outer = (mine)
ruleset plain = (p0, step)
RULESmodule _ (P : Two → Type 0) (y : Two) (A B C D : Type 0) (good : (x : Two) → A → P x) (a : B → A) (b : C → B) (c : D → C) (d : D) where
run (op k d ∷ ss) u = run ss (wr 2 (setV ((rd 2 u).0 + (rd 1 u).0) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))
run [] u = u
seen g = search arith
setV v c = (v, c.1)
sigs _ = record { Shape = (t : Tag) × (by-tag t).Shape; count = λ a. (by-tag a.0).count a.1 }
size (any _) n = 1
size nil n = twice n
slow (suc n) = slow n
slow zero = 0
St = Lst Cell
t : (a : ℕ) (c : Calls a) → Below a c.two.new
t : (a b : ℕ) (x y : Z) → x ≡ cz 50000000 → y ≡ cz 50000000 → a ≤ b → Good (λ w. p a w) × (up x ≡ up (cz 50000000)) × (up y ≡ up (cz 50000000)) × (a + 1 ≤ b + 3)
t : (f : ℕ → ℕ) (n m z w : ℕ) (h : X f n m ≤ z) (c : (z ≤ w) × Unit {0}) → z ≤ w
t : (l : Mu One sigs one) → Holds (Flat l) → Flat l
t : (x : Fin 3) → w.next x ≡ x
t a b x y e e' h = search (arith, hv, base, more) fits 100
t a c = search (then, arith)
t f n m z w h c = search mine
t l h = search arith
t n = search (mine, small)
t x = λ i. x
t {κ} : (n : ℕ) → size {κ} nil n + size {κ} nil (n + 3) < 5
tl (x ∷ xs) = xs
tl [] = []
twice (suc n) = twice n * twice n
twice zero = 1
unfolding room
unfolding w
Up r = r.shut ≤ r.shut + 1
upto a n = onto a n nil
use std::path::{Path, PathBuf};
use std::process::Command;
w : Two → Two
w : Walk
w = search fz
w x = x
wr (suc n) c u = hd u ∷ wr n c (tl u)
wr zero c u = c ∷ tl u
X f n m = (rd 2 (run body ((0, 0) ∷ (f n, 0) ∷ (m, 0) ∷ []))).0
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
