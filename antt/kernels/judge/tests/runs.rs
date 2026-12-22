





















































































                "U {} t t",
                "{name} : Path N (all (two (\\nat {half}))) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
                (0..40).fold("z".to_string(), |n, _| format!("(s {n})"))
                .for_each(|(name, answer)| assert_eq!(*answer, wanted(name), "{name}: {head:?}"));
             all : L → N\nall = λ l. elim L {{0}} (λ _. N) zero (λ t r. plus {} r) l\n\n{}{}",
             len : L → N\nlen = λ l. elim L {{0}} (λ _. N) zero (λ _ r. {}) l\n\n\
            "  q{} : (x : D) → (i : 𝕀) → D [i = 0 ↦ q{k} (q{k} x 0) 0]\n",
            "",
            "B → ".repeat(pad),
            "data M : Type 0 where\n  mn : M\n  mc : N → M → M
            "data T : Type 0 where\n  lst : (l : L) → T\n  node : (a : T) → (g : B → T) → T
            "elim N {{0}} (λ _. B → B) ({base}) (λ _ h a. h ({step} a)) (s (s (s (s (s z))))) y"
            "f (\\nat 40) (suc (g (pr zero zero)))",
            "head : L → B\nhead = λ l. elim L {{0}} (λ _. B) f (λ b _ _. b) l
            "N → N",
            "pad : {}B\npad = {}t\n\nlast : (n : N) → B → Fn n\nlast = λ n. elim N {{0}} (λ n. B → Fn n) (λ b. b) (λ _ h b c. h c) n\n\n{}",
            "t",
            "w : B → B\nw = λ y. {all} y\n\nclaim : (P : B → Type 0) → P (w t) → P t\nclaim = λ P p. p"
            "{defined}\n\n{}",
            "{name} : (P : B → Type 0) → let y : B = t in P ({run}) → P {end}\n{name} = λ P p. p\n\n"
            "{name} : let make : N → M = {make} in Path N ({both}) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
            "{}\n\n-- Tails.\n\ntwo : N → L\ntwo = λ n. elim N {{0}} (λ _. L) nil (λ _ r. cons (cons r)) n\n\n\
            "{}\n\nK : N → N → N\nK = λ a b. a\n\nD : (N → N) → N → N\nD = λ h a. h a
            "λ _. ".repeat(pad),
            "λ x. elim N {0} (λ _. N) (# x) (λ _ h. h) (# x)",
            "λ x. x",
            &format!(
            (all.iter())
            )
            ),
            + "loop : N → N\nloop = λ n. elim N {0} (λ _. N) z (λ _ h. d40 h) n";
            .1
            .expect("the claim")
            .last()
            1108 * ((1 << 41) - 1)
            [at("K x"), at("lp")].into_iter().chain((0..20).map(one)),
            [call, format!("\\nat {n}")]
            below.expect("items"),
            below.expect("the items below"),
            claim("claim", &[(&format!("loop {} nil", num(8_000)), "t")])
            claim("claim", &pairs),
            claim("no", sum + 1),
            claim("yes", sum),
            defined,
            dropped(&defined, (0..600).map(one));
            format!(
            format!("(mk (\\nat {}) ({l} h)).0 x ({at})", k % 300)
            format!("(mk ({f} (\\nat {}))).0 {at} (\\nat 0)", k / 2)
            format!("λ k. elim N {{0}} (λ _. M) (mc k mn) (λ p r. mc ({each}) r) (\\nat 20000)");
            half => format!("(and {} {})", all(from, half), all(half, to)),
            half if half == from => format!("x{from}"),
            k + 1
            let all = common::answers(&format!("{below}\n\n-- {unit}"), 1 << 25, 1 << 30);
            let at = ["x", "y"][k % 2];
            let at = at[k / 300].replace('#', &format!("(up (h (\\nat {k})))"));
            let call = format!("fst (f (\\nat {n}) (mk (\\nat {n}) (\\nat {b})))");
            let half = cells / 2;
            let head = unit.lines().next();
            let left = |k: usize| side(k, "la", ["mc x mn", longer]);
            let one = |k: usize| [left(k), side(k, "lb", ["mc y mn", "#"])];
            let wanted = |name: &str| if name == "no" { NO } else { YES };
            list("mc zero mn")
            list("mn"),
            String::from_iter(lets)
            sucs(above, "(len t)"),
            sucs(each, "r"),
            tower("B → B → T", &first, "λ w x. node (# w x) (λ _. # w x)")
            tower("L → B → B", "λ _ a. a", next)
            |end: &str| (0..100).fold(end.to_string(), |l, k| format!("mc (h (\\nat {k})) ({l})"));
            |k: usize, f: &str, n: usize| format!("K ({f} (\\nat {k})) (spin (\\nat {n}) x)");
         (plus ({again}) (plus (dear (suc p) (\\nat 1000)) ({again}))))))) k a o\n\n{}",
         (λ _ r a o. plus (plus o zero) (let q : P = pr a (\\nat 5) in let first : N = suc (g q) in let old : N = {old} in {eight} \
         (λ _ r a. plus (plus {seven} zero) (plus ({next}) ({next}))) k\n\n{}\n\n\
         -- It does not hide one that was made in its place.\n\n\
         -- It is still kept with its parts.\n\n\
         dear : N → N → N\ndear = λ a n. elim N {{0}} (λ _. N) zero (λ i r. plus (h a i (\\nat 12)) r) n\n\n\
         f : N → N → N → N\nf = λ k a o. elim N {{0}} (λ _. N → N → N) (λ a o. plus (plus o zero) ({eight} dear p (\\nat 300))) \
         f : N → N → N\nf = λ k. elim N {{0}} (λ _. N → N) (λ a. plus (plus {seven} zero) (dear a (\\nat 60000))) \
         f = λ x n. elim N {{0}} (λ _. N) zero (λ i r. plus r (log2 (elim N {{0}} (λ _. N) x (λ _ _. x) i))) n\n\n\
         g : P → N\ng = λ p. elim P {{0}} (λ _. N) (λ a _. up a (\\nat 1100)) p\n\n\
         h : N → N → N → N\nh = λ a i n. elim N {{0}} (λ _. N) (none a) (λ _ r. plus r zero) n\n\n\
         held : N → Q → N\nheld = λ n w. elim N {{0}} (λ _. Q → N) (λ _. zero) (λ _ r w. plus (r w) zero) n w\n\n\
         none : N → N\nnone = λ a. elim N {{0}} (λ _. N) zero (λ _ _. zero) a\n\n\
         plus (held (\\nat 3) (bq q)) (plus (walk (\\nat 8) old) (plus (dear p (\\nat 30000)) \
         up : N → N → N\nup = λ a n. elim N {{0}} (λ _. N) (none a) (λ _ r. suc r) n\n\n\
         walk : N → N → N\nwalk = λ n o. elim N {{0}} (λ _. N → N) (λ _. zero) (λ _ r o. elim N {{0}} (λ _. N) zero (λ a _. r a) o) n o\n\n\
         yes : Path N (f (pow (\\nat 2) (\\nat 1000000)) (\\nat 1000)) (\\nat 1000000000)\n\
         yes = ⟨_⟩ \\nat 1000000000",
        "\n\n",
        "and : B → B → B\nand = λ a b. elim B {{0}} (λ _. B) b f a
        "B → ".repeat(34)
        "B → ".repeat(n)
        "data D : Type 0 where\n  n : (x : D) → D\n  q0 : (x : D) → (i : 𝕀) → D [i = 0 ↦ n x]\n";
        "K : (i : 𝕀) → Type 0 → Type 0\nK = λ (i : 𝕀) X. X
        "let p : N = {} in let p : N = {} in",
        "same : (n : N) → B → Fn n\nsame = λ n b. elim N {{0}} Fn b (λ _ r _. r) n\n\ndeep : Fn {wide} → B → N → B\ndeep = λ g v n. elim N {{0}} (λ _. B) (g {}) (λ _ r. not (not r)) n\n\n",
        "v ".repeat(9_500)
        "wide : {}B\nwide = λ {names}. elim B {{0}} (λ _. B → B) (λ _. t) (λ _. t) t {body}",
        "{BELOW}second : {{0 : B; 1 : B}} → B\nsecond = λ x. x.1\n\nclaim : (P : B → Type 0) → P (second (record {{0 = {}; 1 = {}}})) → P {} → {{0 : P (second (record {{0 = t; 1 = t}})); 1 : P t}}\nclaim = λ P p q. record {{0 = p; 1 = q}}\n",
        "{name} : (P : B → {arrows}Type 0) → P (spin {warm} t){} → P t{}\n{name} = λ P p. p\n\n",
        "{wide}\n\nloop : N → B\nloop = λ n. elim N {{0}} (λ _. B) t (λ k h. elim B {{0}} (λ _. B) ({turn}) f h) n"
        "{}\n\ndata P : Type 0 where\n  pr : N → N → P\n\ndata Q : Type 0 where\n  bq : P → Q\n\n\
        "{}\n\nf : N → N → N\n\
        &text("a", 2, sum(3)),
        &text("b", 3, sum(2)),
        &text("c", 5, sum(5)),
        (all.iter()).for_each(|(name, answer)| assert_eq!(*answer, YES, "{name}"));
        )
        )
        )
        ) + "loop : N → N\nloop = λ n. elim N {0} (λ _. N) z (λ _ h. d40 h) n";
        ),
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
        .for_each(|(name, answer)| assert_eq!(*answer, YES, "{name}"));
        .iter()
        0 => "z".into(),
        [NO, NO, YES]
        [YES, NO, NO]
        _ => format!("(dbl {})", num(n / 2)),
        _ if n % 2 == 1 => format!("(s {})", num(n - 1)),
        answers(&(defined + &claims.concat()), 1 << 30),
        assert_eq!(answers(&text, 1 << 25), [YES]);
        assert_eq!(answers(&text, 1 << 28), [YES]);
        assert_eq!(answers(&text, 1 << 28), [YES]);
        assert_eq!(answers(&text, 1 << 30), [NO]);
        assert_eq!(answers(&text, 1 << 30), [YES]);
        below.expect("items"),
        below.expect("the items below")
        below.expect("the items below"),
        common::answers(&text, steps, 1 << 30)
        dropped(
        dropped("", (0..20).map(one));
        dropped("", (0..8).map(|k| [side(k, 3_000_000), side(k, 3_000_001)]));
        dropped(defined, (0..600).map(one));
        dropped(defined, [["x", "x"].map(String::from)].into_iter());
        dropped(defined, [[3_000, 40], [40, 20_000]].into_iter().map(one));
        dropped(defined, all.into_iter().map(|it| it.map(String::from)));
        each_unit_of(text.trim_end().to_string().leak());
        five = "(s (s (s (s (s z)))))",
        for longer in ["app # (mc y mn)", "app # mn"] {
        for unit in units {
        format!(
        format!(
        format!(
        format!("claim{at} : let c : B → B = wide {args}in (P : B → B → B → B → B → Type 0) → P (spin {warm} t) {uses} → P t t t t t\nclaim{at} = λ P p. p\n\n")
        format!("let k{k} : ({is} : 𝕀) → U {n} i → R = λ ({is} : 𝕀) x. x a in\n  ")
        holds(
        holds(&defined, &format!("spin (loop {}) t", num(5)), "t");
        holds(&defined, &format!("spin (loop {}) t", num(5)), "t");
        holds(&format!("w : B → B\nw = λ y. {all} y"), "w f", "f");
        holds(defined, &format!("F (mk {})", num(60)), "t");
        holds(defined, &format!("F {} t", num(5_000)), "t");
        holds(defined, &format!("tw {long} t"), "t");
        is_identity(&tower("B → B", "λ x. x", &format!("λ x. {THRICE}")), "d40");
        let (ends_t, ends_f) = (format!("{many}t"), format!("{many}f"));
        let all = [["K x (lp y)", "K x y"], ["d (lp x) k s", "d x k s"]];
        let all = format!("let g0 : B → B = λ x. x in {}g40", String::from_iter(lets));
        let all = thread.expect("a thread").join().expect("answers");
        let all = Vec::from_iter((1..300).map(one));
        let args = String::from_iter((0..n).map(|k| if k == at { "f " } else { "t " }));
        let ask = move || common::answers(&text, 1 << 22, 1 << 28);
        let at = |f: &str| [format!("{f} (spin (\\nat 200000) y)"), format!("{f} y")];
        let base = format!("λ a. elim B {{0}} (λ _. B) f f {on}");
        let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
        let below = units.next().expect("the items below");
        let both = "plus (sum (make (\\nat 0))) (sum (make (\\nat 1)))";
        let claim = |name: &str, sum: usize| {
        let dear = |k: usize| format!("(bomb {})", num(k % 2));
        let defined = "d : N → (N → U) → (U → N) → N\nd = λ a k s. s (k a)";
        let defined = "data P : Type 0 where\n  mk : N → N → P\n  mq : N → P
        let defined = "F : N → B → B
        let defined = "mk : N → N\nmk = λ n. elim N {0} (λ _. N) (\\nat 0) (λ _ r. suc r) n
        let defined = "mk : N → W\nmk = λ n. elim N {0} (λ _. W) leaf (λ _ h. sup (λ _. h)) n
        let defined = "mk : N → {0 : N → N → N}\nmk = λ v. record {0 = λ x y. elim N {0} (λ _. N) x (λ _ r. plus v r) y}";
        let defined = "tw : N → B → B
        let defined = "U : N → B → B → B
        let defined = format!(
        let defined = format!(
        let defined = tower(
        let defined = tower("N → N", "λ x. x", next)
        let each = format!("let q : N = p in times q (\\nat {by})");
        let first = format!("λ w x. elim B {{0}} (λ _. T) (lst {long}) (lst (map {long})) w");
        let lets = (1..=40).map(|k| format!("let g{k} : B → B = λ x. {} in ", next(k)));
        let lets = pairs.map(|[a, b]| format!("let p : Q ({a}) → Q ({b}) = λ z. z in "));
        let list =
        let long = (0..23).fold("z".to_string(), |n, _| format!("(s {n})"));
        let long = format!("(rep {} x)", num(60_000));
        let make =
        let mut pairs = Vec::from_iter(few.iter().map(|it| (&it[..], &it[it.len() - 1..])));
        let mut units = file.split("\n\n-- ");
        let n = (0..k).fold("z".to_string(), |n, _| format!("(s {n})"));
        let next = "λ l a. elim B {0} (λ _. B) (# (tail l) (not a)) (# (tail l) a) (head l)";
        let next = "λ x. elim N {0} (λ _. N → N) # (λ _ h. h) (# x) x";
        let next = |k: usize| THRICE.replace('#', &format!("g{}", k - 1));
        let one = |[n, b]: [usize; 2]| {
        let one = |k: usize| [side(k, "h", 3_000_000), side(k, "D h", 3_000_001)];
        let one = |k: usize| [side(k, "spin (\\nat 100000)"), side(k, "h")];
        let one = |k: usize| [side(k, "t", &dear(k)), side(k, "(not f)", "t")];
        let pairs = Vec::from_iter(all.iter().map(|[a, b]| (&a[..], &b[..])));
        let run = format!(
        let run = format!("deep (same {wide} t) f {}", num(depth));
        let side =
        let side = |k: usize, b: &str, dropped: &str| format!("K (spin {} {b}) {dropped}", num(k));
        let side = |k: usize, f: &str| {
        let side = |k: usize, l: &str, at: [&str; 2]| {
        let side = |k: usize, n: usize| format!("K x (spin (\\nat {}) (h (\\nat {k})))", n + 2 * k);
        let sum = each * cells * (cells - 1) / 2 + above * cells;
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!("K : B → B → B\nK = λ a b. a\n\n{}", claim("claim", &pairs));
        let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
        let uses = "(c t) (c f) (c (spin (s z) t)) (c (spin (s z) f))";
        let warm = num(20_000);
        list,
        match (from + to) / 2 {
        num(20_000),
        num(80),
        pairs.push((&ends_t, &ends_f));
        side(0),
        side(1)
        slow.to_string() + &text("claim0", "a", "not", "t") + &text("claim1", "y", "slow", "f");
        spin(120_001),
        spin(120_002),
        spin(200_000),
        String::from_iter((1..=60).map(|k| format!("let y{k} : Type 0 = K i y{} in ", k - 1)));
        String::from_iter(uses),
        sucs(4, "a"),
        sucs(4, "p")
        text += &claim(&format!("claim{k}"), &[(&run, ["t", "f"][k % 2])]);
        Vec::from_iter(all.iter().rev().take(3).map(|it| it.1)),
        yes(
        yes("f (\\nat 50) (\\nat 1) zero", 1108 * ((1 << 51) - 2)),
        |f: &str, sum: u64| format!("yes : Path N ({f}) (\\nat {sum})\nyes = ⟨_⟩ \\nat {sum}");
        }
        }
        }
        };
        };
        };
        };
    #[cfg_attr(antt_lower_at_once, ignore = "this build meets the limit")]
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
    (all.iter().zip([YES, NO].iter().cycle())).for_each(|(a, b)| assert!(a == b || *a == LIMIT));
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
    .concat();
    // (so many cells, successors for each, and successors above each length)
    /// A call on small data runs until the tables have forgotten it, and makes it again.
    /// A tube that was compared with the cap, a numeral, is computed when the composition is.
    /// Both roads come to an endless pair, above which waits a type of one element that takes long to compute; another
    /// Both sides of the argument that each use drops recur; the same after a pair that is dropped, and then needed.
    /// Each level is met twice, and between the two lies the comparison of long lists.
    /// Each use drops another pair of recursions.
    /// Each use drops one of two arguments on which an attempt was given up.
    /// Fields of instances that are not equal as functions, each met twice.
    /// Fields that are equal as functions, at long arguments that they drop.
    /// Over numerals, with short limits: each pair is equal.
    /// such pair has been refused before.
    /// What follows a case is not lowered anew for each of its paths without end.
    ]
    assert!(all.is_sorted_by(|a, b| a >= b), "{all:?}");
    assert_eq!(
    assert_eq!(
    assert_eq!((&all[..2], all.last()), (&[YES, NO][..], Some(&LIMIT)));
    assert_eq!((all[0], all[15]), (LIMIT, YES), "{all:?}");
    assert_eq!(all.last().expect("an item").1, YES);
    assert_eq!(all[0].1, YES);
    assert_eq!(answers(&both, 1 << 28), [NO, YES]);
    assert_eq!(answers(&text, 1 << 28), [NO]);
    assert_eq!(answers(&text, 1 << 28), [YES]);
    assert_eq!(answers(text.trim_start(), 1 << 28), [YES]);
    claims.into_iter().map(|it| it.1).collect()
    const THRICE: &str = "elim B {0} (λ _. B) (# x) (# x) (# x)";
    each_unit_of(include_str!("long_runs.core.antt"));
    each_unit_of(include_str!("natives.core.antt"));
    each_unit_of(text.leak());
    fn a_call_that_makes_its_argument_again() {
    fn a_method_that_is_a_name() {
    fn a_pair_that_both_roads_come_to_in_vain() {
    fn a_tube_that_comes_to_a_numeral() {
    fn a_yes_over_long_lists() {
    fn all(from: usize, to: usize) -> String {
    fn an_argument_before_and_after_it_is_forced() {
    fn an_argument_that_the_last_case_forces_through_a_call() {
    fn arguments_that_apply_the_hypothesis() {
    fn dropped(defined: &str, pairs: impl Iterator<Item = [String; 2]>) {
    fn functions_bound_by_lets() {
    fn hypotheses_of_a_field_with_a_domain() {
    fn many_arguments_of_fields_compared_in_vain() {
    fn many_fields_compared_in_vain() {
    fn many_pairs_of_recursions() {
    fn many_paths_take_little_room() {
    fn many_uses_of_arguments_that_are_dear() {
    fn many_uses_of_one_pair_of_recursions() {
    fn small_definitions() {
    fn the_base_case_of_a_recursion() {
    for (cells, each, above) in [(300_000, 1, 0), (100_000, 2, 1), (100_000, 4, 3)] {
    for (k, depth) in depths.enumerate() {
    for pad in 0..4 {
    format!(
    holds(&defined, &format!("loop {}", num(50)), "t");
    let (arrows, warm) = ("B → ".repeat(pairs.len()), num(20_000));
    let (claims, others): (Vec<_>, _) = all.into_iter().partition(|it| it.0.starts_with("claim"));
    let (old, again) = (sucs(7, "first"), "r (suc (g q)) old");
    let (seven, next) = (sucs(7, "a"), "r (suc (g (pr a zero)))");
    let all = all(0, n);
    let all = answers(&text, (1 << 25) - 2048);
    let all = thread.expect("a thread").join().expect("answers");
    let all = thread.expect("a thread").join().expect("answers");
    let all = thread.expect("a thread").join().expect("answers");
    let all = thread.expect("a thread").join().expect("answers");
    let all = thread.expect("a thread").join().expect("answers");
    let ask = move || common::answers(&text, 1 << 17, 1 << 30);
    let ask = move || common::answers(&text, 1 << 23, 1 << 28);
    let ask = move || common::answers(&text, 1 << 23, bytes);
    let ask = move || common::answers(&tower, u64::MAX, 1 << 40);
    let ask = move || Vec::from_iter((1..=16).map(|k| within(k * 30_000)));
    let ask = move || {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let below = include_str!("natives.core.antt").split("\n\n-- ").next();
    let body = (0..40).fold("x1".to_string(), |t, _| format!("(spin z {t})"));
    let both =
    let calls = ["t", "f", "(spin (s z) t)", "(spin (s (s z)) t)"].map(|x| format!("{f} {x}"));
    let claims = [0, n - 1, n].map(|at| {
    let defined = format!(
    let defined = format!(
    let depths = (1..40).map(|k| k * k * 200);
    let eight = format!(
    let face = |k: usize| {
    let few = ["t t", "t f", "f t", "f f"].map(|args| format!("last (s z) {args}"));
    let first =
    let lets =
    let list = "data M : Type 0 where\n  mn : M\n  mc : N → M → M
    let many = format!("last {} {}", num(16_385), "t ".repeat(16_385));
    let mut text = format!(
    let n = 16_500;
    let names = String::from_iter((0..34).map(|k| format!("x{k} ")));
    let names = String::from_iter((0..n).map(|k| format!("x{k} ")));
    let one = |k: usize, body: &str| format!("d{k} : {ty}\nd{k} = {body}\n\n");
    let pairs = Vec::from_iter(calls.iter().map(|it| &it[..]).zip(["t", "f", "t", "t"]));
    let rest = (1..=40).map(|k| one(k, &next.replace('#', &format!("d{}", k - 1))));
    let side = |k: usize| String::from_iter(pairs.iter().map(|p| format!(" ({})", [p.0, p.1][k])));
    let slow = "slow : B → B\nslow = λ a. bomb z\n\n";
    let spin = |n: usize| format!("(spin {} t)", num(n));
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    let sum = |by: u64| by * 20_000 * 19_999 + 1;
    let text = [
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{BELOW}{}", text.trim());
    let text = format!("{defined}\n\n{}", claim("claim", &[(a, b)]));
    let text = format!("{defined}\n\n{}", claim("claim", &pairs));
    let text = |name: &str, by: u64, sum: u64| {
    let text = |name: &str, on: &str, step: &str, end: &str| {
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let tower = first.to_string() + &String::from_iter((0..40).map(face));
    let turn = format!("wide {}(bomb k) h", "h ".repeat(32));
    let uses = ["i", "i", "j i", "i"].into_iter().zip(0..).map(|(is, k)| {
    let wide = format!(
    let wide = num(9_500);
    let within = move |steps: u64| {
    let yes =
    match n {
    one(0, first) + &String::from_iter(rest)
    others
    thread.expect("a thread").join().expect("answers");
    use super::*;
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
    });
    });
    };
    };
    };
    };
    };
  cons : (b : B) → (l : L) → L
  f : B
  leaf : W
  nil : L
  s : (n : N) → N
  sup : (g : B → W) → W
  t : B
  z : N
  ⟨_⟩ ap {five} 0 g (λ _. r)",
";
#[cfg(not(antt_plain_way))]
#[cfg(not(antt_plain_way))]
#[cfg(not(antt_plain_way))]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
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
//! Runs that are long enough to be lowered: what they must not take for equal, and what they must share.
/// A face leaves a substitution that waits in the cell of `T 0`. Were it taken for the type, the function would be
/// At the end of the stack as well: the depths go past it.
/// Definitions d0 to d40 of this type, each made of the one before.
/// Each of these takes 2⁴⁰ steps if a call that is met again is run again.
/// Each pair is equal. They are compared in order, after a run that is long enough.
/// its own domain, and the arguments would be compared at a type that has no field q.
/// Recursions that call themselves twice at an argument made of a link of a long run.
/// The answers to the items whose names begin with "claim". All others are admitted.
/// The attempt on `second` is taken up again and ends; to unfold is shorter; another comparison follows.
/// The function is the identity, and is called often enough.
/// The same of what was found again among old objects: the second text makes its objects at the same places.
/// The second text lies where the first lay, which was refused; only the first needs its argument.
a : A\na = λ _. record {{p = t; q = t}}
A : Type 0\nA = B → D
add : N → N → N
add = λ a b. elim N {0} (λ _. N) b (λ _ h. s h) a
ap : (n : N) → (i : 𝕀) → U n i → A → R\nap = λ n (i : 𝕀) g x. g x
app : M → M → M\napp = λ l m. elim M {{0}} (λ _. M) m (λ x _ r. mc x r) l
bomb : N → B
bomb = λ n. spin (elim N {0} (λ _. N) (s z) (λ _ h. dbl h) (add n (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))) t
claim : (g : U {five} 0) → (r : D) → Path R (ap {five} 0 g (λ _. r)) (ap {five} 0 g (λ _. record {{p = r.p; q = f}}))
claim = λ g r. let w : Path B (spin {} t) t = ⟨_⟩ t in {}let h : (i : 𝕀) → (x : T i) → Path R (x a) (x a) → [i = 0] → Path R (x a) (x a) = λ (i : 𝕀) x e. λ [i = 0]. e in
const BELOW: &str = "data B : Type 0 where
const LIMIT: u8 = 3;
const NO: u8 = 2;
const YES: u8 = 0;
D : Type 0\nD = {{p : B; q : B}}
data L : Type 0 where
data N : Type 0 where
data W : Type 0 where
dbl : N → N
dbl = λ a. add a a
f : N → P → P\nf = λ n. elim N {0} (λ _. P → P) (λ p. elim P {0} (λ _. P) (λ a b. turn b p (mq a)) (λ _. p) p) (λ i r p. elim P {0} (λ _. P) (λ a b. elim P {0} (λ _. P) (λ _ _. elim P {0} (λ _. P) (λ _ _. mk a b) (λ _. p) (r (mk i b))) (λ _. p) (r (mk i b))) (λ _. p) p) n
F : W → B\nF = λ w. elim W {0} (λ _. B) t (λ g h. elim B {0} (λ _. B) (h t) (h t) (h t)) w";
F = λ n. elim N {0} (λ _. B → B) (λ _. t) (λ _ h x. let y : B = not x in elim B {0} (λ _. B) (elim B {0} (λ _. B) (h y) (h y) y) f (h y)) n";
Fn : N → Type 0
Fn = λ n. elim N {1} (λ _. Type 0) B (λ _ r. B → r) n
fn a_link_of_a_long_run_takes_nothing_from_dear_calls() {
fn a_logarithm_is_not_charged_the_width_of_its_argument() {
fn a_wide_frame_stays_in_its_room() {
fn an_argument_that_nothing_needs_is_not_forced() {
fn an_object_of_very_many_parts_keeps_them_all() {
fn answers(text: &str, bytes: u64) -> Vec<u8> {
fn claim(name: &str, pairs: &[(&str, &str)]) -> String {
fn code_for_few_arguments_is_not_run_at_many() {
fn each_long_run_has_its_two_answers() {
fn each_unit_of(file: &'static str) {
fn holds(defined: &str, a: &str, b: &str) {
fn is_identity(defined: &str, f: &str) {
fn num(n: usize) -> String {
fn the_length_of_each_tail_of_a_long_list_is_found_once() {
fn the_operations_answer_at_literals_alone() {
fn tower(ty: &str, first: &str, next: &str) -> String {
fn what_a_call_came_to_under_a_face_is_forced() {
fn what_a_task_found_again_ends_with_it() {
fn what_a_task_learned_of_a_text_ends_with_it() {
fn what_is_derived_is_typed_within_a_bound() {
fn what_passes_within_a_limit_passes_within_a_greater_one() {
fst : P → N\nfst = λ p. elim P {0} (λ _. N) (λ a _. a) (λ a. a) p";
inc : L → L\ninc = λ l. elim L {{0}} (λ _. L) (cons t nil) (λ b r h. elim B {{0}} (λ _. L) (cons f h) (cons t r) b) l
it : (φ : 𝔽) → Path N (plus (hcom 0 1 N [φ ↦ j. mk (\\nat 200000)] (\\nat 200000)) (\\nat 0)) (\\nat 200000)
it = λ (φ : 𝔽). ⟨_⟩ \\nat 200000";
la : (N → N) → M\nla = λ h. {}\n\nlb : (N → N) → M\nlb = λ h. {}
later : B → B → B\nlater = λ a b. elim N {{0}} (λ _. B) b (λ _ h. and h h) (elim B {{0}} (λ _. N) (s z) (s (s z)) a)
lp : N → N\nlp = elim N {{0}} (λ _. N → N) (λ a. a) (λ _ r a. r a) (\\nat 1000000000000)
map : L → L\nmap = λ l. elim L {{0}} (λ _. L) nil (λ a _ h. cons a h) l
mk : N → M → {{0 : N → M → N; 1 : M}}\nmk = λ v p. record {{0 = λ a b. plus v a; 1 = p}}",
mod common;
mod shared {
not : B → B
not = λ b. elim B {0} (λ _. B) f t b
q : (x y : N) (h : N → N) (k : N → U) (s : U → N) (Q : N → Type 0) → N\nq = λ x y h k s Q. {}x",
R : Type 0\nR = {{p : B}}
rep : N → B → L\nrep = λ n x. elim N {{0}} (λ _. L) nil (λ _ h. cons x h) n
spin : N → B → B
spin : N → N → N\nspin = λ n x. elim N {{0}} (λ _. N) x (λ _ r. r) n
spin = λ n b. elim N {0} (λ _. B) b (λ _ h. h) n
sum : M → N\nsum = λ l. elim M {0} (λ _. N) (\\nat 0) (λ x _ r. plus x r) l\n\n";
T : (i : 𝕀) → Type 0
T = λ (i : 𝕀). let y0 : Type 0 = A in {lets}elim N {{1}} (λ _. Type 0) (K i A → R) (λ _ r. r) {}
tail : L → L\ntail = λ l. elim L {{0}} (λ _. L) nil (λ _ r _. r) l
turn : N → P → P → P\nturn = λ n. elim N {0} (λ _. P → P → P) (λ p _. elim P {0} (λ _. P) (λ a b. mk a b) (λ _. p) p) (λ j r p _. r p (mq j)) n
tw = λ n. elim N {0} (λ _. B → B) (λ a. not a) (λ _ h a. h (h a)) n";
U : N → (i : 𝕀) → Type 0\nU = λ n (i : 𝕀). T i
U : Type 0\nU = elim N {{1}} (λ _. Type 0) {{}} (λ _ r. r) (\\nat 85000)\n\n{defined}
U = λ n. elim N {0} (λ _. B → B → B) (λ a b. elim B {0} (λ _. B) b b a) (λ _ h a b. h (h a b) (h b a)) n";
up : N → M\nup = λ a. elim N {{0}} (λ _. N → M) (λ _. mn) (λ _ r k. mc (K a k) (r (suc k))) (\\nat 3000) zero
wide : {}B → B\nwide = λ {names}. elim B {{0}} (λ _. B → B) (λ y. later y {all}) not t\n\n",
{}claim : (x : B) → (P : T → Type 0) → P (d40 t x) → P (d40 f x)\nclaim = λ x P p. p",
{}loop : N → L → B\nloop = λ n. elim N {{0}} (λ _. L → B) (λ _. t) (λ _ h l. elim B {{0}} (λ _. B) (h (inc l)) (h (inc l)) (d40 l t)) n",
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
