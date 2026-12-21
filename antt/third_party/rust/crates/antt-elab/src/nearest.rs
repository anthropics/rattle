





























                                    .then(|| d[i - 2][j - 2] + 1);
                                (i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1])
                            least.min(swapped.unwrap_or(least))
                            let changed = d[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
                            let least = changed.min(d[i - 1][j] + 1).min(d[i][j - 1] + 1);
                            let swapped =
                            names.push(name.to_string());
                            uses.push(path.split(".{").next().expect("a first piece").to_string());
                        && !n.starts_with("--")
                        (0, _) => j,
                        (_, 0) => i,
                        (Some("data" | "record"), Some(name)) => names.push(name.to_string()),
                        (Some("use" | "from"), Some(path)) => {
                        (Some(name), Some(next)) if next == ":" || next.starts_with('{') => {
                        .is_some()
                        .next_if(|w| matches!(*w, "abbrev" | "pub" | "unfoldable"))
                        _ => {
                        _ => {}
                        all.push(longer);
                        assert_eq!(super::edits(a, b, most), expected, "{a:?} {b:?} {most}");
                        let expected = Some(truly).filter(|&n| n <= most);
                        let mut longer = all[k].clone();
                        longer.push(c);
                        }
                        }
                        }
                    !n.contains([antt_text::atoms::HOLE, '(', ')', '{', '}'])
                    &mut fresh,
                    &mut slipped,
                    &mut twice,
                    &scope,
                    &scope,
                    &scope,
                    &slip.iter().collect::<String>(),
                    &slip.iter().collect::<String>(),
                    .expect("under the root")
                    .strip_prefix(&root)
                    .with_extension("");
                    all.push(path);
                    count(&mut joined, &scope, &parts.join("-"), Some(name));
                    crate::fmt::format_among(&text, stack, &plugins, &[], width)
                    d[i][j] = match (i, j) {
                    for &c in letters {
                    for most in 0..=3 {
                    FRESH[(h / 7) as usize % FRESH.len()],
                    let (plugins, width) = (Default::default(), usize::MAX / 2);
                    let left = at.min(word.len() - 2);
                    let mut words = line.split_whitespace().peekable();
                    let truly = whole(a, b);
                    match (words.next(), words.next()) {
                    None,
                    Some(name),
                    Some(name),
                    texts(&path, all);
                    while words
                    word.swap(left, left + 1);
                    {}
                    }
                    }
                    }
                    };
                (best, tied) = (Some((near, candidate, with)), false);
                (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
                );
                );
                );
                .collect();
                .collect();
                .collect();
                .filter(|(name, h)| name.chars().count() >= 3 && h % 15 == 0)
                .flat_map(|m| modules[m].1.iter().map(String::as_str))
                .map(|e| e.expect("an entry").path())
                .map(|name| (name.as_str(), hash(name)))
                .min(last[j] + 1)
                .min(row[j - 1] + 1);
                // (with its long lines unbroken, so that a line begins with a name only where a declaration does)
                0 => word.insert(at, letter),
                1 => drop(word.remove(at)),
                2 => word[at] = letter,
                _ => {
                all.push((module, names, uses));
                all.push(std::mem::take(&mut part));
                continue;
                count(
                count(
                count(
                count(&mut absent, &without, name, None);
                for b in &words {
                for j in 0..=b.len() {
                for k in from..so_far {
                for line in text.expect("it parses").lines() {
                from = so_far;
                if parts.len() > 1 {
                if path.is_dir() {
                least = least.min(before[j - 2] + 1);
                let (mut names, mut uses) = (Vec::new(), Vec::new());
                let inside = file
                let module = format!("{library}.{}", inside.to_string_lossy().replace('/', "."));
                let mut slip: Vec<char> = name.chars().collect();
                let parts = parts(name);
                let so_far = all.len();
                let text = antt_terms::with_large_stack(move |stack| {
                let text = std::fs::read_to_string(&file).expect("a text");
                let without: Vec<&str> = scope.iter().copied().filter(|n| *n != name).collect();
                most = near.edits;
                names.retain(|n| {
                None => {}
                part.extend(c.to_lowercase());
                return;
                Some(_) => tally[2] += 1,
                Some(given) if Some(given) == right => tally[1] += 1,
                spoil(&mut slip, h / 15);
                spoil(&mut slip, h >> 32);
                }
                }
                }
                }
                }
                }
                }
                } else if path.extension().is_some_and(|e| e == "antt") {
                });
                });
            "acc", "rest", "tail", "hyp", "eq1", "lemma3", "aux", "helper", "step", "res", "rec",
            "ADD-COMM",
            "Add-Comm",
            "add_comm",
            "addComm",
            "addcomm",
            "add·comm",
            "otherwise joined ({}): {:.1} right, {:.1} wrong; one slip ({}): {:.1} right, {:.1} wrong; two slips ({}): {:.1} right, {:.1} wrong; absent ({}): {:.1} draw a guess; fresh ({}): {:.1}",
            "two",
            "val", "key", "lhs", "proof", "base", "idx", "len", "not", "sub", "sum", "map", "cons",
            "{figures}"
            "{figures}"
            "{figures}"
            "{figures}"
            ("-pos", "pos", 1),
            ("_++_", "◌+◌"),
            ("_+_", "◌+◌"),
            ("a-b", "a-c", None),
            ("a-b-c-d", "a-b-c-e", Some(1)),
            ("append", "apennd", Some(2)),
            ("append", "apenne", None),
            ("a◌b", "a_b"),
            ("collections", "port/collections/src"),
            ("cubical", "port/cubical/src"),
            ("Equiv·plift", "Equiv·ulift", 1),
            ("exists-less-less", "exists-lass-lass", Some(2)),
            ("exists-less-less-less", "exists-lass-lass-lass", None),
            ("Finset·Iio-nonempty", "Finset·Ioi-nonempty", 1),
            ("Fin·prod-cons", "Fin·prod-const", 1),
            ("fodlr", "foldl", None),
            ("foldr", "foldl", 1),
            ("foldr", "foldl", Some(1)),
            ("if-then", "if◌then"),
            ("ifThen", "if◌then"),
            ("inf-lt-right", "inf-le-right", 1),
            ("IsNilpotent", "IsNilpotentᵐ", 1),
            ("le-lt-trans", "lt-le-trans", 2),
            ("le-ttranss", "le-trans", 2),
            ("Learns", "Learnt", 1),
            ("lemma3", "lemma2", 1),
            ("line2'", "line1'", 1),
            ("max-def'", "max-def", 1),
            ("max_len", "max◌len"),
            ("minimal-iff", "maximal-iff", 2),
            ("native", "lib/native/src"),
            ("not", "no", None),
            ("Path", "PathP", 1),
            ("pick◌j", "pick◌k"),
            ("pick◌k", "pick_k"),
            ("rec", "Dec", None),
            ("seplogic", "port/seplogic/src"),
            ("Set·Iio-bot", "Set·Ico-bot", 1),
            ("smul-ite", "smul-dite", 1),
            ("std", "lib/src"),
            ("zpow-two", "pow-two", 1),
            ("zreo", "zero", Some(1)),
            ("zroe", "zero", None),
            ("·sucℤ", "sucℤ", 1),
            ("ΣPathP≃PathPΣ", "ΣPathP≡PathPΣ", 1),
            ("◌++◌", "◌+◌"),
            (name.bytes()).fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
            .collect();
            .count()
            .map(|(k, m)| (m.0.as_str(), k))
            .map(|(near, ..)| (near.edits, near.rejoined))
            .take_while(|(a, b)| a == *b)
            // (a digit, a prime, a raised letter, a symbol)
            // (a joint at an end is a character)
            // (a short part)
            // (the letter at either end of a part)
            // (two edits)
            _ => {
            absent[0],
            all
            all
            all.dedup();
            all.push(part);
            all.sort_unstable();
            assert_eq!(near(wanted, at_hand), same, "{wanted}");
            assert_eq!(near(wanted, at_hand), Some((edits, false)), "{wanted}");
            assert_eq!(near(wanted, at_hand).map(|n| n.0), edits, "{wanted}");
            assert_eq!(near(wanted, operator), None, "{wanted}");
            assert_eq!(nearest(wanted, &[at_hand]), None, "{wanted}");
            assert_eq!(nearest(wanted, &at_hand), Some("add-comm"), "{wanted}");
            characters,
            continue;
            d[a.len()][b.len()]
            entries.sort();
            folded,
            for (name, h) in tried {
            for _ in 0..longest {
            for a in &words {
            for file in files {
            for i in 0..=a.len() {
            for path in entries {
            fresh[0],
            if !joint {
            if (joint || (small && c.is_ascii_uppercase())) && !part.is_empty() {
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
            if scope.binary_search(&wanted).is_ok() {
            if tried.is_empty() {
            joined[0] > 550 && slipped[0] > 800 && twice[0] > 800,
            joined[0],
            let (kind, at) = (h % 4, (h / 4) as usize % word.len());
            let (mut all, mut from) = (vec![Vec::new()], 0);
            let (root, mut files) = (antt.join(root), Vec::new());
            let at_hand = ["add-comm", "add-com", "mul-comm", "add-cmom"];
            let joint = super::JOINTS.contains(&c);
            let letter = (b'a' + (h / 400 % 26) as u8) as char;
            let mut all: Vec<&str> = (std::iter::once(k).chain(used))
            let mut d = vec![vec![0; b.len() + 1]; a.len() + 1];
            let mut entries: Vec<_> = (std::fs::read_dir(dir).expect("a folder"))
            let mut least = (last[j - 1] + usize::from(a[i - 1] != b[j - 1]))
            let scope = scope(k);
            let tried: Vec<(&str, u64)> = (module.1.iter())
            let used = modules[k].2.iter().filter_map(|u| found(u));
            match kind {
            match nearest(wanted, scope) {
            name,
            nearest("le-trens", &["le-trans", "le-refl"]),
            nearest("le-trens", &["le-trans", "le-trans"]),
            nearest("leTrans", &["le-trens", "le-trins", "le-trans"]),
            nearest("leTrens", &["leTrxnz", "le-trans"]),
            percent(absent[2], absent[0]),
            percent(fresh[2], fresh[0]),
            percent(joined[1], joined[0]) >= 95.0 && percent(joined[2], joined[0]) <= 0.5,
            percent(joined[1], joined[0]),
            percent(joined[2], joined[0]),
            percent(slipped[1], slipped[0]) >= 89.0 && percent(slipped[2], slipped[0]) <= 0.5,
            percent(slipped[1], slipped[0]),
            percent(slipped[2], slipped[0]),
            percent(twice[1], twice[0]) >= 78.0 && percent(twice[2], twice[0]) <= 1.5,
            percent(twice[1], twice[0]),
            percent(twice[2], twice[0]),
            return None;
            row[j] = least.min(past);
            slipped[0],
            small = c.is_lowercase();
            Some("le-trans")
            Some("le-trans")
            Some("le-trans")
            Some("le-trans")
            Some((_, same, _)) if *same == candidate => {}
            Some((least, ..)) if near == *least => tied = true,
            Some((least, ..)) if near > *least => {}
            tally[0] += 1;
            texts(&root, &mut files);
            twice[0],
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
            })
        (folding(name).zip(&wanted))
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .collect();
        .filter(|(at_an_end, c)| *at_an_end || !JOINTS.contains(c))
        .filter(|(shared, _)| shared.0 >= 4)
        .flat_map(|(_, c)| c.to_lowercase())
        .map(move |(at, c)| (at_an_end(at, c), if c == atoms::HOLE { '_' } else { c }))
        .map(|c| if c == '′' { '\'' } else { c })
        // (`cargo test … -- --nocapture` shows them)
        // (a doubled letter at either end leaves the ends as they are)
        // (a nearer one breaks a tie of farther ones; the same spelling twice is no tie)
        // (a swap may touch an end)
        // (an atom that holds a `_` is a name like any other: it is offered for another joining, and for a slip)
        // (an operator is not)
        // (changed, left out, put in, swapped)
        // (each row moves up by one; the oldest is written over next)
        // (fewer edits are nearer, however the name is joined)
        // (FNV-1a)
        // (however short the name is: this takes no edit)
        // (nothing at hand; and a name is not near itself)
        // (nothing is edited twice: to swap and then put a letter between the two is not two edits)
        // (of each kind: how many were tried, how many got the right name, how many a wrong one)
        // (one slip, chosen by `h`)
        // (otherwise joined as well: that costs no edit, but the name that is joined as written is nearer)
        // (the same parts in another order; nothing alike)
        // (too short to bear an edit: these are what an author calls a variable)
        // (two as near as each other)
        0..=3 => 0,
        4..=5 => 1,
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ];
        _ => 2,
        all
        all
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(absent[0] > 800 && fresh[0] > 650, "{figures}");
        assert!(modules.len() > 400, "{} modules", modules.len());
        assert!(percent(absent[2], absent[0]) <= 37.0, "{figures}");
        assert!(percent(fresh[2], fresh[0]) <= 8.0, "{figures}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(near("le-trans", "lt-irrefl"), None);
        assert_eq!(near("leTrens", "le-trans"), Some((1, true)));
        assert_eq!(near("pick_j", "pick_k"), Some((1, false)));
        assert_eq!(near("pickK", "pick_k"), Some((0, true)));
        assert_eq!(near("pick◌j", "pick_k"), Some((1, false)));
        assert_eq!(near("Suc", "suc"), Some((0, true)));
        assert_eq!(near("zero-add", "add-zero"), None);
        assert_eq!(nearest("addComm", &["add-comm", "add·comm"]), None);
        assert_eq!(nearest("countre", &["counter"]), Some("counter"));
        assert_eq!(nearest("isGruop", &["IsGroup", "isGroup"]), Some("isGroup"));
        assert_eq!(nearest("IsSet", &["is-set", "is-prop"]), Some("is-set"));
        assert_eq!(nearest("J′", &["J", "J'"]), Some("J'"));
        assert_eq!(nearest("le-tarns", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-traans", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-trans", &["le-trans"]), None);
        assert_eq!(nearest("le-trans", &[]), None);
        assert_eq!(nearest("le-transs", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-trens", &["le-trans", "le-trins"]), None);
        assert_eq!(nearest("le-trns", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-ttrans", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("Path", &["path"]), Some("path"));
        assert_eq!(nearest("pick◌k", &at_hand), Some("pick_k"));
        assert_eq!(nearest("zreo", &["zero"]), Some("zero"));
        assert_eq!(whole(&['a', 'b'], &['b', 'a']), 1);
        assert_eq!(whole(&['c', 'a'], &['a', 'b', 'c']), 3);
        const FRESH: [&str; 24] = [
        edits: 0,
        fn texts(dir: &std::path::Path, all: &mut Vec<std::path::PathBuf>) {
        fn whole(a: &[char], b: &[char]) -> usize {
        fn words(letters: &[char], longest: usize) -> Vec<Vec<char>> {
        for (k, module) in modules.iter().enumerate() {
        for (library, root) in [
        for (wanted, at_hand) in [
        for (wanted, at_hand) in [("x", "y"), ("n'", "n"), ("not", "no"), ("rec", "Dec")] {
        for (wanted, at_hand, edits) in [
        for (wanted, at_hand, edits) in [
        for (wanted, operator) in [
        for c in name.chars() {
        for j in i.saturating_sub(most).max(1)..=(i + most).min(b.len()) {
        for wanted in [
        for words in [words(&['a', 'b', 'c'], 4), words(&['a', 'b'], 7)] {
        if !part.is_empty() {
        if row.iter().all(|&n| n == past) {
        let (mut absent, mut fresh) = ([0; 3], [0; 3]);
        let (mut all, mut part, mut small) = (Vec::new(), String::new(), false);
        let (mut joined, mut slipped, mut twice) = ([0; 3], [0; 3], [0; 3]);
        let antt = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let at_hand = ["pickK", "pick-k", "pick◌j", "pick_k"];
        let by_name: std::collections::BTreeMap<&str, usize> = (modules.iter().enumerate())
        let characters: Vec<char> = name.replace(atoms::HOLE, "_").chars().collect();
        let count = |tally: &mut [usize; 3], scope: &[&str], wanted: &str, right: Option<&str>| {
        let figures = format!(
        let folded = folding(name).collect();
        let found = |path: &str| by_name.get(path).copied();
        let hash = |name: &str| {
        let modules = modules();
        let mut all = Vec::new();
        let percent = |n: usize, of: usize| 100.0 * n as f64 / of as f64;
        let same = Some((Near::SAME_CHARACTERS.edits, Near::SAME_CHARACTERS.rejoined));
        let scope = |k: usize| -> Vec<&str> {
        let Some(near) = how_near(&wanted, candidate, most) else {
        let spoil = |word: &mut Vec<char>, h: u64| {
        match &best {
        println!("{figures}");
        Read {
        rejoined: false,
        return None;
        return None;
        return None;
        return None;
        row.fill(past);
        row[0] = i.min(past);
        std::mem::swap(&mut before, &mut last);
        std::mem::swap(&mut last, &mut row);
        super::nearest(wanted, [(candidate, ())].into_iter())
        super::nearest(wanted, candidates.iter().map(|c| (*c, ()))).map(|(_, name, ())| name)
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
        };
        };
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (name.char_indices())
    // (every number past `most` is kept as this one)
    // The rows for one character of `a` fewer and for two fewer. `last[j]`: the edits from that much of `a` to the first `j` characters of `b`.
    ///
    ///   an edit distance: such a name draws a sibling about one time in three. No name has a denser neighborhood than that, and the record has figures for
    ///   more than another casing of itself, so the figure goes by how many of the list are so long: eight of the twenty-four.
    ///   thinner ones.
    /// - *absent:* the name itself, taken out of its scope, its siblings left there. Whatever is given is then the name of ANOTHER thing. This is the price of
    /// - *fresh:* a word that an author might call a variable and forget to bind. Nothing should be given. Only a word of four letters or more can draw
    /// - *one slip:* one letter put in, left out or changed, or two neighbors swapped, anywhere in it. The right name should be given.
    /// - *otherwise joined:* its parts joined by `-`. The right name should be given.
    /// - *two slips:* the same, and then once more.
    /// `edits` against the whole table, filled with no band and no early end: over every pair of words of up to four letters out of three, and of up
    /// A hole for a `_`, or a `_` for a hole, is nearest of all: however short the name is, and whichever of
    /// a signature, a constructor or a field is a line that begins with a name, after its marks, and has a `:` next, or after a group of levels.
    /// each is spoiled, goes by a hash of the name alone, so that a name added to a library moves the figures by its own weight and no more.
    /// Each pair is of two different things in antt's libraries or ports, or is like such a pair. An edit distance cannot tell a sibling from a slip: whoever
    /// either end of a name says something, and stays: `-pos`. A `′` is read as `'`
    /// how many [`edits`] lie between the two, however each is joined and cased ([`Read::folded`])
    /// How many edits a name may be away goes by its length, joints aside: none under four characters, one at four and five, two from six on.
    /// How near the one candidate is: its edits, and whether it is otherwise joined or cased as well.
    /// its characters in lower case, without the joints between them: `addcomm` of `add-comm`, `add_comm`, `addComm` and `Add·Comm`. A joint at
    /// its characters, with a `_` for each hole
    /// that its `use` lines name. About one name in fifteen is tried, in five ways:
    /// THE MEASURE, HELD TO REAL NAMES. Whoever changes the measure sees here what the change does. A scope is a text's own names and those of the modules
    /// The names that each text of antt's libraries and ports declares, at whatever depth, and the modules that its `use` lines name. Read off the lines, roughly:
    /// The parts of a name, in lower case: cut at a joint, and before a capital of the Latin alphabet that follows a small letter.
    /// the two are joined or cased differently as well: more edits lie between them as they are written
    /// The two differ only in that one has a hole where the other has a `_`: `pick◌k` and `pick_k`.
    /// the two has the hole. It is the one way in which an operator is offered.
    /// to seven out of two, under each bound from none to three.
    /// Which names are tried, and how
    /// writes the one where only the other is at hand is asked whether the other was meant.
    alike.dedup();
    alike.into_iter().take(8).map(|(_, name)| name).collect()
    alike.sort();
    best.filter(|_| !tied)
    candidates: impl Iterator<Item = &'a str>,
    candidates: impl Iterator<Item = (&'a str, T)>,
    characters: Vec<char>,
    edits(&a, &b, 1).is_some()
    fn a_name_is_near_by_its_edits() {
    fn a_sibling_is_near() {
    fn another_way_of_joining_the_same_letters_is_nearest_of_all() {
    fn modules() -> Vec<(String, Vec<String>, Vec<String>)> {
    fn near(wanted: &str, candidate: &str) -> Option<(usize, bool)> {
    fn nearest<'a>(wanted: &str, candidates: &[&'a str]) -> Option<&'a str> {
    fn of(name: &str) -> Read<'_> {
    fn parts(name: &str) -> Vec<String> {
    fn the_banded_table_agrees_with_the_whole_one() {
    fn the_bound_grows_with_the_name() {
    fn the_measure_held_to_the_names_of_the_libraries() {
    fn the_same_characters_otherwise_cut_are_nearest_of_all() {
    fn what_is_short_or_tied_gets_nothing() {
    folded: Vec<char>,
    folding(name).collect()
    for (candidate, with) in candidates {
    for i in 1..=a.len() {
    if a.len().abs_diff(b.len()) > most {
    if atoms::has_a_hole(candidate.name) && candidate.characters != wanted.characters {
    if folding(candidate).count().abs_diff(wanted.folded.len()) > most {
    if wanted.name == candidate {
    let (mut before, mut row) = (vec![past; b.len() + 1], vec![past; b.len() + 1]);
    let (mut best, mut tied): (Option<(Near, &'a str, T)>, bool) = (None, false);
    let [a, b] = [a, b].map(|it| it.chars().collect::<Vec<_>>());
    let at_an_end = move |at: usize, c: char| at == 0 || at + c.len_utf8() == name.len();
    let candidate = Read::of(candidate);
    let edits = edits(&wanted.folded, &candidate.folded, most)?;
    let mut alike: Vec<_> = (candidates.map(|name| (std::cmp::Reverse(shared(name)), name)))
    let mut last: Vec<usize> = (0..=b.len()).map(|j| j.min(past)).collect();
    let mut most = most_edits(wanted.folded.len());
    let past = most + 1;
    let rejoined = self::edits(&wanted.characters, &candidate.characters, edits).is_none();
    let shared = |name| {
    let wanted = Read::of(wanted).folded;
    let wanted = Read::of(wanted);
    match length {
    name: &'n str,
    pub(crate) const SAME_CHARACTERS: Near = Near {
    pub(crate) edits: usize,
    pub(crate) rejoined: bool,
    Some(last[b.len()]).filter(|&n| n <= most)
    Some(Near { edits, rejoined })
    use super::Near;
    wanted: &str,
    wanted: &str,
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
    };
    };
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
) -> Option<(Near, &'a str, T)> {
) -> Vec<&'a str> {
// Authors: David Thrane Christiansen
// Copyright (c) 2024-2025 Lean FRO, LLC. All rights reserved.
// Modified by Anthropic, 2026-12-15
// Released under Apache 2.0 license as described in the file LICENSE.
//!
//! "Did you mean …?": the one name among those at hand that is nearest to a name that is not in scope. And, where none is near, the names that begin alike.
//! may draw its sibling: the record has the figures, and a test here holds the measure to them.
//! Nearness is an edit distance ([`Near`]), bounded by the length of the name ([`most_edits`]). A candidate is given only if it is STRICTLY nearer than every
//! other. In a library the names of different things often differ by one character, `foldr` and `foldl`, `Ico` and `Icc`, so a name that is not at hand
/// [`Read::folded`], one character at a time.
/// `most` edits can lead, and stops at a row that is past `most` everywhere. No later row comes back under it, not even by a swap, which reads the row
/// `name` in lower case, without the joints inside it ([`Read::folded`]).
/// A name as the measure reads it.
/// before the last: to leave one character out takes the cell that the swap reads into the row between at the same cost.
/// counts once: the first. One pass, in which a candidate that is found lowers the bound for those after it.
/// draws `abc`, and `abc` does not draw `abcd`.
/// every other.
/// four characters (such a name is what an author calls a variable: `not` is not `no`), and two at most. It goes by that name's length alone: `abcd`
/// How many edits away the name that was written, of `length` characters once folded, may be from what was meant by it: a third of them, but none under
/// How many edits turn `a` into `b`, if at most `most` do. An edit puts a character in, leaves one out, changes one, or swaps two neighbors, and
/// How near `candidate` is to `wanted`; `None`: more than `most` edits away, or not to be offered. A name is not near itself. An operator is offered
/// How near a name at hand is to the name that was wanted. The less the nearer: fewer edits first.
/// nothing is edited twice: the restricted Damerau–Levenshtein distance. It fills the usual table row by row, but only as far from the diagonal as
/// only for a `_` in place of a hole: its name is not what a use of it writes, and where a name is one symbol between holes, each is one edit from
/// The one of `candidates` that is nearest to `wanted`, with how near it is and what came with it, if one is strictly nearest. The same spelling met twice
/// Those of `candidates` that begin with the same four characters as `wanted`, or more, however each is joined and cased: the most alike first, eight at most, each spelling once.
/// What joins the parts of a name.
/// Whether `a` and `b` are at most one edit apart as written. Unlike [`nearest`], this counts a change of case or of a `-`, `_` or `·`.
const JOINTS: [char; 3] = ['-', '_', '·'];
fn edits(a: &[char], b: &[char], most: usize) -> Option<usize> {
fn folding(name: &str) -> impl Iterator<Item = char> {
fn how_near(wanted: &Read<'_>, candidate: &str, most: usize) -> Option<Near> {
fn most_edits(length: usize) -> usize {
impl Near {
impl Read<'_> {
mod tests {
pub(crate) fn beginning_alike<'a>(
pub(crate) fn folded(name: &str) -> String {
pub(crate) fn nearest<'a, T>(
pub(crate) fn one_edit(a: &str, b: &str) -> bool {
pub(crate) struct Near {
struct Read<'n> {
use antt_text::atoms;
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
