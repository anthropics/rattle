



































                            let fits = |r: &&usize| self.rules[**r].begins & (tok | EMPTY) != 0;
                            set.extend(self.of[n].iter().filter(fits).map(|&r| (r, 0, at)));
                        depth = depth.max(rules().fold(99, |d, r| d.min(r.depth + 1)));
                        empty.extend((from == at).then_some(of));
                        if !std::mem::replace(&mut predicted[n], true) {
                        let of = self.rules[rule].of;
                        let rules = || self.of[n].iter().map(|&r| &self.rules[r]);
                        let waiting = if from == at { &set } else { &sets[from] };
                        let waits = |i: &&Item| next(**i) == Some(Sym::Non(of));
                        new.extend(empty.contains(&n).then_some((rule, dot + 1, from)));
                        new.extend(waiting.iter().filter(waits).map(|i| (i.0, i.1 + 1, i.2)));
                        return words;
                        rules().fold(0, |bits, r| bits | r.begins)
                        unused |= !used[rule];
                        |r: &usize| room > 0 || self.rules[*r].depth < self.rules[rule].depth;
                        }
                    "*" => (vec![], vec![Sym::Non(new), sym]),
                    "?" => (vec![], vec![sym]),
                    "the grammar derives this text, and the parser refuses it (`{code}`; {}): {MEND}; if no rule can say it, list the code above the grammar and in CONDITIONS",
                    (0, _) => return road,
                    (_, []) => break,
                    (_, up) => road.push(up[rng.below(up.len())]),
                    (words, began) = (rest, rest);
                    .for_each(|i| more.extend([(i, at), (before, i.2)])),
                    _ => (vec![sym], vec![Sym::Non(new), sym]),
                    assert!(!words.is_empty(), "an open `(` in `{name}`: {MEND}");
                    begins = begins & !EMPTY | bits;
                    continue;
                    continue;
                    continue;
                    e.render(src)
                    let ["|", rest @ ..] = words else {
                    let fit: Vec<usize> = self.of[n].iter().copied().filter(fits).collect();
                    let fits =
                    let group = self.nonterminal(String::new());
                    let known = self.names.iter().position(|n| n == word);
                    let pick = [(fit[rng.below(fit.len())], usize::MAX)];
                    let says = format!("`{}` in `{name}`", said(began, words));
                    None => {
                    self.rule(of, std::mem::take(&mut rhs), says);
                    self.spell(rng, &pick, room.saturating_sub(1) / shares, col, out);
                    self.spell(rng, below, room, col, out);
                    Some(_) => {}
                    Some(Sym::Non(n)) => {
                    Some(Sym::Not(t)) if tok & 1 << t == 0 => new.push((rule, dot + 1, from)),
                    Some(Sym::Tok(t)) if tok & 1 << t != 0 => shifted.push((rule, dot + 1, from)),
                    Sym::Non(group)
                    Sym::Non(known.unwrap_or_else(|| panic!("`{word}` is not defined: {MEND}")))
                    Sym::Non(n) => {
                    Sym::Not(_) => EMPTY,
                    Sym::Not(self.terminal(word))
                    Sym::Tok(t) => 1 << t,
                    words = &words[1..];
                    words = self.alternatives(group, name, &words[1..]);
                    }
                    }
                    }
                    };
                "`{written}` is no token, no class and no word by position: {MEND}, or add it to CLASSES or WORDS_BY_POSITION in this file"
                "no text uses {says}: {MEND}, or add a text to CORNERS"
                "Proj" | "'.'" => out.truncate(out.trim_end_matches(' ').len()),
                "the parser reads this text, and the grammar stops on line {} at `{}` ({:?}): {MEND}. (It also stops where a text nests some thousand deep: keep such a text out of the folders that this test reads.)",
                "⟨" => *col += 4,
                "⟩" => *col -= 4,
                '(' | ')' | '|' | '?' | '*' | '+' | '!' => 1,
                '\'' => 2 + rest[1..].find('\'').expect("a closing quote"),
                ("'.'", _) if !binds => ".".to_string(),
                ("Name", _) if out.ends_with("syntax ") => "⟪◌⟫ ".to_string(),
                ("Name", _) if out.ends_with("⟫ as ") => "⦅◌⦆ ".to_string(),
                ("Name", _) if rng.chance(5) => format!("{} ", rng.pick(&WORDS_BY_POSITION)),
                ("QName", _) if rng.chance(10) => "package.a ".to_string(),
                ("⟨" | ";;", _) => format!("\n{}", " ".repeat(*col)),
                ("⟩", _) => format!("\n{}", " ".repeat(*col + 2)),
                (_, class) => format!("{} ", class.map_or(word.trim_matches('\''), |c| c.1)),
                )),
                .filter(|(_, t)| t.1(tok.kind, text) && !barred(&t.0))
                .fold(0, |bits, (k, _)| bits | 1 << k)
                ["!", word, ..] => {
                ["(", ..] => {
                [] | ["|" | ")", ..] => {
                [word, ..] => Sym::Tok(self.terminal(word)),
                [word, ..] if word.starts_with(|c: char| c.is_ascii_lowercase()) => {
                _ => (rest.find(|c| " ()|?*+".contains(c))).unwrap_or(rest.len()),
                _ => {}
                _ if derives(true).is_err() => Ok(ARROW),
                _ if toks.toks.windows(3).any(no_dot) => Ok(FOR_ALL),
                Box::new(move |k, text| k == Name && text == word)
                code => Err(format!(
                code if CONDITIONS.iter().any(|c| c.0 == code) => Ok(code),
                continue;
                Err(why) => wrong.push(format!("{name}: {why}")),
                Err(why) => wrong.push(format!("{why}\n{src}\n")),
                g.spell(&mut rng, &road, room, &mut 0, &mut src);
                if begins & EMPTY != 0 {
                k += 1;
                let (fewest, more) = match *times {
                let (new, it) = (self.nonterminal(String::new()), said(here, words));
                let (road, room) = (g.road(&mut rng, seed / 3 % g.rules.len()), rng.below(16));
                let at = rng.below(parts.len());
                let bits = match *sym {
                let mut new = Vec::new();
                let parts: Vec<&str> = texts[rng.below(texts.len())].1.split("\n\n").collect();
                let piece = rng.pick(&pieces);
                match (self.rules[last].of, &*self.within[self.rules[last].of]) {
                match next(item) {
                Ok("read by both") => {}
                Ok(class) => *classes.entry((kind, class)).or_insert(0) += 1,
                Ok(class) => wrong.push(format!("{name}: {class}; a file in these folders must parse: mend it, or keep it out of them")),
                return Err(at);
                return Err(at);
                self.rule(new, fewest, format!("`{it}` in `{name}`, at its fewest"));
                self.rule(new, more, format!("`{it}` in `{name}`, once more"));
                self.within[n].push((self.rules.len(), k));
                set.extend(new.into_iter().filter(|i| seen.insert(*i)));
                src = damaged(&mut rng, &src, piece).unwrap_or(src);
                src = parts[at..parts.len().min(at + 2)].join("\n");
                sym = Sym::Non(new);
                Sym::Non(_) if k == down => {
                Sym::Non(n) => (done(n, at).filter(|i| sets[i.2].contains(&before)))
                Sym::Non(n) => {
                Sym::Not(_) => continue,
                Sym::Not(_) => more.push((before, at)),
                Sym::Tok(_) => more.push((before, at - 1)),
                Sym::Tok(t) => &*self.terminals[t].0,
                toks.toks[at].kind,
                toks.toks[at].line + 1,
                toks.toks[at].span.text(src),
                words = rest;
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
            "`{text}` no longer meets `{code}`: give a new text in this file, or take the code off the list"
            "most derivations are written out wrongly: mend `spell`"
            "the parser and the grammar disagree on {all} of {n} texts; the shortest:\n{shortest}"
            (_, Some(kind)) if quoted && kind != Name => Box::new(move |k, _| k == kind),
            (_, Some(Name)) if quoted && WORDS_BY_POSITION.contains(&&*word) => {
            (Err(_), Err(_)) => Ok("refused by both"),
            (Err(e), Ok(())) => match e.message.matter().map_or("", |m| m.code()) {
            (Ok(_), Err(at)) => Err(format!(
            (Ok(_), Ok(())) => Ok("read by both"),
            (rule.begins, rule.depth) = (begins, depth);
            (self.terminals.iter().enumerate())
            (Some(class), _) => Box::new(class.2),
            )),
            ));
            ),
            *out += &match (word, CLASSES.iter().find(|c| c.0 == word)) {
            .for_each(|class| eprintln!("{}: {}: {} texts", class.0.0, class.0.1, class.1));
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            // (a binder's dot has a space behind it, and no other dot has)
            // (the lexer tells where it is a word)
            // (the nonterminals that were predicted here, and those that were completed empty here)
            // (too many readings to follow in time: the rules are very ambiguous, or the text nests some thousand deep)
            _ => panic!(
            _ if word == "from" => Box::new(|k, _| k == Rw(antt_elab::token::Rw::From)),
            all == 0,
            begins,
            changed |= (begins, depth) != (rule.begins, rule.depth);
            class,
            depth,
            for sym in &self.rules[k].rhs {
            if kind != "derived" {
            if kind == "damaged" {
            if let [times @ ("?" | "*" | "+"), rest @ ..] = words {
            if let Sym::Non(n) = *sym {
            if set.len() >= 3_000 {
            if shifted.is_empty() && at + 1 < toks.len() {
            let (before, mut more) = ((rule, dot, from), Vec::new());
            let (mut begins, mut depth) = (EMPTY, 0);
            let (mut predicted, mut empty) = (vec![false; self.of.len()], Vec::new());
            let (mut seen, mut k) = (Set::new(), 0);
            let (mut set, mut shifted) = (std::mem::take(&mut sets[at]), Vec::new());
            let apart = at == 0 || toks[at - 1].span.end != tok.span.start;
            let barred = |t: &str| (t == "Proj" && apart) || (t == "Name" && arrow && text == "←");
            let binds = matches!(rhs.get(k + 1), Some(&Sym::Non(n)) if term(n));
            let ends = move |i: &&Item| self.rules[i.0].of == of && next(**i).is_none();
            let here = words;
            let kind = ["damaged", "derived", "derived and damaged"][seed % 3];
            let len = match c {
            let mut rng = Rng::new(seed as u64);
            let mut road = vec![(rule, usize::MAX)];
            let mut src = "    use P.{syntax ⟦◌⟧}".to_string();
            let mut sym = match *words {
            let rule = &mut self.rules[k];
            let Some(dot) = dot.checked_sub(1) else {
            let term = |n: usize| ["expr", "cof"].contains(&&*self.names[n]);
            let text = tok.span.text(src);
            let word = match *sym {
            match g.judge(&src, &mut used) {
            match g.judge(&src, &mut vec![true; g.rules.len()]) {
            match self.rules[rule].rhs[dot] {
            match word {
            of,
            Ok(code),
            read * 6 >= n,
            rest = rest[len..].trim_start();
            return Err(last);
            return known;
            return Ok("not lexed or laid out");
            rhs,
            rhs.push(sym);
            says,
            sets.push(shifted);
            sets[at] = set;
            sets[at].iter().filter(ends).copied()
            three[0].span.text(src) == "∀" && three[2].span.text(src) != "."
            todo.extend(more.into_iter().filter(|m| seen.insert(*m)));
            used[rule] = true;
            while let (Some(&(last, _)), ..20) = (road.last(), road.len()) {
            while let Some(&item @ (rule, dot, from)) = set.get(k) {
            words = &words[1..];
            words.push(&rest[..len]);
            wrong.push(format!(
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
            } else {
            },
            };
            };
            };
            };
            };
        "7",
        "crates/antt-elab/tests/fmt",
        "Digits",
        "docs/primer",
        "fixtures/surface",
        "lib",
        "mod a where\n  use P.{syntax ⟦◌⟧}",
        "no-line-for-a-named-block",
        "open-not-under-its-field",
        "record R : T where open f use *",
        "the list above the grammar and CONDITIONS differ: {MEND}, or CONDITIONS in this file"
        &|k, text| matches!(k, Numeral(n) if text == n.to_string()),
        (ARROW, "x = (← → a)"),
        (classes.iter())
        (FOR_ALL, "f : (j : T) [ ∀ i (i = 0) ] → A"),
        (text.strip_prefix("?ℓ"))
        );
        );
        );
        .chain((0..100).map(|seed| (format!("program {seed}"), common::program(seed))))
        .chain(["", CORNERS].map(|text| ("CORNERS".to_string(), text.to_string())))
        .chain(files(&root().join("port")).into_iter().step_by(10));
        .chain(HEADERS.map(|text| ("HEADERS".to_string(), text.to_string())))
        .collect()
        // (behind `{!`, since `!}` is a token only there)
        // back from the end, through the items that a derivation of the whole goes through
        0 => format!("{before}{after}"),
        1 => format!("{before}{it} {it}{after}"),
        2 => format!("{before}{next}{between}{it}{rest}"),
        3 => format!("{before}{piece}{after}"),
        4 => format!("{before}{it}{piece}{after}"),
        _ => format!("{before}{piece} {it}{after}"),
        assert!(
        assert!(
        assert!(!g.names.contains(&name), "`{name}` stands twice: {MEND}");
        assert!(all == 0, "{all} faults; the first:\n{first}");
        assert!(named, "the legend lacks `{word}`: {MEND}");
        assert!(rest.is_empty(), "a stray `)` in `{}`: {MEND}", g.names[n]);
        assert_eq!(
        changed
        CONDITIONS.map(|c| c.0),
        false => Vec::new(),
        false if ends(&path, ".antt") && !ends(&path, ".core.antt") => vec![path],
        for (at, &tok) in toks.iter().enumerate() {
        for (k, sym) in rhs.iter().enumerate() {
        for (k, sym) in rhs.iter().enumerate() {
        for (name, src) in texts() {
        for (Rule { says, .. }, _) in g.rules.iter().zip(used).filter(|(_, used)| !used) {
        for _ in 0..10_000 {
        for k in 0..self.rules.len() {
        for seed in 0..n {
        g.nonterminal(name);
        if let Some(known) = self.terminals.iter().position(|t| t.0 == written) {
        if todo.is_empty() {
        let (&(rule, down), below) = road.split_last().expect("a rule");
        let (all, first) = (wrong.len(), wrong[..wrong.len().min(20)].join("\n"));
        let (all, shortest) = (wrong.len(), wrong[..wrong.len().min(5)].join("\n"));
        let (begins, depth) = (0, 99);
        let (g, texts) = (appendix().1, texts());
        let (mut classes, mut wrong) = (BTreeMap::new(), Vec::new());
        let (mut rhs, mut began, mut words) = (Vec::new(), all, all);
        let (mut used, mut wrong) = (vec![false; g.rules.len()], Vec::new());
        let class = g.judge(text, &mut vec![true; g.rules.len()]);
        let done = |of: usize, at: usize| {
        let end = heads.get(n + 1).map_or(words.len(), |next| next - 1);
        let g = appendix().1;
        let is: Box<Is> = match (CLASSES.iter().find(|c| c.0 == written), kind) {
        let kind = toks.get(1).filter(|_| toks.len() == 3).map(|t| t.kind);
        let last = toks.len() - 1;
        let mut changed = false;
        let mut derives = |arrow| self.derives(&self.bits(src, &toks.toks, arrow), used);
        let mut pieces: Vec<&str> = quoted.map(|t| t.0.trim_matches('\'')).collect();
        let mut rest = line.split("--").next().unwrap_or_default().trim();
        let mut seen = Set::new();
        let mut sets: Vec<Vec<Item>> = vec![self.of[0].iter().map(|&r| (r, 0, 0)).collect()];
        let mut todo: Vec<(Item, usize)> = done(0, last).map(|i| (i, last)).collect();
        let mut unused = false;
        let named = prose.contains(&format!("`{word}`"));
        let next = |(rule, dot, _): Item| self.rules[rule].rhs.get(dot).copied();
        let no_dot = |three: &[antt_elab::token::Token]| {
        let of = |(at, tok): (usize, &Token)| {
        let Ok(toks) = lex(src).and_then(|raw| antt_elab::layout::layout(src, raw)) else {
        let parsed = antt_elab::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED);
        let quoted = g.terminals.iter().filter(|t| t.0.starts_with('\''));
        let quoted = word != written;
        let read = classes.get(&("derived", "read by both")).unwrap_or(&0);
        let rest = g.alternatives(n, words[at - 1], &words[at + 1..end]);
        let rhs = &self.rules[rule].rhs;
        let said = |from: &[&str], to: &[&str]| from[..from.len() - to.len()].join(" ");
        let shares = rhs.iter().filter(|s| matches!(s, Sym::Non(_))).count();
        let toks = lex(&format!("{{! {word}")).map_or(Vec::new(), |lexed| lexed.toks);
        let word = written.trim_matches('\'').to_string();
        listed,
        loop {
        match (parsed, derives(false)) {
        Ok(())
        panic!("`file` does not reach {}: {MEND}", self.rules[rule].says)
        pieces.extend(["\n", "\n  ", "\n      ", " ", "[]"]);
        pieces.extend(CLASSES.map(|c| c.1));
        self.names.len() - 1
        self.names.push(name);
        self.of.push(Vec::new());
        self.of[of].push(self.rules.len());
        self.rules.push(Rule {
        self.terminals.len() - 1
        self.terminals.push((written.to_string(), is));
        self.within.push(Vec::new());
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        toks.iter().enumerate().map(of).collect()
        true => files(&path),
        while let Some(((rule, dot, from), at)) = todo.pop().filter(|_| unused) {
        while let Some(c) = rest.chars().next() {
        wrong.sort_by_key(String::len);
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
    "*",
    "+",
    "if the parser is right, mend Appendix A in docs/elaborator/appendix-grammar-and-names.md";
    "instance",
    "instances",
    "mod a (x : T) where\nuse p",
    "mod a where",
    "mod b {a} (x : T) (y : T) where\nf = x",
    "module (x : T) {y : T}",
    "module (x : T)",
    "module {a} (x : T) {y : T}",
    "module {a}\nuse (p {a})\nuse (p.q {a, 0}) as r\nuse (p {a, a, a,}).{}\nuse (p {a}).{x}\nuse (p {a}).{x, y, z,}",
    "pattern",
    "pub mod b where\n  use p\nmod c where\n  use p\n  use q\n  use r\npub mod d {u} (x : T) (y : T) where\n  f = x\n  use t\n  g = x\nmod d {u} x {y} ⦃z⦄ where\n  f = x\nmod e where\n  f = x\nuse e",
    "syntax",
    "use (p ..).{x}\nfrom p use *\nfrom p use * as x\nfrom p use x",
    "←",
    "≥",
    "⊔",
    (
    (
    (
    (";;", "", &|k, _| k == VSep),
    ("BigNumeral", "9999999999", &|k, _| k == BigNumeral),
    ("comma-after-a-cofibration", "f : [ a, ] → b"),
    ("group-outside-the-header", "f = λ x.{a = b}"),
    ("header-line-below-a-declaration", "f = x\nuse a"),
    ("Hole", "?", &|k, _| matches!(k, Hole | NamedHole)),
    ("hole-given-to-a-module", "use (a ?)"),
    ("hole-in-the-value-of-an-open", "open ? use {a}"),
    ("LevelBlank", "?ℓ1", &|_, text| {
    ("Name", "x", &|k, _| k == Name),
    ("Numeral", "0x7", &|k, _| matches!(k, Numeral(_))),
    ("package-elsewhere-in-a-header", "use a.{package.b}"),
    ("Proj", ".f", &|k, _| matches!(k, ProjName | ProjNum(_))),
    ("QName", "a.b", &|k, _| k == QName),
    ("second-module-line", "module {a}\nmodule {b}"),
    ("space-round-the-dot-of-a-group", "use a .{b}"),
    ("SyntaxBody", "", &|k, _| k == SyntaxBody),
    ("SyntaxClose", "⟧", &|k, _| k == SyntaxClose),
    ("SyntaxOpen", "⟦", &|k, _| k == SyntaxOpen),
    ("Text", "\"t\"", &|k, _| k == Text),
    ("two-dots-beside-more", "module {a}\nuse (a ..)"),
    ("use-above-its-block", "f = x\nuse a\nmod a where\n  f = x"),
    ("⟨", "", &|k, _| k == VOpen),
    ("⟩", "", &|k, _| k == VClose),
    (parts[0].to_string(), g)
    (paths.map(|path| (path.display().to_string(), read(&path))))
    ),
    ),
    ),
    );
    // (a tenth of port/, for time)
    /// a bit for each terminal that can begin what it derives, and [`EMPTY`] if that can be empty
    /// A short random way up from `rule` to `file`: each step is where the nonterminal of the step before stands.
    /// Earley's recognizer over `toks`, of which the last is the end of the file. `Err`: the token at which no derivation goes on. Marks as `used` the rules that some derivation of the whole uses.
    /// One round of working out [`Rule::begins`] and [`Rule::depth`]. Whether it changed anything.
    /// Reads the alternatives of `of`, which stands in the production `name`, up to a `)` that closes nothing. Gives the words from there on.
    /// the alternative as the appendix writes it
    /// the depth of its least deep derivation
    /// the next token is not this terminal
    /// the rules of each nonterminal
    /// The terminals that each token is, a bit each. A projection that does not touch the token before it is none. `arrow`: a bare `←` is no `Name`.
    /// What the parser and the grammar make of `src`: the class that it falls in, or how they disagree.
    /// where each nonterminal stands
    /// Writes out a random derivation that goes down `road`, in a block whose items stand at column `col`. With no `room` left, each rule is less deep than the one above it.
    ];
    ];
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(|_| {
    assert_eq!(
    assert_eq!(g.names[0], "file", "the first rule must be `file`: {MEND}");
    b
    b c d λ y. y
    b c do a
    b coe r s (i. A) λ y. y
    b → g do a
    begins: u128,
    depth: usize,
    fn alternatives<'w>(&mut self, of: usize, name: &str, all: &'w [&'w str]) -> &'w [&'w str] {
    fn bits(&self, src: &str, toks: &[Token], arrow: bool) -> Vec<u128> {
    fn derives(&self, toks: &[u128], used: &mut [bool]) -> Result<(), usize> {
    fn judge(&self, src: &str, used: &mut [bool]) -> Result<&'static str, String> {
    fn measure(&mut self) -> bool {
    fn nonterminal(&mut self, name: String) -> usize {
    fn road(&self, rng: &mut Rng, rule: usize) -> Vec<Step> {
    fn rule(&mut self, of: usize, rhs: Vec<Sym>, says: String) {
    fn spell(&self, rng: &mut Rng, road: &[Step], room: usize, col: &mut usize, out: &mut String) {
    fn terminal(&mut self, written: &str) -> usize {
    for (code, text) in CONDITIONS.into_iter().chain(as_names) {
    for (n, &at) in heads.iter().enumerate() {
    for line in parts[1].lines() {
    for name in heads.iter().map(|at| words[at - 1].to_string()) {
    for word in (CLASSES.iter().map(|c| c.0)).chain(WORDS_BY_POSITION) {
    let (before, after) = (&src[..it.start as usize], &src[it.end as usize..]);
    let (it, next) = (toks[nth].span, toks.get(nth + 1)?.span);
    let (prose, g) = appendix();
    let (rest, it, next) = (&src[next.end as usize..], it.text(src), next.text(src));
    let as_names = [
    let between = src.get(it.end as usize..next.start as usize)?;
    let code = |line: &str| Some(line.strip_prefix("- `")?.split_once("`:")?.0.to_string());
    let ends = |path: &Path, end: &str| path.to_string_lossy().ends_with(end);
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let heads: Vec<usize> = (1..words.len()).filter(|&i| words[i] == "::=").collect();
    let listed: Vec<String> = prose.lines().filter_map(code).collect();
    let mut g = Grammar::default();
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("an entry").path()).collect();
    let mut words: Vec<&str> = Vec::new();
    let n = std::env::var("ANTT_GRAMMAR_CASES").map_or(12_000, |n| n.parse().expect("a number"));
    let nth = rng.below(toks.len());
    let page = root().join("docs/elaborator/appendix-grammar-and-names.md");
    let page = std::fs::read_to_string(page).expect("the appendix is readable");
    let parts: Vec<&str> = page.split("```").collect();
    let paths = (whole.iter().flat_map(|dir| files(&root().join(dir))))
    let read = |path: &Path| {
    let toks = lex(src).ok()?.toks;
    let under = |path: PathBuf| match path.is_dir() {
    let whole = [
    names: Vec<String>,
    Non(usize),
    Not(usize),
    of: usize,
    of: Vec<Vec<usize>>,
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    paths.into_iter().flat_map(under).collect()
    paths.sort();
    rhs: Vec<Sym>,
    rules: Vec<Rule>,
    says: String,
    Some(match rng.below(6) {
    terminals: Vec<(String, Box<Is>)>,
    Tok(usize),
    while g.measure() {}
    within: Vec<Vec<Step>>,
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
    })
    }),
    });
    });
    };
    };
  a : T
  f : T
  g : T
  open a use {b}
  open f use x
";
#[allow(dead_code)] // (this program uses a part of the generator)
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Appendix A of the elaborator's specification (docs/elaborator/appendix-grammar-and-names.md) is the grammar that `parse.rs` reads. This program reads
//! the appendix, turns it into plain rules, and holds an Earley recognizer over those rules to the parser: what the parser reads the grammar derives, and
//! what the grammar derives the parser reads, except for the conditions that the appendix lists above the grammar.
/// `src` with a token dropped, doubled, swapped with the next, or replaced or joined by `piece`.
/// A rule, and a place in it.
/// A rule, how much of it is read, and where it began.
/// Forms that no other text of [`texts`] holds.
/// Headers, one text each, since a text has one `module` line.
/// Names that are words only where the grammar quotes them.
/// Plain rules. Nonterminal 0 is `file`. A group, and a `?`, `*` or `+` with what it repeats, is a nonterminal with no name.
/// Texts that the parser reads, each with a name.
/// The class of the texts that the parser refuses and the grammar derives only by reading a bare `←` as a `Name`.
/// The refusals that the appendix lists as what its rules cannot say, each with a text that the grammar derives and the parser refuses under that code.
/// The same for a `∀` before a name, in a cofibration.
/// The surface files under `dir`, in sorted order.
/// The terminals that are not quoted, as the appendix's legend names them, each with the text that `spell` writes for it (none for what layout or the lexer writes).
/// The text above the grammar, and the grammar.
/// Whether a token of this kind and this text is a certain terminal.
];
];
];
];
const ARROW: &str = "← as a name";
const CLASSES: [(&str, &str, &Is); 15] = [
const CONDITIONS: [(&str, &str); 12] = [
const CORNERS: &str = "use P.{syntax ⟦◌⟧, syntax ⟪◌⟫ as ⦅◌⦆}
const EMPTY: u128 = 1 << 127;
const FOR_ALL: &str = "∀ as a name";
const HEADERS: [&str; 9] = [
const MEND: &str =
const WORDS_BY_POSITION: [&str; 9] = [
enum Sym {
fn appendix() -> (String, Grammar) {
fn damaged(rng: &mut Rng, src: &str, piece: &str) -> Option<String> {
fn files(dir: &Path) -> Vec<PathBuf> {
fn on_doubtful_texts_the_parser_and_the_grammar_agree() {
fn root() -> PathBuf {
fn texts() -> Vec<(String, String)> {
fn the_legend_and_the_list_above_the_grammar_are_this_programs() {
fn what_the_parser_reads_is_derived_and_every_alternative_is_used() {
from p a use
from p a use x, y as z, syntax s, syntax s as t,
impl Grammar {
mod _ where
mod common;
module _ where
open p use x
open p use x, y, z,
pattern unfoldable abbrev mutual
pub instances s = (a, b)
pub y = record ? { } record _ { } hcom r s [ φ ] [ ]
pub z a b = record c { a.b = c; d = e; }
record O : T where
record R : T where
record { a = c } = b
struct Grammar {
struct Rule {
t = f do a
type Is = dyn Fn(TokKind, &str) -> bool;
type Item = (usize, usize, usize);
type Step = (usize, usize);
u = f do a
unfoldable pub use (p a) as q
unfolding k = (a, b.c,)
use (p a)
use antt_elab::token::TokKind::{self, *};
use antt_elab::token::{Token, lex};
use antt_text::hashed::Set;
use common::Rng;
use p a
use p a as q
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
v = f do a
w = f a coe r s (i. A) λ y. y
x = unfold a b in λ (a b c : T). coe r s (i. A) coe r s (i. A) λ y. ⟦ a ⟧ ⦅ b ⦆.f.0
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
