























                        .body
                        .def(c.globals.lookup(&c.kernel_name(&d.name))?)?
                        .iter()
                        .map(|it| format!("let u = e{n}_{it} s (λ w. w) in ")),
                        .term()?,
                    "0"
                    "_"
                    "abbrev e{n}_{k} {{p q r β}} : S {{p, q, r, β}} → (W {{{l}}} → W {{{r}}}) → ℕ\ne{n}_{k} s f = zero\n\n"
                    "abbrev t{n} {{β p}} : W {{{}}} → ℕ\nt{n} w = let u = at{k} {{β, p, _}} w in zero\n\n",
                    "abbrev t{n}_{k} {{β}} : ℕ\nt{n}_{k} = let s : S {{{}, {}, {}, β}} = record {{}} in {lets}zero\n\n",
                    "{shown:?}"
                    &[],
                    (_, k) => all.join(&e(k + next(3), &[])),
                    (name @ 0..4, k) => all.join(&e(0, &[(name, k)])),
                    .errors
                    .first()
                    .for_each(|it| assert_eq!(written(&it.1, ".S {"), wanted, "{shown:?}"));
                    .iter()
                    .map(|(l, r)| format!("{} ≡ {}", l.text(), r.text())),
                    .map(|e| e.words().to_string())
                    .unwrap_or_default();
                    all[0].0,
                    b.text()
                    blank(p),
                    blank(q),
                    blank(r)
                    c.globals
                    e(0, &[(p, 0), (r, 2)]),
                    format!("({name} + {k})")
                    if *pinned { wanted } else { "refuse Unsolved" },
                    Level(0, [None, Some(1), None, None]),
                    name.to_string()
                    order
                "0".into()
                "abbrev at{k} {{β p r}} : W {{{left}}} → W {{r}}\nat{k} w = record {{}}\n\n"
                "abbrev {name} : ℕ → ℕ → ℕ\n{name} x y = let m : ℕ = {blank} in let e : Id {sides} = refl in let k : Id ℕ m zero = refl in zero\n\n"
                "{asked}"
                "{asked}: {body}"
                && !(mark == "refuse" && got.starts_with(mark))
                (
                (0..=next(most)).fold(e(0, &[]), |all, _| match (next(6) as usize, next(3)) {
                (e(0, &[(p, 0)]), e(0, &[(b, 0), (q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 0), (q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 1)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 5)])),
                (e(0, &[(p, 0)]), e(0, &[(p, 1), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 1)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 1)])),
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(1, &[])),
                (e(0, &[(p, 1)]), e(0, &[(q, 1)])),
                (e(0, &[(p, 2)]), e(0, &[(q, 0), (r, 3)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 1)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 1)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 2)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 5)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 5)])),
                (e(0, &[(q, 0)]), e(1, &[])),
                (e(0, &[(q, 0)]), e(5, &[])),
                (e(0, &[(q, 1)]), e(0, &[(p, 0)])),
                (e(0, &[(q, 1)]), e(0, &[(p, 0)])),
                (e(0, &[(q, 1)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
                (e(0, &[(r, 0)]), e(0, &[])),
                (e(0, &[(r, 0)]), e(2, &[])),
                ),
                ),
                );
                );
                );
                );
                );
                *fit != 1 || written(body, "W {") == [plainly(result)],
                .any(|(l, r)| l.1[k + 1].or(r.1[k + 1]).is_some())
                .filter(|it| !told(it.0))
                .find(|it| it.0 == last(d))
                .flat_map(|a| below.iter().map(move |b| format!("add ({a}) ({b})"))),
                .flat_map(|t| [format!("suc ({t})"), format!("idn ({t})")]),
                .fold(got, |it, module| it.replace(module, ""));
                .globals
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .lookup(&format!("{whole}.@unfolding"))
                .map(|it| format!("{module} {}: no report", it.0)),
                .map_or("admit", |it| it.1);
                .or(c.globals.lookup(&whole));
                0
                ["refuse TypeMismatch", "admit", "refuse Unsolved"][*fit],
                all.iter()
                all.push(it);
                assert_eq!(
                c
                differ.push(format!("{module} {}: {mark} => {got} {words}", d.name));
                differ.push(format!("{name} = {got}\n   listed: {listed}"));
                if k == 0 {
                if system.iter().any(|(l, r)| l.1[k].or(r.1[k]).is_some()) {
                let (l, r) = (l.text(), r.text());
                let (n, result) = (wanted.len(), fit.first().map_or("0".into(), |it| it.text()));
                let fit = Vec::from_iter(candidates.iter().filter(|s| l.join(&s.plus(k)) == *b));
                let lets = String::from_iter(
                let wanted = Vec::from_iter(wanted.split(',').chain(["β"]).map(plainly));
                let words = d
                printer.term(
                said,
                solved += 1;
                system
                system.push((l, r));
                text += &format!(
                text += &format!(
                text += &format!(
                truth[k].text()
                wanted.push((fit.len().min(2), format!("{left} ≡ {}", b.text()), result));
                }
                }
                } else {
                } else {
                })
            "0, β + 5, β + 4",
            "1 ⊔ β, 1, β",
            "1, 1, 1",
            "2, 2, 2",
            "6, 5, 4",
            "refuse TypeMismatch",
            "refuse TypeMismatch",
            "refuse Unsolved",
            "refuse Unsolved",
            "refuse Unsolved",
            "unify.Main",
            "{pair:?}: {three:?}"
            "β + 1, β + 1, 0",
            "β + 1, β + 1, 0",
            "β + 1, β + 2, β",
            "β + 5, 0, β + 4",
            "β + 6, β + 5, β + 4",
            "β, β, 0",
            "β, β, 0",
            &mut MemoryModules(all.collect()),
            &text,
            (0..=most).flat_map(|c| offsets().flat_map(move |a| offsets().map(move |b| (c, a, b))))
            (name.expect("a declaration"), &pair[0][3..])
            )
            );
            );
            );
            );
            );
            ..CheckOptions::on(stack)
            .any(|m| pair[0].starts_with(m))
            .expect("they are offered");
            .filter(|(i, j)| (i + 3 * j) % 5 == 0)
            .for_each(|d| assert_eq!(d.status, Status::Admitted, "{d:?}"));
            .into_iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(i, j)| (&all[i], &all[j])),
            .map(|(name, text)| (format!("unify.{name}"), text.to_string()));
            .map(|(said, it)| (said.to_string(), it, true)),
            .map(|d| (answer(d), body(d).unwrap_or_default())))
            .select("nat,char,string")
            .wrapping_add(1442695040888963407);
            .wrapping_mul(6364136223846793005)
            [(); 3].map(|_| [e(next(3), &[]), e(0, &[(b, next(3))])][next(2) as usize].clone());
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            all.insert(0, self.0.to_string());
            allow_holes: true,
            assert!(
            assert!(all.iter().all(|it| it.0 == all[0].0), "{shown:?}: {all:?}");
            assert_eq!(
            atoms,
            below
            below[..3]
            c.decls.iter().partition(|d| d.name.starts_with('t'));
            for (k, (l, r)) in system.iter().enumerate() {
            for (k, order) in orders(system.len()).iter().enumerate() {
            for b in &candidates {
            format!("Pair (pair ({l}) m) (pair ({r}) zero)"),
            format!("ℕ (K ({l}) m) ({r})"),
            format!("ℕ ({l}) ({r})"),
            holds_its_marks($name);
            if !all.contains(&it) {
            if (open(&l) || open(&r)) && l != r && l.at(&truth) == r.at(&truth) {
            if all[0].0 == "admit" {
            if atoms.iter().flatten().any(|k| *k >= c) {
            if got != listed {
            if mark.trim_end_matches(" forced") != got
            if named(k) {
            k.map(|k| {
            k.map_or(all.clone(), |k| all.join(&it.plus(k)))
            let (name, listed) = line.split_once(" = ").expect("name = term");
            let [l, r] = [(); 2].map(|_| {
            let all = Vec::from_iter(said.by_ref().take(orders(system.len()).len()));
            let blank = if form == 0 { "zero" } else { "_" };
            let blank = |k: usize| {
            let body = held.and_then(|d| c.globals.def(d)?.body.term());
            let got = (["unify.Main.", "unify.Base.", "Prim.Core.", "Prim."].iter())
            let got = answer(d);
            let got = body.map_or("nothing".into(), |it| printer.term(&[], it));
            let held = c
            let it = Level(c, [a, b, None, None]).plus(0);
            let left = l.join(&Level::of(0, &[(3, k)])).text();
            let mark = marks
            let name = format!("t{k}_{form}");
            let name = pair[1].split(' ').find(|word| !HEADS.contains(word));
            let open = |it: &Level| it.1[1..] != [None; 3];
            let shown = Vec::from_iter(
            let whole = format!("unify.Main.{name}");
            Level(0, std::array::from_fn(|at| (at == *name).then_some(*k)))
            marks
            met[*fit] += 1;
            natives,
            options,
            orders(n - 1).into_iter().flat_map(with).collect()
            return vec!["x".into(), "y".into(), "zero".into()];
            Some(
            system
            text += &format!(
            text += &format!(
            three.iter().all(|it| it.0 == three[0].0),
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![vec![]]
            {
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
            } else {
            } else {
            })
            });
            },
            };
        "abbrev",
        "axiom",
        "data",
        "instance",
        "pattern",
        "pub",
        "record",
        "unfoldable",
        "{equal} of {}",
        $(#[test]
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
        ((seed >> 33) % u64::from(below)) as u32
        (_, Some(e)) => format!("refuse {}", e.kind.name()),
        (asked
        (atoms.iter().map(atom)).fold(Level(c, [None; 4]), |all, it| all.join(&it))
        (self.1[1..].iter().zip(values)).fold(rest, |all, (k, it)| {
        (Status::Admitted | Status::Axiom, _) => "admit".into(),
        (Status::HasHoles, _) => "holes".into(),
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
        );
        );
        );
        );
        );
        + head.len();
        .collect()
        .collect()
        .find(head)
        .map(|pair| {
        .replace("α0", "β")
        .replace("α1", "p");
        .replace(['(', ')'], "")
        .unwrap_or_else(|| panic!("no {head} in {body}"))
        ["-- admit", "-- refuse", "-- holes"]
        ];
        _ => "refuse".into(),
        _ if d.status == Status::Unsolved || !d.obligations.is_empty() => "refuse Unsolved".into(),
        all
        all
        all.dedup();
        all.extend(
        all.extend(
        all.join(" ⊔ ")
        all.sort();
        assert!(
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        const TEXTS: &[(&str, &str)] = &[$(($name, include_str!(concat!("unifier_rules/", $name, ".antt")))),*];
        differ
        differ
        differ.extend(
        equal += usize::from(three[0].0 == "admit");
        equal > 30 && equal + 30 < pairs.len(),
        f(&c)
        fixed
        fn $test() {
        for ((said, body), (fit, asked, result)) in answers(text).iter().zip(&wanted) {
        for (c, a, b) in
        for (form, sides) in forms.iter().enumerate() {
        for (n, (_, system, _)) in lot.iter().enumerate() {
        for (wanted, system, pinned) in lot {
        for d in c.decls.iter().filter(|d| !d.name.contains('@')) {
        for k in 0..=2 {
        for line in include_str!("unifier_rules/SPELLING.txt").lines() {
        helpers
        if depth == 0 {
        if n == 0 {
        if self.0 > 0 || all.is_empty() {
        let (asked, helpers): (Vec<_>, Vec<_>) =
        let (many, most, mut system) = (3 + next(2) as usize, 2 + next(2), System::new());
        let (mut text, mut wanted) = (String::new(), Vec::new());
        let all = TEXTS
        let atom = |(name, k): &(usize, u32)| {
        let atom = |(name, k): (&&str, &Option<u32>)| {
        let atoms: [_; 4] = std::array::from_fn(|k| self.1[k].max(other.1[k]));
        let below = terms(depth - 1);
        let body = |d: &DeclReport| {
        let c = check_with(
        let c = self.0.max(other.0);
        let forms = [
        let last = |d: &DeclReport| d.name.rsplit('.').next().expect("a name").to_string();
        let marks = marks(text);
        let mut all = below.clone();
        let mut all = Vec::from_iter(Self::NAMES.iter().zip(&self.1).filter_map(atom));
        let mut all = Vec::new();
        let mut differ = Vec::new();
        let mut differ = Vec::new();
        let mut said = answers(text).into_iter();
        let mut text = String::from("record S {p q r β} : Type 0 where\n\n");
        let named = |k: usize| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let offsets = || std::iter::once(None).chain((0..=most).map(Some));
        let options = CheckOptions {
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let rest = Level(self.0, [self.1[0], None, None, None]);
        let told = |name: &str| c.decls.iter().any(|d| last(d) == name);
        let truth =
        let truth = Vec::from_iter((0..3).map(|k| {
        let with = |it: Vec<usize>| (0..n).map(move |at| [&it[..at], &[n - 1], &it[at..]].concat());
        Level(
        Level(self.0 + k, self.1.map(|it| it.map(|n| n + k))).join(&Level(0, [None; 4]))
        pairs
        pairs.len()
        seed = seed
        systems.push((truth.join(", "), system, false));
        while system.len() < many {
        {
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
        })
        })
        }));
        })*
        };
        };
        };
        };
        };
    "from unify.Base use ℕ, zero, suc, add, idn, K, Pair, pair\n\nrecord W {ℓ} : Type 0 where\n\n";
    ($($test:ident $name:literal)*) => {
    (lines.windows(2).filter(|it| marked(it)))
    );
    );
    );
    // (the text is checked as the module `Main`)
    /// In normal form: a constant that an offset covers is 0.
    /// With `p`, `q` and `r` put in.
    ];
    ];
    all.join(" ⊔ ")
    all.sort();
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    assert!(met.iter().all(|it| *it > 100), "{met:?}");
    assert!(solved > 100, "{solved}");
    base "Base"
    body[from..to].split(',').map(plainly).collect()
    checked(format!("{HEAD}{text}"), |c| {
    const HEADS: [&str; 8] = [
    const NAMES: [&str; 4] = ["β", "p", "q", "r"];
    cubes "Cubes"
    determined "Determined"
    faces "Faces"
    fit "Fit"
    fn at(&self, values: &[Level; 3]) -> Level {
    fn join(&self, other: &Level) -> Level {
    fn of(c: u32, atoms: &[(usize, u32)]) -> Level {
    fn orders(n: usize) -> Vec<Vec<usize>> {
    fn plus(&self, k: u32) -> Level {
    fn terms(depth: u32) -> Vec<String> {
    fn text(&self) -> String {
    for (k, (l, r)) in pairs.iter().enumerate() {
    for (pair, three) in pairs.iter().zip(said.chunks(3)) {
    for _ in 0..400 {
    for l in &rigid {
    for lot in systems.chunks(20) {
    holes "Holes"
    horizons "Horizons"
    implicits "Implicits"
    left "Left"
    let (e, [b, p, q, r]) = (Level::of, [0, 1, 2, 3]);
    let (rigid, candidates) = (levels(2), levels(3));
    let all = terms(2);
    let as_main = text.replace(&format!("mod {module} "), "mod Main ");
    let differ = checked(as_main, move |c| {
    let differ = checked(text_of("Spelling").into(), |c| {
    let fixed: [(&str, System); 17] = [
    let from = body
    let level = level
    let levels = |most: u32| {
    let lines = Vec::from_iter(text.lines().map(str::trim));
    let marked = |pair: &[&'_ str]| {
    let mut all = Vec::from_iter(level.split('⊔').map(str::trim));
    let mut equal = 0;
    let mut met = [0; 3];
    let mut next = move |below: u32| {
    let mut seed = 0x5eed_1eaf_cafe_f00d_u64;
    let mut solved = 0;
    let mut systems = Vec::from_iter(
    let mut text = String::new();
    let pairs = (0..all.len()).flat_map(|i| (i..all.len()).map(move |j| (i, j)));
    let pairs = Vec::from_iter(
    let said = answers(text);
    let text = text_of(module);
    let to = from + body[from..].find('}').expect("it closes");
    levels "Levels"
    lookup "Lookup"
    match (d.status, d.errors.first()) {
    native "Native"
    over_instances "OverInstances"
    pattern "Pattern"
    places "Places"
    premises "Premises"
    records "Records"
    rigid "Rigid"
    scope "Scope"
    sites "Sites"
    sites_applied "SitesApplied"
    sites_block "SitesBlock"
    sites_lib "SitesLib"
    sites_match "SitesMatch"
    skipped "Skipped"
    spelling "Spelling"
    stated "Stated"
    stuck "Stuck"
    TEXTS.iter().find(|it| it.0 == module).expect("a module").1
    type System = Vec<(Level, Level)>;
    waits "Waits"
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
    })
    });
    });
    };
    };
    };
    };
#[derive(Clone, PartialEq, Debug)]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and nothing else), or `refuse KIND`. A declaration with no such line is admitted. `refuse KIND forced`: the text has one solution, which antt does not find; every other refused
//! text is wrong or has several.
//! The rules of blanks (spec §5, §4.5, §4.11, §4.11a), one small text each, in `tests/unifier_rules/`. The line above a declaration says what antt answers: `admit`, `holes` (goals
/// `L ⊔ (?r + k) ≡ b` is refused if no level solves it, solved if one does, and left open if several do: every `L` over two parameters with numbers up to 2, every `b` with numbers up to 3.
/// A level over four names: a constant, and for each name its offset if it stands there.
/// A level's text with no brackets, its summands in order, its parameters named as the texts name them.
/// Each marked declaration's name and mark.
/// never refused; what is solved is that solution.
/// The level arguments that stand behind the first `head` in `body`.
/// The order in which level equations come decides nothing: fixed systems, and random ones that have a solution. In every order the answer is the same; a system with a solution is
/// Two terms beside a blank are equal just if the kernel says so of the two alone.
/// What a blank is solved by is written as `SPELLING.txt` has it: tactics, limits and prints turn on the spelling.
/// What antt answers of each declaration of `text` whose name begins with `t`, and its body if it is admitted.
const HEAD: &str =
fn a_level_beside_rigid_summands_is_solved_just_if_one_level_fits() {
fn answer(d: &DeclReport) -> String {
fn answers(text: String) -> Vec<(String, String)> {
fn beside_a_blank_two_terms_are_equal_just_if_they_convert() {
fn checked<R: Send + 'static>(text: String, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn holds_its_marks(module: &'static str) {
fn marks(text: &str) -> Vec<(&str, &str)> {
fn plainly(level: &str) -> String {
fn solutions_are_spelled_as_listed() {
fn text_of(module: &str) -> &'static str {
fn the_order_of_level_equations_decides_nothing() {
fn written(body: &str, head: &str) -> Vec<String> {
impl Level {
macro_rules! modules {
modules! {
struct Level(u32, [Option<u32>; 4]);
use antt_elab::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};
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
