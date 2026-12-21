// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of blanks (spec §5, §4.5, §4.11, §4.11a), one small text each, in `tests/unifier_rules/`. The line above a declaration says what antt answers: `admit`, `holes` (goals
//! and nothing else), or `refuse KIND`. A declaration with no such line is admitted. `refuse KIND forced`: the text has one solution, which antt does not find; every other refused
//! text is wrong or has several.

use antt_elab::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};

macro_rules! modules {
    ($($test:ident $name:literal)*) => {
        const TEXTS: &[(&str, &str)] = &[$(($name, include_str!(concat!("unifier_rules/", $name, ".antt")))),*];
        $(#[test]
        fn $test() {
            holds_its_marks($name);
        })*
    };
}

modules! {
    base "Base"
    cubes "Cubes"
    determined "Determined"
    faces "Faces"
    fit "Fit"
    holes "Holes"
    horizons "Horizons"
    implicits "Implicits"
    left "Left"
    levels "Levels"
    lookup "Lookup"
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
    waits "Waits"
}

fn checked<R: Send + 'static>(text: String, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat,char,string")
            .expect("they are offered");
        let options = CheckOptions {
            natives,
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let all = TEXTS
            .iter()
            .map(|(name, text)| (format!("unify.{name}"), text.to_string()));
        let c = check_with(
            &text,
            "unify.Main",
            &mut MemoryModules(all.collect()),
            options,
        );
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        f(&c)
    })
}

fn text_of(module: &str) -> &'static str {
    TEXTS.iter().find(|it| it.0 == module).expect("a module").1
}

fn answer(d: &DeclReport) -> String {
    match (d.status, d.errors.first()) {
        (Status::Admitted | Status::Axiom, _) => "admit".into(),
        (_, Some(e)) => format!("refuse {}", e.kind.name()),
        _ if d.status == Status::Unsolved || !d.obligations.is_empty() => "refuse Unsolved".into(),
        (Status::HasHoles, _) => "holes".into(),
        _ => "refuse".into(),
    }
}

/// Each marked declaration's name and mark.
fn marks(text: &str) -> Vec<(&str, &str)> {
    const HEADS: [&str; 8] = [
        "abbrev",
        "instance",
        "data",
        "record",
        "pub",
        "unfoldable",
        "pattern",
        "axiom",
    ];
    let lines = Vec::from_iter(text.lines().map(str::trim));
    let marked = |pair: &[&'_ str]| {
        ["-- admit", "-- refuse", "-- holes"]
            .iter()
            .any(|m| pair[0].starts_with(m))
    };
    (lines.windows(2).filter(|it| marked(it)))
        .map(|pair| {
            let name = pair[1].split(' ').find(|word| !HEADS.contains(word));
            (name.expect("a declaration"), &pair[0][3..])
        })
        .collect()
}

fn holds_its_marks(module: &'static str) {
    let text = text_of(module);
    // (the text is checked as the module `Main`)
    let as_main = text.replace(&format!("mod {module} "), "mod Main ");
    let differ = checked(as_main, move |c| {
        let marks = marks(text);
        let last = |d: &DeclReport| d.name.rsplit('.').next().expect("a name").to_string();
        let mut differ = Vec::new();
        for d in c.decls.iter().filter(|d| !d.name.contains('@')) {
            let mark = marks
                .iter()
                .find(|it| it.0 == last(d))
                .map_or("admit", |it| it.1);
            let got = answer(d);
            if mark.trim_end_matches(" forced") != got
                && !(mark == "refuse" && got.starts_with(mark))
            {
                let words = d
                    .errors
                    .first()
                    .map(|e| e.words().to_string())
                    .unwrap_or_default();
                differ.push(format!("{module} {}: {mark} => {got} {words}", d.name));
            }
        }
        let told = |name: &str| c.decls.iter().any(|d| last(d) == name);
        differ.extend(
            marks
                .iter()
                .filter(|it| !told(it.0))
                .map(|it| format!("{module} {}: no report", it.0)),
        );
        differ
    });
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

/// What a blank is solved by is written as `SPELLING.txt` has it: tactics, limits and prints turn on the spelling.
#[test]
fn solutions_are_spelled_as_listed() {
    let differ = checked(text_of("Spelling").into(), |c| {
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let mut differ = Vec::new();
        for line in include_str!("unifier_rules/SPELLING.txt").lines() {
            let (name, listed) = line.split_once(" = ").expect("name = term");
            let whole = format!("unify.Main.{name}");
            let held = c
                .globals
                .lookup(&format!("{whole}.@unfolding"))
                .or(c.globals.lookup(&whole));
            let body = held.and_then(|d| c.globals.def(d)?.body.term());
            let got = body.map_or("nothing".into(), |it| printer.term(&[], it));
            let got = (["unify.Main.", "unify.Base.", "Prim.Core.", "Prim."].iter())
                .fold(got, |it, module| it.replace(module, ""));
            if got != listed {
                differ.push(format!("{name} = {got}\n   listed: {listed}"));
            }
        }
        differ
    });
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

const HEAD: &str =
    "from unify.Base use ℕ, zero, suc, add, idn, K, Pair, pair\n\nrecord W {ℓ} : Type 0 where\n\n";

/// What antt answers of each declaration of `text` whose name begins with `t`, and its body if it is admitted.
fn answers(text: String) -> Vec<(String, String)> {
    checked(format!("{HEAD}{text}"), |c| {
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let body = |d: &DeclReport| {
            Some(
                printer.term(
                    &[],
                    c.globals
                        .def(c.globals.lookup(&c.kernel_name(&d.name))?)?
                        .body
                        .term()?,
                ),
            )
        };
        let (asked, helpers): (Vec<_>, Vec<_>) =
            c.decls.iter().partition(|d| d.name.starts_with('t'));
        helpers
            .iter()
            .for_each(|d| assert_eq!(d.status, Status::Admitted, "{d:?}"));
        (asked
            .iter()
            .map(|d| (answer(d), body(d).unwrap_or_default())))
        .collect()
    })
}

/// Two terms beside a blank are equal just if the kernel says so of the two alone.
#[test]
fn beside_a_blank_two_terms_are_equal_just_if_they_convert() {
    fn terms(depth: u32) -> Vec<String> {
        if depth == 0 {
            return vec!["x".into(), "y".into(), "zero".into()];
        }
        let below = terms(depth - 1);
        let mut all = below.clone();
        all.extend(
            below
                .iter()
                .flat_map(|t| [format!("suc ({t})"), format!("idn ({t})")]),
        );
        all.extend(
            below[..3]
                .iter()
                .flat_map(|a| below.iter().map(move |b| format!("add ({a}) ({b})"))),
        );
        all.sort();
        all.dedup();
        all
    }
    let all = terms(2);
    let pairs = (0..all.len()).flat_map(|i| (i..all.len()).map(move |j| (i, j)));
    let pairs = Vec::from_iter(
        pairs
            .filter(|(i, j)| (i + 3 * j) % 5 == 0)
            .map(|(i, j)| (&all[i], &all[j])),
    );
    let mut text = String::new();
    for (k, (l, r)) in pairs.iter().enumerate() {
        let forms = [
            format!("ℕ ({l}) ({r})"),
            format!("ℕ (K ({l}) m) ({r})"),
            format!("Pair (pair ({l}) m) (pair ({r}) zero)"),
        ];
        for (form, sides) in forms.iter().enumerate() {
            let name = format!("t{k}_{form}");
            let blank = if form == 0 { "zero" } else { "_" };
            text += &format!(
                "abbrev {name} : ℕ → ℕ → ℕ\n{name} x y = let m : ℕ = {blank} in let e : Id {sides} = refl in let k : Id ℕ m zero = refl in zero\n\n"
            );
        }
    }
    let said = answers(text);
    let mut equal = 0;
    for (pair, three) in pairs.iter().zip(said.chunks(3)) {
        assert!(
            three.iter().all(|it| it.0 == three[0].0),
            "{pair:?}: {three:?}"
        );
        equal += usize::from(three[0].0 == "admit");
    }
    assert!(
        equal > 30 && equal + 30 < pairs.len(),
        "{equal} of {}",
        pairs.len()
    );
}

/// A level over four names: a constant, and for each name its offset if it stands there.
#[derive(Clone, PartialEq, Debug)]
struct Level(u32, [Option<u32>; 4]);

impl Level {
    const NAMES: [&str; 4] = ["β", "p", "q", "r"];

    fn of(c: u32, atoms: &[(usize, u32)]) -> Level {
        let atom = |(name, k): &(usize, u32)| {
            Level(0, std::array::from_fn(|at| (at == *name).then_some(*k)))
        };
        (atoms.iter().map(atom)).fold(Level(c, [None; 4]), |all, it| all.join(&it))
    }

    /// In normal form: a constant that an offset covers is 0.
    fn join(&self, other: &Level) -> Level {
        let atoms: [_; 4] = std::array::from_fn(|k| self.1[k].max(other.1[k]));
        let c = self.0.max(other.0);
        Level(
            if atoms.iter().flatten().any(|k| *k >= c) {
                0
            } else {
                c
            },
            atoms,
        )
    }

    fn plus(&self, k: u32) -> Level {
        Level(self.0 + k, self.1.map(|it| it.map(|n| n + k))).join(&Level(0, [None; 4]))
    }

    /// With `p`, `q` and `r` put in.
    fn at(&self, values: &[Level; 3]) -> Level {
        let rest = Level(self.0, [self.1[0], None, None, None]);
        (self.1[1..].iter().zip(values)).fold(rest, |all, (k, it)| {
            k.map_or(all.clone(), |k| all.join(&it.plus(k)))
        })
    }

    fn text(&self) -> String {
        let atom = |(name, k): (&&str, &Option<u32>)| {
            k.map(|k| {
                if k == 0 {
                    name.to_string()
                } else {
                    format!("({name} + {k})")
                }
            })
        };
        let mut all = Vec::from_iter(Self::NAMES.iter().zip(&self.1).filter_map(atom));
        if self.0 > 0 || all.is_empty() {
            all.insert(0, self.0.to_string());
        }
        all.join(" ⊔ ")
    }
}
