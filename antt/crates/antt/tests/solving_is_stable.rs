





















                    "family {k}: as made, admitted: {}\n{}member {v}, admitted: {}\n{}",
                    .expect("one differs");
                    .find(|d| d["name"] == format!("f{v}"))
                    .iter()
                    .position(|a| *a != is_admitted[0])
                    .unwrap_or_else(|| panic!("family {k}: the report has no declaration f{v}"));
                    is_admitted[0],
                    is_admitted[v],
                    show(&members[0]),
                    show(&members[v])
                "-c",
                "family {k}: antt printed no JSON report ({}; exit status 124 means it ran past the 60 s limit)\n{}\n{text}",
                "ulimit -v 8000000 && exec timeout 60 \"$0\" report --no-cache \"$1\"",
                "ℕ".to_string(),
                ));
                _ => None,
                a,
                a,
                a: a.clone(),
                by_mk: *by_mk,
                by_mk: false,
                by_mk: true,
                c,
                c,
                c: wrapped,
                d["status"] == "admitted"
                format!("  let {name} : Eq ℕ {a} {c} = rfl in\n")
                format!("x{j}"),
                format!("y{j}"),
                let d = (doc["declarations"].as_array().expect("declarations").iter())
                let show = |m: &[Let]| m.iter().map(Let::written).collect::<String>();
                let v = is_admitted
                Let::Plain(n, t, _) if t == "ℕ" => Some(n),
                name,
                name,
                name: name.clone(),
                out.status,
                String::from_utf8_lossy(&out.stderr)
                vary.push(format!(
            "_".to_string(),
            "ℕ".to_string(),
            ("zero".to_string(), 0)
            (_, false) => refused += 1,
            (format!("(plus {t} {u})"), v + w)
            (format!("(suc {t})"), v + 1)
            (true, _) => admitted += 1,
            )
            ));
            .arg(&file)
            .arg(common::antt_program())
            .args([
            .collect();
            .collect();
            .expect("antt runs");
            .filter_map(|m| match m {
            .find(|(c, w)| *w == v && *c != a)
            .map(|_| term(rng, &env, 0))
            .map(|v| {
            .map_or_else(|| numeral(v), |(c, _)| c);
            .output()
            0
            1 + rng.below(2) as u32
            ])
            _ => {
            a,
            blanks[rng.below(blanks.len())].clone()
            by_mk,
            c,
            continue;
            env.push((format!("(toN {b} x{j})"), v));
            env.push((format!("y{j}"), v));
            format!("(const (const {c} {y}) {y})"),
            format!("(const {c} (suc {y}))"),
            format!("(const {c} {y})"),
            format!("(idf {c})"),
            format!("(plus zero {c})"),
            format!("n{i}"),
            is_admitted.iter().all(|a| *a),
            is_admitted.iter().any(|a| *a),
            let ((t, v), (u, w)) = (term(rng, env, depth + 1), term(rng, env, depth + 1));
            let (t, v) = term(rng, env, depth + 1);
            let body: String = member.iter().map(Let::written).collect();
            let mut member = lets.to_vec();
            Let::Equation {
            Let::Equation {
            Let::Plain(n, t, v) => format!("  let {n} : {t} = {v} in\n"),
            lets.push(Let::Plain(
            member[i] = Let::Equation {
            members.push(member);
            name: format!("q{k}"),
            panic!(
            text += &format!("\nf{v} : ℕ\nf{v} =\n{body}  zero\n");
            zeros.push(format!("n{i}"));
            }
            }
            } => format!("  let {name} : P {a} = mk {c} in\n"),
            } => {
            })
            })
            };
         away (const e y, idf e, plus zero e) changes whether the declaration is admitted. If many \
         file's header.\n{}",
         one varies: the wrap may only have changed the order in which blanks are solved; see this \
         should pass whole: does the elaborator leave more blanks unsolved?"
         vary: does a check in Unifier::solve read the candidate only with definitions folded? If \
         {refused}, so this test checks little. Each program has a solution, and over a third \
        "Every member is admitted in only {admitted} of {FAMILIES} generated families, and none in \
        "In {} of {FAMILIES} families, wrapping one side of one equation in something that computes \
        "{FAMILIES} families: all admitted {admitted}; none {refused}; VARY {}",
        (self.0 % n as u64) as usize
        ) {
        ));
        // (`H b` is ℕ under the solution, so `zero : H b` is right)
        0..=14 => ("zero".to_string(), 0),
        15..=21 => ("(suc zero)".to_string(), 1),
        72..=87 => {
        ] {
        _ => {
        a: String,
        admitted >= FAMILIES / 3,
        by_mk: bool,
        c if c <= 71 || depth > 1 => env[rng.below(env.len())].clone(),
        c: String,
        common::write(&file, &text).expect("written");
        env.push((format!("n{i}"), v));
        equations.push((a, c));
        for (v, member) in members.iter().enumerate() {
        for wrapped in [
        if rng.below(10) < 7 {
        if v == 0 {
        let (a, v) = term(rng, &env, 0);
        let (written, v) = if rng.below(10) < 3 {
        let b = zeros[rng.below(zeros.len())].clone();
        let by_mk = rng.below(4) == 0;
        let c = (0..60)
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| {
        let file = dir.join(format!("family-{k}.antt"));
        let in_scope: Vec<&String> = (lets[..i].iter())
        let is_admitted: Vec<bool> = (0..members.len())
        let Let::Equation { name, a, c, by_mk } = l else {
        let lets = problem(&mut rng);
        let members = family(&mut rng, &lets);
        let mut text = PRELUDE.to_string();
        let out = Command::new("sh")
        let v = if i == 0 || rng.below(10) < 6 {
        let y = in_scope[rng.below(in_scope.len())];
        lets.push(Let::Equation {
        lets.push(Let::Plain(
        lets.push(Let::Plain(format!("x{j}"), format!("H {b}"), written));
        match (
        match self {
        name: String,
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 << 17;
        self.0 ^= self.0 >> 7;
        vary.is_empty(),
        vary.join("\n")
        vary.len()
        vary.len(),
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
        });
        });
        };
        };
        };
    (0..v).fold("zero".to_string(), |n, _| format!("(suc {n})"))
    );
    );
    );
    // A family with no member admitted cannot vary, so it tests nothing.
    /// `name : Eq ℕ a c = rfl`, or with `by_mk`, `name : P a = mk c`
    /// `name : ty = value`
    assert!(
    assert!(
    common::scratch_project(&dir);
    Equation {
    equations.push((b, numeral(v)));
    fn below(&mut self, n: usize) -> usize {
    fn written(&self) -> String {
    for (i, l) in lets.iter().enumerate() {
    for (k, (a, c)) in equations.into_iter().enumerate() {
    for _ in 0..2 + rng.below(3) {
    for i in 0..1 + rng.below(3) {
    for j in 0..1 + rng.below(2) {
    for k in 0..FAMILIES {
    let (b, v) = blanks[rng.below(blanks.len())].clone();
    let (mut lets, mut env, mut zeros) = (Vec::new(), Vec::new(), Vec::new());
    let (mut vary, mut admitted, mut refused) = (Vec::new(), 0, 0);
    let _ = std::fs::remove_dir_all(&dir);
    let blanks = env.clone();
    let dir = std::env::temp_dir().join(format!("antt-solving-is-stable-{}", std::process::id()));
    let mut equations = Vec::new();
    let mut members = vec![lets.to_vec()];
    let mut rng = Rng(0x2026_1002);
    lets
    match rng.below(100) {
    members
    Plain(String, String, String),
    println!(
    std::fs::create_dir_all(&dir).expect("a directory");
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
  mk : (k : ℕ) → P k
  rfl : Eq A a a
  suc : ℕ → ℕ
  true false : Bool
  zero : ℕ
";
#![cfg(target_os = "linux")]
#[derive(Clone)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! not change whether a declaration is admitted: `docs/elaborator/s5-metavariables.md` §5.3.
//! Reordering independent equations may, and a wrap can expose that: "Order and spelling" in
//! short. Linux only: `ulimit` and `timeout` bound each run.
//! Wrapping one side of an equation in what computes away (`mk (const zero y)` for `mk zero`) must
/// A program that has a solution: values are drawn for its blanks, every equation is true under
/// A small generator of numbers, the same on every machine (xorshift).
/// A term of type ℕ over `env` (what may be named, with its value under the hidden solution), and
/// equation's second side inside something that computes away (`y` is any ℕ in scope there).
/// its value.
/// The problem as made, then one member for each equation and each of five wrappers: that
/// them, and one gives a blank outright. Its terms `x : H b = zero` wait until `b` is known.
abbrev const : {A B : Type 0} → A → B → A
abbrev H : ℕ → Type 0
abbrev idf : {A : Type 0} → A → A
abbrev plus : ℕ → ℕ → ℕ
abbrev toN : (k : ℕ) → H k → ℕ
const a b = a
const FAMILIES: usize = 60;
const PRELUDE: &str = "\
data Bool : Type 0 where
data Eq (A : Type 0) (a : A) : A → Type 0 where
data P : ℕ → Type 0 where
data ℕ : Type 0 where
enum Let {
fn family(rng: &mut Rng, lets: &[Let]) -> Vec<Vec<Let>> {
fn numeral(v: u32) -> String {
fn problem(rng: &mut Rng) -> Vec<Let> {
fn term(rng: &mut Rng, env: &[(String, u32)], depth: u32) -> (String, u32) {
fn what_a_definition_computes_away_does_not_change_which_blanks_are_solved() {
H (suc n) = Bool
H zero = ℕ
idf x = x
impl Let {
impl Rng {
mod common;
plus (suc n) m = suc (plus n m)
plus zero m = m
struct Rng(u64);
toN (suc k) x = zero
toN zero x = x
use std::process::Command;
}
}
}
}
}
}
}
}
