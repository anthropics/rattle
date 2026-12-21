











                ..CheckOptions::on(stack)
                cache,
                session_wanted: false,
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  z : N\n  s : N → N\n
            "data N : Type 0 where\n  zero : N\n
            "from fx.Low use N, z, two, P\n\naxiom ax : P two\n\nabbrev x : P two\nx = ax\n\nabbrev r{round} : N\nr{round} = z\n"
            "{normal:?}"
            ("behind", "λ c. \"b\" ∷ c ∷ "),
            ("closed", "λ x. "),
            ("open_", "λ x. "),
            [12, 15, 40].map(|n| format!("(full {}z{})", "(s ".repeat(n), ")".repeat(n)));
            assert!(it == format!("{front}{long}"), "{name}");
            assert!(kept.is_ok(), "{name}");
            assert!(read.len() <= 1 << 12 && read.contains("same z"), "{read}");
            assert!(text.contains(" many"), "{name}: {text}");
            assert_eq!(read.matches("vs").count(), 1 << 9);
            check_path(&path, &top, options).normal_form("x").ok()
            dir: dir.join("cache"),
            full(14),
            full(17)
            let (text, _) = kept.unwrap_or_else(|e| panic!("{name}: {}", e.message));
            let it = checked.normal_form(name).expect("a normal form");
            let kept = checked.normal_form_keeping_proofs(name, (1 << 12, false));
            let kept = checked.normal_form_keeping_proofs(name, (1 << 12, true));
            let options = CheckOptions {
            let read = checked.normal_form_keeping_proofs("v", (1 << 12, whole));
            let read = read.expect("a print").0;
            normal.as_ref().is_some_and(|it| it.ends_with("ax")),
            threads: 0,
            };
        ("antt-project.json", r#"{"name": "fx", "src": "."}"#),
        ("Lib.antt", "pub mod Low\npub mod Top\n"),
        ("Low.antt", low),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        ] {
        assert!(
        assert!(beside == format!("λ x. ({long}, λ i. 0)"));
        assert!(checked.accepted());
        assert!(checked.accepted(), "{text}");
        assert!(checked.accepted(), "{text}");
        assert!(checked.accepted(), "{text}");
        assert!(checked.normal_form("small").is_ok());
        assert!(kept("cut", 1 << 10).expect("a beginning").0.len() < 1 << 12);
        assert!(left == Left::AtALimit { proofs: true } && read("long", true).is_err());
        assert!(long.len() > most && long.starts_with("(same z, of (ax x) (node "));
        assert!(read.ends_with("(λ p. a, λ p. c)"), "{read}");
        assert_eq!(met, Err(Some(antt_terms::store::Resource::Steps)));
        assert_eq!(normal_form(30, name), normal_form(2, name), "{name}");
        assert_eq!(read("short", false).expect("a print").0, "of (ax x) (ax y)");
        assert_eq!(read.expect("a print").0.matches('s').count(), 1 << 18);
        checked.normal_form(name).expect("a normal form")
        for (name, front) in [
        for name in ["own", "shut", "by_cases", "same"] {
        for name in ["path", "function", "field", "argument", "bound"] {
        for whole in [false, true] {
        let (long, left) = read("long", false).expect("a beginning");
        let [a, b, c] =
        let beside = kept("beside", 1 << 20).expect("a normal form").0;
        let cache = Some(Cache {
        let checked = antt_elab::session::check_file(&text, stack);
        let checked = antt_elab::session::check_file(&text, stack);
        let checked = antt_elab::session::check_file(&text, stack);
        let checked = antt_elab::session::check_file(&text, stack);
        let checked = antt_elab::session::check_file(text, stack);
        let checked = check_file_with(&text, options);
        let checked = check_file_with(&text, options);
        let checked = check_file_with(&text, options);
        let checked = check_file_with(text, options);
        let full = |n| format!("full {}z{}", "(s ".repeat(n), ")".repeat(n));
        let kept = |name, most| checked.normal_form_keeping_proofs(name, (most, false));
        let long = format!("\"{}\"", "a".repeat(32768));
        let long = format!("F {}zero{}", "(dup ".repeat(40), ")".repeat(40));
        let many = format!("{}(s z){}", "(twice ".repeat(60), ")".repeat(60));
        let met = checked.normal_form("large").map_err(|e| e.limit);
        let most = 1 << 14;
        let mut options = CheckOptions::on(stack);
        let mut options = CheckOptions::on(stack);
        let mut options = CheckOptions::on(stack);
        let mut options = CheckOptions::on(stack);
        let n = format!("{}(s z){}", "(twice ".repeat(18), ")".repeat(18));
        let n = format!("{}(s z){}", "(twice ".repeat(9), ")".repeat(9));
        let n = format!("{}z{}", "(s ".repeat(links), ")".repeat(links));
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let normal = antt_terms::with_large_stack(move |stack| {
        let path = dir.join("Top.antt");
        let read = checked.normal_form("t").expect("a normal form");
        let read = checked.normal_form_keeping_proofs("deep", (1 << 20, true));
        let read = |name, whole| checked.normal_form_keeping_proofs(name, (most, whole));
        let text = "data N : Type 0 where\n  z : N\n
        let text = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.Char use Char\nfrom Prim.Native.String use String, ◌∷◌\n
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let top = format!(
        options.limits = options.limits.with_max_bytes(1 << 27);
        options.limits = options.limits.with_max_steps(1_000_000);
        options.limits = options.limits.with_max_steps(1_000_000);
        options.limits = options.limits.with_max_steps(200_000);
        options.natives = natives.select("nat,char,string").expect("offered");
        std::fs::write(&path, &top).expect("a file");
        std::fs::write(dir.join(file), text).expect("a file");
        use antt_elab::session::{CheckOptions, check_file_with};
        use antt_elab::session::{CheckOptions, check_file_with};
        use antt_elab::session::{CheckOptions, check_file_with};
        use antt_elab::session::{CheckOptions, Left, check_file_with};
        }
        }
        }
        }
        });
        });
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    for (file, text) in [
    for name in ["shut", "readable", "caller"] {
    for round in 0..2 {
    let _ = std::fs::remove_dir_all(&dir);
    let dir = std::env::temp_dir().join(format!("antt-nf-withheld-{}", std::process::id()));
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub two : N\ntwo = s (s z)\n\npub data P (n : N) : Type 0 where\n  mk : P n\n";
    std::fs::create_dir_all(&dir).expect("a folder");
    use antt_elab::session::{Cache, CheckOptions, check_path};
    }
    }
    }
    })
    })
    })
    })
    })
    })
    })
    })
    })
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
//! A body holds each instance of a chain once, though as a tree it doubles with each link. `antt nf` goes by the graph.
/// A cut text ends at an argument that is left out and too large for a cut copy, so all is read. If that meets a limit, there is still a beginning.
/// A proof that no limit would serve stays as it is written, wherever it stands in data.
/// A text is written once, and so is its end behind what is stuck.
/// Data is read by a list of work, so its depth costs no stack but the printer's and the kernel's.
/// Over a cache the type of an axiom names a definition whose body was not loaded.
/// The indices that a print leaves out grow as the square of its length.
/// The normal form of `name`, under a chain of so many instances with two premises each.
/// The types of the definition, of an axiom, of a data type and of a record double with each call.
/// What is put off has its type from its place, so one text at two types is read at each.
/// What the value shares is written at each use, and each costs a step.
abbrev dup : {{A : Type 0}} → A → P A A\ndup x = pair x x\n
abbrev full : N → T\nfull z = leaf\nfull (s n) = let t = full n in node t t\n
abbrev P : N → N → Type 0\nP a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n
abbrev readable : (A : Type 0) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nreadable A = let g : N → N = λ x. want {n} A in g z\n
abbrev twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
all : N → (k : N) → Path N k k\nall z = λ k i. k\nall (s n) = all n\n
argument : N\nargument = ax (same many)\n
axiom ax : Path N z z → N\n
axiom ax : {{t : T}} → L t → N\n
axiom of : {{A : Type 0}} → N → A → N\n
axiom x : L {a}\naxiom y : L {b}\n
behind : Char → String\nbehind c = \"b\" ∷ c ∷ text 32768 0\n
beside : ℕ → String × Path ℕ 0 0\nbeside x = (text 32768 x, λ i. 0)\n
bound : (Path N z z → N) → N\nbound f = f (same many)\n"
by_cases : (y : {long}) → J y → N\nby_cases y (j _) = zero\n
caller : (a : F z N) (b : F (s z) N) (c : F z (Type 0)) (d : F (s z) (Type 0)) → N × N
caller a b c d = (shut N ⦃a = a⦄ ⦃b = b⦄, shut (Type 0) ⦃a = c⦄ ⦃b = d⦄)\n"
closed : ℕ → String\nclosed _ = text 32768 0\n\nopen_ : ℕ → String\nopen_ x = text 32768 x\n
cut : Char → String\ncut c = mixed 32768 c\n";
data D : Type 0 where\n  d : N → Path N z z → D\n
data J : {long} → Type 0 where\n  j : (y : {long}) → J y\n
data L (t : T) : Type 0 where\n  nil : L t\n
data P (A B : Type 0) : Type 0 where\n  pair : A → B → P A B\n
data T : Type 0 where\n  leaf : T\n  node : T → T → T\n
data T : Type 0 where\n  leaf : T\n  node : T → T → T\n
data V : N → Type 0 where\n  vz : V z\n  vs : {{n : N}} → N → V n → V (s n)\n
deep : N\ndeep = {n}\n"
F : {{A : Type 0}} → A → Type 0\nF x = N\n
field : D\nfield = d z (same many)\n
fn a_body_that_is_withheld_is_passed_over() {
fn a_chain_of_instances_is_evaluated_by_its_links() {
fn a_dear_proof_is_not_computed() {
fn a_long_text_is_not_written_at_each_link() {
fn a_short_print_is_whole_however_much_it_leaves_out() {
fn a_text_that_ends_early_has_a_beginning() {
fn deep_data_is_read() {
fn normal_form(links: usize, name: &'static str) -> String {
fn one_text_is_read_at_each_of_its_types() {
fn the_step_limit_bounds_what_is_written() {
fn types_are_evaluated_by_their_graphs() {
full : N → T\nfull z = leaf\nfull (s n) = let t = full n in node t t\n
function : N × ((k : N) → Path N k k)\nfunction = (z, all many)\n
instance f {{ℓ}} : {{n : N}} {{A : Type ℓ}} ⦃a : F (s n) A⦄ ⦃b : F n A⦄ → F (s (s n)) A\nf = record {{ tag = z }}\n
long : Path N z z × N\nlong = (same z, of (ax x) {c})\n
many : N\nmany = {many}\n
mixed : ℕ → Char → String\nmixed zero c = \"\"\nmixed (suc n) c = \"a\" ∷ c ∷ mixed n c\n
mk : (n : N) → V n\nmk z = vz\nmk (s n) = vs z (mk n)\n
own : {long} → N\nown x = zero\n
path : N × Path N z z\npath = (z, same many)\n
record F {{ℓ}} (n : N) (A : Type ℓ) : Type ℓ where\n  tag : N\n
record R : Type 0 where\n  r : {long}\n
same : N → Path N z z\nsame n = λ i. z\n
same : N → Path N z z\nsame n = λ i. z\n
same : N → Path N z z\nsame z = λ i. z\nsame (s n) = same n\n
same : R → R\nsame x = x\n"
short : N\nshort = of (ax x) (ax y)\n"
shut : ({long} → N) → {long} → N\nshut g x = g x\n
shut {{ℓ}} : (A : Type ℓ) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nshut A = want {n} A\n
small : T\nsmall = {}\n\nlarge : T\nlarge = {}\n",
t : (a b c d : N) → (P a b → N) × (P c d → N)
t a b c d = (let u : N = z in λ p. p 0, let u : N = z in λ p. p 0)\n";
text : ℕ → ℕ → String\ntext zero x = \"\"\ntext (suc n) x = \"a\" ∷ text n x\n
twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
v : Path N z z × V {n}\nv = (same z, mk {n})\n"
want {{ℓ}} : (n : N) (A : Type ℓ) ⦃f : F n A⦄ → N\nwant n A = z\n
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
