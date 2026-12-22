




























































            "from lib.Line.X {{0, 1}} {one} {two} use f, g, T\n\nt : f zero ≡ {one}\nt = refl\n\nu : g zero ≡ {one}\nu = refl\n\nv : T\nv A = Type 0\n"
            "from lib.Line.X {{0, 1}} {one} {two} use f\n\nt : f (suc zero) ≡ {two}\nt = refl\n"
            "from lib.Line.X {{0, 1}} {one} {two} use some\n\nabbrev n : ⦃s : Some⦄ → ℕ\nn ⦃s⦄ = s.n\n\nt : n ≡ {two}\nt = refl\n"
            "from lib.Line.X.Y {{0, 1}} {one} {two} {three} use g\n\nt : g ≡ {two}\nt = refl\n"
            "lib.App",
            "use lib.Line {{0}} {one} as L\n\nt : L.X.Y.g {{0}} {two} {three} ≡ {two}\nt = refl\n"
            &entry,
            &mut MemoryModules(map),
            .filter(|it| !it.contains("module.@generated"));
            .split("\n\n")
            ["mod X", "mod _"].map(|b| refusal(&format!("{b} (k : ℕ) where\n{d}{it}")));
            CheckOptions::on(stack),
        "  abbrev K : {A : Type 0} → A → Type 0\n  K {A = A} _ = A\n\n  abbrev t : S\n  t = s\n\n  pub f : (x : _) → x ≡ t → ℕ\n  f _ _ = zero\n",
        "  abbrev pub f : ℕ\n  f = g\n    where\n      g : ℕ\n      g = secret\n",
        "  abbrev pub f : ℕ\n  f = secret\n",
        "  data E : D → Type 0 where\n    e : E on\n\n  f : (d : D) → E d → ℕ\n  f (up d) e = k\n",
        "  f : D → ℕ\n  f (on d) = k\n  f _ = k\n",
        "  f : D → ℕ\n  f = elim [ on ↦ k ]\n",
        "  f : D → ℕ\n  f d = g\n    where\n      g : ℕ\n      g = f d\n",
        "  f : D → ℕ\n  f on = k\n  f (up d) = f (up d)\n",
        "  f : D → ℕ\n  f on = k\n  f (up d) = f d\n  f on = k\n",
        "  f : D → ℕ\n  f on = k\n",
        "  f : D ≡ D\n  f = on\n",
        "  f : {d : D} → ℕ\n  f = k\n\n  g : ℕ\n  g = f\n",
        "  mutual\n    f : D → ℕ\n    f d = g d\n    g : D → ℕ\n    g d = f d\n",
        "  P : ℕ → Type 0\n  P _ = ℕ\n\n  p : P secret\n  unfolding P\n  p = zero\n\n  abbrev pub f : _\n  f = p\n",
        "  pub f : secret ≡ secret\n  f = refl\n",
        "mod X (A : Type 0) where
        "mod X (k : ℕ) where
        "mod X (k : ℕ) where
        "pub mod X where\n  secret : ℕ\n  secret = zero\n\n  data S : Type 0 where\n    s : S\n\n";
        "{d}a : X.D\na = X.D.on\n\nb : X.D → X.D\nb X.D.on = X.off\nb X.off = X.D.on\n"
        "{d}from X use D\n\nb : D → D\nb on = D.on\nb _ = D.on\n"
        "{x}from X {{0}} top zero use f\n\nt : f zero ≡ f (suc zero)\nt = refl\n\nu : X.f {{0}} a zero zero ≡ a\nu = refl\n"
        "{x}from X ℕ use L, one, nil, cons\n\nf : L → ℕ\nf (one a) = a\nf _ = zero\n"
        (c, print.expect("it prints"))
        ),
        ),
        ),
        ),
        ),
        );
        admitted(&it);
        assert!(!named.0.is_empty(), "{it}");
        assert!(!named.0.is_empty(), "{it}");
        assert!(print.contains(name), "{name}: {print}");
        assert!(print.contains(name), "{name}: {print}");
        assert_eq!(named, unnamed, "{it}");
        assert_eq!(named, unnamed, "{it}");
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("from lib.Line.X {{0, 1}} use T\n\nv : T {one} {two}\nv A = Type 0\n"),
        format!("from lib.Line.X {{0, 1}} {one} {two} use f\n\nt : f zero ≡ {two}\nt = refl\n");
        format!("use lib.Line {{0}} {one} as L\n\nt : L.X.f {{0}} {two} zero ≡ {one}\nt = refl\n"),
        items.replace("X.", "").replace("X-", "")
        let [named, unnamed] =
        let c = check_with(
        let c = crate::session::check_file(text, stack);
        let items = it
        let items = Vec::from_iter(items).join("\n\n");
        let named = refusal(&format!("{x}{it}"));
        let of = (c.decls.iter()).filter(|d| d.status != crate::session::Status::Admitted);
        let print = antt_text::session::print_items(&c.globals, &c.own_items(), stack);
        let unnamed = refusal(&format!("{}{it}", x.replace("pub mod X", "mod _")));
        None => (d.status.name().into(), String::new()),
        pub unfolding all = (f, own)\n  pub unfolding some = f\n\nt : Id N X.f z\nunfolding X.all\nt = refl\n";
        return ("stopped".into(), format!("{stopped:?}"));
        run(&it, &[]).1
        Some(e) => (e.kind.name(), e.words().replace("`X.", "`")),
        Vec::from_iter(of.map(|d| d.name.clone()))
      $es : $O → $E
      $ez : $E
      $os : $E → $O
      step : ℕ → ℕ
      step m = suc m
    $base : $C
    $cons : A → $L → $L
    $even (suc n) = $odd n
    $even zero = k
    $loop : (i : 𝕀) → $C [ i = 0 ↦ $base | i = 1 ↦ $base ]
    $nil : $L
    $odd (suc n) = $even n
    $odd zero = zero
    ))
    ));
    ));
    ));
    );
    );
    );
    .1;
    [named, dashed]
    ];
    ];
    ];
    abbrev pub f : ℕ → ℕ
    abbrev pub g : ℕ
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!("{x}f : X.L ℕ → ℕ\nf (X.one a) = a\nf _ = zero\n"));
    antt_terms::with_large_stack(move |stack| {
    as_its_twin(
    assert!(c.accepted(), "{:?} {:?}", c.stopped, c.decls);
    assert!(near.contains("write `on`"), "{near}");
    assert_eq!(less(&named), less(&dashed), "{text}");
    assert_eq!(refusal(&other).0, "TypeMismatch");
    assert_eq!(refusal(text), Default::default(), "{text}");
    assert_eq!(refused, ["X.some"]);
    cons : A → L → L
    each.iter().for_each(|it| admitted(it));
    f (suc (suc _)) = c
    f (suc zero) = b
    f zero = a
    for it in each {
    for it in each {
    for name in ["X.add.@where.step", "@{X.add}", "@{X.even,X.odd}", "@{add}"] {
    for name in ["X.L.Below", "X.L.ap_cons", "X.R.it", "X.O.no_confusion"] {
    g = f c
    if let Some(stopped) = &c.stopped {
    let (c, _) = run(text, &[("lib.App.Kid", kid)]);
    let (c, _) = run(text, &[]);
    let (one, two, three) = ("(suc zero)", "(suc (suc zero))", "(suc (suc (suc zero)))");
    let [named, dashed] = twins(text).map(|it| {
    let all = [("lib.Base", BASE), ("lib.Line", LINE)];
    let all = all.iter().chain(more);
    let d = "  data D : Type 0 where\n    on : D\n    up : D → D\n\n";
    let d = "mod X where\n  pub data D : Type 0 where\n    on : D\n    off : D\n\n";
    let dashed = (text.replace("X$", "$").replace('$', "X-")).replace("mod X", "mod _");
    let each = [
    let each = [
    let each = [
    let entry = format!("{USE}{entry}");
    let kid = "from lib.Base use ℕ, zero\n\npub k : ℕ\nk = zero\n\npub mod X where\n  pub f : ℕ\n  f = zero\n";
    let less = |it: &str| {
    let map = Map::from_iter(all.map(|(name, text)| (name.to_string(), text.to_string())));
    let named = text.replace("X$", "X.").replace('$', "");
    let near = refusal(&format!(
    let other =
    let print = as_its_twin(
    let print = as_its_twin(
    let refused = antt_terms::with_large_stack(move |stack| {
    let refused = c.decls.iter().find(|d| d.status != Status::Admitted);
    let text = "pub data N : Type 0 where\n  z : N\n\npub mod X where\n  own : N\n  own = z\n  pub f : N\n  f = own\n  \
    let text = "pub mod Kid\n\npub record X : Type 0 where\n  pub it : ℕ\n\npub mod X where\n  abbrev pub get : X → ℕ\n  get r = r.it\n\nabbrev pub a : X → ℕ\na r = X.get r\n\npub b : (r : X) → X.it r ≡ Kid.k → Kid.X.f ≡ X.get r → ℕ\nb _ _ _ = zero\n";
    let x =
    let x = "mod App {ℓ} (a : ℕ) where
    let x = "mod X (A : Type 0) where
    named
    nil : L
    pub $even : ℕ → ℕ
    pub $odd : ℕ → ℕ
    pub data $E : Type 0 where
    pub data $O : Type 0 where
    pub it : $L
    pub same : it ≡ it
    refused.map_or_else(Default::default, |d| match d.errors.first() {
    step : ℕ → ℕ
    step m = X$add m m
    where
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
  $a = simp $law refl
  $add (suc n) = step ($add n)
  $add zero = k
  $at = refl
  $b = rw ($law k) refl
  $below l = $L.Below {0} (λ _. ℕ) l
  $by = unfold $even in refl {x = k}
  $f n = n
  $law n = refl
  $len $nil = zero
  $len ($cons _ l) = suc ($len l)
  $mk l = record { it = l; same = refl }
  $opened = it
  $two $nil = zero
  $two ($cons _ $nil) = zero
  $two ($cons _ ($cons _ l)) = suc ($two l)
  abbrev $mk : $L → $R
  abbrev pub f : ℕ → ℕ
  abbrev pub mid : ℕ
  abbrev pub T : Type ((ℓ ⊔ κ) + 1)
  f (suc _) = b
  f zero = a
  inside : In.f (suc zero) ≡ b
  inside = refl
  instance abbrev pub some : Some
  mid = b
  mod X {κ} (c : ℕ) where
  mutual
  mutual
  one a = cons a nil
  open $mk $nil use it
  pattern abbrev pub one : A → L
  pub $a : $f ($f k) ≡ k
  pub $add : ℕ → ℕ
  pub $at : $add zero ≡ k
  pub $b : $f k ≡ k
  pub $below : $L → Type 0
  pub $by : $even zero ≡ $even zero
  pub $f : ℕ → ℕ
  pub $law : (n : ℕ) → $f n ≡ n
  pub $len : $L → ℕ
  pub $opened : $L
  pub $two : $L → ℕ
  pub data $C : Type 0 where
  pub data $L : Type 0 where
  pub data L : Type 0 where
  pub from Y use g
  pub mod Y (c : ℕ) where
  pub n : ℕ
  pub record $R : Type 0 where
  some = record { n = b }
  suc : ℕ → ℕ
  T = Type ℓ → Type κ
  unfolding $add
  unfolding $f
  use X {0} zero as In
  where
  zero : ℕ
",
",
",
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
#[track_caller]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks: the names that antt makes in them, and what a line gives to their names.
/// `$f` is a name of the block inside it, and `X$f` after it. The twin has `mod _`, and `X-f` for both.
/// A bundle in a named block opens the block's private names for whoever can name it, and is held to what it shows.
/// The kind and the words of the first refusal; empty if all is admitted.
abbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x
abbrev pub top : ℕ
abbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a
abbrev top : ℕ
add : ℕ → ℕ
add n = step n
after : X$add zero zero ≡ zero
after = refl
apart : (l : X$L ℕ) → Id (X$L ℕ) l l → Type 0
apart l = X$L.NoConfusion {0} ℕ ℕ l l
c : (k : ℕ) → X$f k (X$f k k) ≡ k
c k = simp (X$law k) refl
const BASE: &str = "pub data ℕ : Type 0 where
const LINE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some
const USE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some\n";
d : (k : ℕ) → X$f k (X$f k k) ≡ k
d k = simp laws refl
depth : X$E ℕ → ℕ
depth e = elim e as (λ _. ℕ) (λ _. ℕ) [ X$ez ↦ zero | X$es (_ → h) ↦ suc h | X$os (_ → h) ↦ h ]
field : X$R ℕ → X$L ℕ
field r = r.it
fn a_bundle_in_a_named_block() {
fn a_constructor_is_found_by_its_bare_name() {
fn a_field_or_a_child_is_not_a_blocks_item() {
fn a_line_gives_the_parameters_from_the_outermost_block_on() {
fn a_line_in_the_file_gives_what_the_place_does_not_share() {
fn a_pattern_of_a_block_takes_its_parameters_from_the_type() {
fn a_refusal_in_a_block_reads_as_in_an_unnamed_one() {
fn a_tactic_takes_a_blocks_names() {
fn admitted(text: &str) {
fn as_its_twin(text: &str) -> String {
fn refusal(text: &str) -> (String, String) {
fn run(entry: &str, more: &[(&str, &str)]) -> (Checked, String) {
fn twins(text: &str) -> [String; 2] {
fn what_a_block_keeps_is_held_on_terms() {
fn what_is_derived_for_a_type_is_named_below_it() {
fn what_is_made_for_a_function_is_named_below_it() {
infix 4 ◌≡◌
len (X$cons n l) = suc (len l)
len : X$L ℕ → ℕ
len X$nil = zero
mod _ (b : ℕ) where
mod Line {ℓ} (a : ℕ) where
pub mod X {κ} (b : ℕ) where
pub record Some : Type 0 where
refl {x = x} = λ i. x
ruleset laws = X$law
too : X$odd zero (suc zero) ≡ zero
too = refl
top = a
top = a
unfolding X$add
unfolding X$even
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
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
◌≡◌ {A = A} x y = Path A x y
