





                        v.push((h, 0));
                        v.push((h, s));
                        v.push((s, h));
                        v.push((s, h));
                    "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {lhs} | i = 1 ↦ {rhs} ]\n{name} i = {rhs}\n\n"
                    "{}: {:?} {}",
                    (d.errors.first()).map_or(String::new(), |e| e.message.finding())
                    (format!("{a} {nat} {b}"), format!("{a} {reference} {b}"))
                    (format!("{nat} {a} {b}"), format!("{reference} {a} {b}"))
                    (format!("{nat} {n}"), format!("{reference} {n}"))
                    continue;
                    continue;
                    continue;
                    d.name,
                    d.status,
                    if s == 0 {
                    if s == 0 {
                    if s == 0 {
                    if s == 0 {
                    let n = 13 * a.min(12) + b;
                    v.push((h, s));
                    v.push((s, h));
                    v.push((s, h));
                    }
                    }
                    }
                    }
                )
                ));
                ..CheckOptions::on(stack)
                // (a shift computes that power; `log2` has one argument)
                // (and a power by it is worse: keep to results that it can write out)
                // (multiplication by the unary body is quadratic: keep its larger samples out)
                // +: recursion on the first argument; *: only 0 · huge is affordable by the body
                // -, compare, min and max: the smaller operand bounds the recursion, on either side
                // / and %: recursion on the dividend; and huge by 0, the first clause
                // ^: a huge base to the power 0 is the body's first clause; its other powers multiply
                // by the base, which is beyond the body
                // on binary digits: the body halves the second argument too, unless the first is 0
                0 => v.push((s, h)),
                1 => {
                2 | 5 | 7 | 8 => {
                6 => {
                9..=11 => {
                _ => {
                bare.len() < l.len() && !bare.starts_with("data ") && !bare.starts_with("record ");
                format!(
                if k == 1 && a * b > 400 {
                if k == 6 && b > 1 && a.checked_pow(b as u32).is_none_or(|p| p > 400) {
                if matches!(k, 12 | 13) && (b > 6 || a > 12) || k == 14 && (b > 12 || a > 128) {
                let (lhs, rhs) = if k == 14 {
                let name = format!("law-{k}-{a}-{b}");
                names.push(name);
                natives,
                src.push_str(&format!(
                }
                }
                }
                }
                }
                }
                }
                }
                } else if nat.starts_with(char::is_alphabetic) {
                } else {
                };
            "the native result and the body disagree (or the reference module failed):\n{}",
            && out.contains("abbrev ◌+ᴿ◌ : ℕ → ℕ → ℕ")
            && out.contains("Ordering.lt"),
            &src,
            ("%ᴺ", "%ᴿ", "ℕ"),
            ("*ᴺ", "*ᴿ", "ℕ"),
            ("+ᴺ", "+ᴿ", "ℕ"),
            ("-ᴺ", "-ᴿ", "ℕ"),
            ("/ᴺ", "/ᴿ", "ℕ"),
            ("^ᴺ", "^ᴿ", "ℕ"),
            ("bit_andᴺ", "bit_andᴿ", "ℕ"),
            ("bit_orᴺ", "bit_orᴿ", "ℕ"),
            ("bit_xorᴺ", "bit_xorᴿ", "ℕ"),
            ("compareᴺ", "compareᴿ", "Ordering"),
            ("log2ᴺ", "log2ᴿ", "ℕ"),
            ("maxᴺ", "maxᴿ", "ℕ"),
            ("minᴺ", "minᴿ", "ℕ"),
            ("shift_leftᴺ", "shift_leftᴿ", "ℕ"),
            ("shift_rightᴺ", "shift_rightᴿ", "ℕ"),
            .collect();
            .decls
            .expect("nat is offered");
            .filter(|d| d.status != Status::Admitted)
            .iter()
            .map(|d| {
            .replace(&format!(" {op} "), &format!(" {op}ᴿ "));
            .replace(&format!("◌{op}◌"), &format!("◌{op}ᴿ◌"))
            .select("nat")
            assert!(checked.decls.iter().any(|d| &d.name == n), "{n} missing");
            CheckOptions {
            failures.is_empty(),
            failures.join("\n")
            for (a, b) in samples().into_iter().chain(seam_samples(k)) {
            let bare = (marks.iter()).fold(l, |l, mark| l.strip_prefix(mark).unwrap_or(l));
            let defines =
            let marks = ["unfoldable ", "abbrev ", "pub "];
            match op {
            s + if defines { "abbrev " } else { "" } + bare + "\n"
            v.push((a, b));
            }
            }
            })
            },
        !out.contains(" + ")
        "a renamed name is the beginning of a longer one:\n{out}"
        "abbrev pub Fin : ℕ → Type 0\nFin n = (i : ℕ) × (i < n)\n",
        "abbrev pub ◌<◌ : ℕ → ℕ → Type 0\nn < m = suc n ≤ m\n",
        "bit_and",
        "bit_or",
        "bit_xor",
        "bitwise",
        "compare",
        "differ",
        "digits",
        "div_helper",
        "divmod",
        "from Prim.Native.Nat use ℕ, zero, suc, Ordering, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌, ◌-◌ as ◌-ᴺ◌, ◌/◌ as ◌/ᴺ◌, ◌%◌ as ◌%ᴺ◌, ◌^◌ as ◌^ᴺ◌, compare as compareᴺ, min as minᴺ, max as maxᴺ, bit_and as bit_andᴺ, bit_or as bit_orᴺ, bit_xor as bit_xorᴺ, shift_left as shift_leftᴺ, shift_right as shift_rightᴺ, log2 as log2ᴺ\n{out}"
        "halvings",
        "infix 50 ◌∣◌\nabbrev pub ◌∣◌ : ℕ → ℕ → Type 0\na ∣ b = ∥ ((c : ℕ) × ((i : 𝕀) → ℕ [ i = 0 ↦ b | i = 1 ↦ a * c ])) ∥₁\n",
        "infix 50 ◌≤◌ ◌<◌\npub data ◌≤◌ : ℕ → ℕ → Type 0 where\n  zero-le : {n : ℕ} → zero ≤ n\n  suc-le-suc : {n m : ℕ} → n ≤ m → suc n ≤ suc m\n",
        "log2",
        "max",
        "min",
        "mod_helper",
        "pred",
        "pub data Ordering : Type 0 where\n  lt eq gt : Ordering\n",
        "renamed the operations, kept the types"
        "shift_left",
        "shift_right",
        (1, 100),
        (100, 1),
        (128, 3),
        (40, 7),
        (63, 64),
        (64, 63),
        (7, 40),
        (99, 99),
        (out.split('ᴿ').skip(1)).all(|after| !after.starts_with(char::is_alphanumeric)),
        );
        );
        .1;
        .expect("the module declares ℕ first")
        .filter(|l| !l.starts_with("--") && !l.starts_with("unfolding "))
        .fold(String::new(), |s, l| {
        .split_once("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n")
        // every law declaration was there and admitted
        ];
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(out.contains(dropped), "the module declares:\n{dropped}");
        eprintln!("{} law instances checked", names.len());
        for &s in &small {
        for (k, (nat, reference, ty)) in ops.iter().enumerate() {
        for b in 0..=12u128 {
        for n in &names {
        let checked = check_file_with(
        let failures: Vec<String> = checked
        let mut names = Vec::new();
        let mut src = reference_module();
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let ops: [(&str, &str, &str); 15] = [
        out = out
        out = out.replace(dropped, "");
        out = out.replace(f, &format!("{f}ᴿ"));
        src.push('\n');
        v.push((a, b));
        }
        }
        }
        }
        });
    )
    );
    );
    // (comments go first: an operator's sign may stand in one; the `unfolding` lines go, and each marked definition is an
    // (the names are replaced wherever their letters stand: none may be the beginning of a longer name)
    // `abbrev`, so that the reference computes by its clauses; `pub` goes too: nothing names the reference from outside)
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    for &(a, b) in &[
    for &h in &huge {
    for a in 0..=12u128 {
    for dropped in [
    for f in [
    for op in ["+", "*", "-", "/", "%", "^"] {
    format!(
    let body = src
    let huge = [w - 1, w, w + 1, 10u128.pow(30), 1u128 << 127];
    let mut out = body.to_string();
    let mut v = Vec::new();
    let mut v = Vec::new();
    let small = [0u128, 1, 2, 3, 5, 12];
    let src = antt_native::nat::MODULE;
    let w = 1u128 << 64;
    out = (out.lines())
    v
    v
    }
    }
    }
    }
    }
    }
    });
#[test]
// (Rattle's gate builds this test under Bazel from this one file. A second file taken in here builds under Cargo and
// breaks their gate.)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `a ∘ᴺ b ≡ a ∘ᴿ b`: the left side natively (the module's operation, renamed at the import), the
//! `antt_terms::native::ScalarLiterals::reduce`): on numerals, what the extension computes IS what
//! and its comments, marks and unneeded declarations dropped, so it cannot drift.
//! of argument pairs, one past the 64-bit word among them, conversion must find
//! right by the body. The reference text is the module's source with the operation names changed
//! the kernel. The module's own definitions are admitted a second time under reference names (`◌+ᴿ◌`,
//! The LAW of the `nat` extension's native operations (see
//! the module's checked body computes. The kernel cannot check it. This test samples it, through
//! …), which nothing binds, so they compute by their clauses over the same ℕ. For a spread
/// (small, HUGE) pairs per operation index, ordered so the body's recursion is on the small side.
/// `*`'s large branch except `0 * huge`, and every power whose value passes 400, except `huge ^ 0`, are beyond the
/// a small operand against a HUGE one (2⁶⁴−1, 2⁶⁴, 2⁶⁴+1, 10³⁰, 2¹²⁷): those reach `reduce`'s large
/// Argument pairs: every pair of small numerals (the clauses' base and step cases many times
/// branch and `checked_add`'s overflow seam while the body stays affordable. (Two huge operands,
/// FIRST argument of `+`/`*`, on the smaller of `-`/`compare`/`min`/`max`, and on the dividend of `/` and `%` —
/// imported instead, so that both sides compute in the one ℕ that is bound to the numerals. The
/// order, `Fin` and `∣`, which no operation mentions, are dropped. The native operations are imported as `◌+ᴺ◌` and
/// over, division by zero included), a few larger ones, and — because the bodies recurse on the
/// so on: a use that the renaming missed is then an unknown name, not a call of the native one.
/// The module's definitions under reference names. Its data types ℕ and Ordering are dropped and
/// unary body; `native_ops_large.rs` and `crates/antt-native/tests/nat_second_oracle` hold those to another oracle.)
fn native_operations_agree_with_their_checked_bodies_on_numerals() {
fn reference_module() -> String {
fn samples() -> Vec<(u128, u128)> {
fn seam_samples(op: usize) -> Vec<(u128, u128)> {
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
}
}
}
