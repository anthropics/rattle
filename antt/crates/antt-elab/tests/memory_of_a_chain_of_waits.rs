








                "eqW a@ (w (h# (g y))) rfl",
                "eqW a@ (wu (h# (g y))) rfl",
                "needW a# (forget (h# y) (r# y)) m# rfl",
                "needW a# (wu (h# y)) (wu e) rfl",
                .replace('@', &(k + 1).to_string())
            "let a# : W = _ in let m# : B = _ in ",
            "let a# : W = _ in let m# : B = _ in ",
            "let h# : B → B = λ z. _ in ",
            "let h# : B → B = λ z. _ in let r# : (z : B) → Q (h# z) = λ z. _ in ",
            "{HEAD}{}{}{left}{open}({last}){close}{right}\n",
            &[
            &[
            &["eqB (h# tt) tt rfl"],
            &["eqB m# (forget tt mk) rfl"],
            &["eqB m# (g tt) rfl"],
            &["eqB m# tt rfl"],
            &["eqB m# tt rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqW a1 (wu e) rfl"],
            &["needW a# (g (h# y)) m# rfl", "eqW a@ (w (h# (g y))) rfl"],
            &["needW a# (h# y) (h# v) rfl", "eqW a@ (w (h# (g y))) rfl"],
            &[],
            &[],
            &[],
            (g : B → B) (e : U) (lam : (B → N) → N) (two : N → N → N) → N\n\
            (isQ : (b : B) → Q b → N) (q : Q tt) (two : N → N → N) → N\ntest need isQ q two = ",
            .with_max_steps(1_000_000_000)
            .with_stack(stack);
            ],
            ],
            abbrev selW : W → W → W\nselW (wu b) x = x\n\n\
            abbrev test : (need : (a c : B) → Eq B (sel a c) tt → N)\n  \
            abbrev test : (needW : (a c d : W) → Eq W (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
            each(last, n + 1..=n + 1),
            each(links, 1..=n),
            each(rest, 1..=n),
            each(sets_off, 1..=1),
            ks.flat_map(|k| t.iter().map(move |t| at(t, k))).collect()
            lets.concat()
            name, length: n, ..
            over.push(found);
            self.head,
            t.replace('#', &k.to_string())
            test needW eqW g e lam two = ",
         long as the context is kept in each postponed comparison, or held while what waited is \
         woken: {over:#?}"
        "antt refused the chain woken {} at length {n}",
        "Peak memory grew 2.1 times or more when a chain of waiting comparisons doubled. Something as \
        "the process that checks chain {chain} at length {n} ended with {}:\n{said}\n{}",
        )
        .args(["--exact", "one_chain", "--ignored", "--nocapture"])
        .concat();
        .env("ANTT_CHAIN", format!("{chain}:{n}"))
        .env_remove("MALLOC_PERTURB_")
        .expect("the process prints VmHWM: and a number of kB")
        .expect("the process starts");
        .output()
        // (in proportion, twice the chain is under twice the memory: a process holds more than its chain)
        // (under it glibc writes over every block that it hands out, so room that a growing list has
        // `two (i₁) (two (i₂) (… iₙ))`
        // reserved and never used counts as resident)
        ]
        ],
        ],
        ],
        ],
        ],
        ],
        antt_elab::session::check_file_with(&text, opts).accepted()
        Chain {
        chain.name
        format!(
        head: "abbrev sel : B → B → B\nsel tt x = x\nsel ff x = x\n\n\
        head: "record U : Type 0 where\n\ndata W : Type 0 where\n  wu : U → W\n\n\
        head: W,
        head: W,
        head: W,
        i,
        if two >= 2.1 * one {
        items: [
        items: [
        items: [
        items: [
        items: [&["need c# c@ rfl"], &["isQ c1 q"], &[], &[]],
        length: 2048,
        length: 2048,
        length: 2048,
        length: 2048,
        length: 4096,
        let (last, before) = items.split_last().expect("an item");
        let (one, two) = (high_water(i, *n), high_water(i, 2 * n));
        let [first, second] = self.lets;
        let [left, right] = self.round;
        let [links, sets_off, rest, last] = self.items;
        let at = |t: &str, k: usize| {
        let close = ")".repeat(before.len());
        let each = |t: &[&str], ks: std::ops::RangeInclusive<usize>| -> Vec<String> {
        let found = format!("woken {name}: {one} kB at {n}, {two} kB at {}", 2 * n);
        let items = [
        let lets = [each(&[first], 1..=n + 1), each(&[second], 1..=n)].concat();
        let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
        let open: String = before.iter().map(|i| format!("(two ({i}) ")).collect();
        let opts = antt_elab::session::CheckOptions::under(limits);
        lets: [
        lets: [
        lets: ["let a# : W = _ in ", "let h# : B → B = λ z. _ in "],
        lets: ["let a# : W = _ in ", "let h# : B → U = λ z. _ in "],
        lets: ["let c# : B = _ in ", ""],
        name: "after a blank is split into its fields",
        name: "after a pruning that is refused",
        name: "after a round of prunings",
        name: "after two spines are intersected",
        name: "at the end of a solve",
        ok,
        out.status,
        out.status.success(),
        over.is_empty(),
        println!("{found}: x{:.2}", two / one);
        return;
        round: ["", ""],
        round: ["lam (λ y. ", ")"],
        round: ["lam (λ y. ", ")"],
        round: ["lam (λ y. ", ")"],
        round: ["lam (λ y. lam (λ v. ", "))"],
        String::from_utf8_lossy(&out.stderr)
        }
        },
        };
        };
    (eqB : (c d : B) → Eq B c d → N) (g : B → B) (forget : (b : B) → Q b → B)\n  \
    (lam : (B → N) → N) (two : N → N → N) → N\ntest needW eqW eqB g forget lam two = ";
    ) in CHAINS.iter().enumerate()
    );
    );
    );
    // (each link's `rfl` waits for its type, and what stands for it costs a step for each entry of the context, spec §5.3: the square of
    // `h#` is split into its fields
    // `sel c# c@ ≡ tt` is stuck on blank `c#`, and its re-run solves `c@`
    // as [`W`], with U, a record type that has no fields, in B's place. The re-run is `h# y ≡ e` at U:
    // as the last, but a second pruning, of `r#`, is refused: its type would name what is dropped
    // the chain in steps, past the default limit at these lengths. This test is of memory)
    // the re-run is `g (h# y) ≡ m#`, and y is not in `m#`'s scope: `h#` is pruned
    // the re-run is `h# y ≡ h# v`: one blank at two spines, pruned where they differ
    /// that are left, for each k up to n, and for n + 1
    /// the `let`s: one of the first for each k up to n + 1, then one of the second for each k up to n
    /// the declarations after [`HEAD`], `test`'s signature, and its left-hand side
    /// the items: the links, for each k up to n; what sets the chain off; what settles the blanks
    /// the shorter of the two lengths at which it is measured
    /// what stands round the items
    /// where the re-runs are woken
    abbrev test : (needW : (a : W) (c d : B) → Eq B (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
    assert!(
    assert!(
    assert!(
    Chain {
    Chain {
    Chain {
    Chain {
    Chain {
    data Eq (A : Type 0) (x : A) : A → Type 0 where\n  rfl : Eq A x x\n\n\
    data Q (b : B) : Type 0 where\n  mk : Q b\n\n";
    fn text(&self, n: usize) -> String {
    for (
    head: &'static str,
    items: [&'static [&'static str]; 4],
    kb.and_then(|kb| kb.parse().ok())
    length: usize,
    let (chain, n) = which.split_once(':').expect("ANTT_CHAIN is NUMBER:LENGTH");
    let chain = &CHAINS[chain.parse::<usize>().expect("ANTT_CHAIN is NUMBER:LENGTH")];
    let kb = peak.and_then(|p| p.split_whitespace().next());
    let mut over = Vec::new();
    let ok = antt_terms::with_large_stack(move |stack| {
    let Ok(which) = std::env::var("ANTT_CHAIN") else {
    let out = std::process::Command::new(std::env::current_exe().expect("this binary"))
    let peak = said.lines().find_map(|l| l.strip_prefix("VmHWM:"));
    let peak = status.lines().find(|l| l.starts_with("VmHWM:"));
    let said = String::from_utf8_lossy(&out.stdout);
    let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status is read");
    let text = chain.text(n.parse().expect("ANTT_CHAIN is NUMBER:LENGTH"));
    lets: [&'static str; 2],
    name: &'static str,
    println!("\n{}", peak.expect("/proc/self/status has a line VmHWM"));
    round: [&'static str; 2],
    {
    }
    }
    });
    },
    },
    },
    },
    },
    };
#![cfg(target_os = "linux")]
#[ignore = "the test below runs it, in a process of its own"]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (No cap on level metavariables bounds that nest, and no chain through
//! a test on Linux alone.
//! high-water mark of resident memory is then the chain's. The mark is read from `/proc`, so this is
//! many `let`s. A list as long as the context, kept in each postponed comparison or held by whatever
//! re-run solves the next one's blank, so the re-runs nest as deep as the chain is long, under as
//! square. In a chain each comparison waits for a blank (`_`, a metavariable), and its
//! the level solver has been written: that one is not measured.) Each chain is checked in a process of its own, whose
//! wakes what waited, then costs the square of the chain's length in memory.
//! What elaboration holds at once is in proportion to a chain of waiting comparisons, not to its
/// A chain, as templates in which `#` stands for a link's number k and `@` for k + 1.
/// does nothing.
/// environment names, as NUMBER:LENGTH, and prints its own peak resident set. Run otherwise, it
/// For the chains whose link k has two comparisons. `selW a# … ≡ …` is stuck on blank `a#`, and its
/// Not a test by itself: the process that [`high_water`] starts. It checks the chain that the
/// re-run does something to blank `h#`. That wakes `a@ ≡ w (h# (g y))`, which waited for `h#` and now
/// solves `a@`.
/// The peak resident set, in kB, of a process that checks `CHAINS[chain]` at length `n`.
];
const CHAINS: [Chain; 5] = [
const HEAD: &str = "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  ze : N\n\n\
const W: &str = "data W : Type 0 where\n  w : B → W\n\nabbrev selW : W → B → B\nselW (w b) x = x\n\n\
fn high_water(chain: usize, n: usize) -> f64 {
fn one_chain() {
fn twice_the_chain_holds_about_twice_the_memory() {
impl Chain {
struct Chain {
}
}
}
}
}
