// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A random driver of the surface builder (`antt_elab::build`), for anyone who changes the builder or the session's checks.
//!
//! ```text
//! cargo run -p antt-elab --example builder_fuzz -- --seed 7 --sequences 2000
//! cargo run -p antt-elab --example builder_fuzz -- --seed 7 --only 1311     # replay one
//! cargo run -p antt-elab --example builder_fuzz -- --self-test              # must FAIL
//! ```
//!
//! A SEQUENCE opens one session entry and submits a few declaration groups to it, each made by a
//! random run of calls on the builder. A group is of one of three kinds, a third each:
//!
//! - TYPED: one of a few small well-typed programs built bottom-up (a universe, an identity, a
//!   projection, a `let`);
//! - CAREFUL: random, but well-scoped by construction (the generator mentions only what it has
//!   bound or declared and places each node once), and seldom well-typed;
//! - CARELESS: one thing done wrong (a variable nothing binds, a node of another group, an
//!   occurrence bound again in its own scope, a product of one component, a written `_` said to be
//!   a name, a constructor line given to a function, a repeated binder with nothing before it, a nesting
//!   past a builder's limit, `where` blocks nested past their cap); for the five mistakes the
//!   builder records as they are made, the rest of the group is built AFTER the mistake, on a
//!   group that already holds a misuse.
//!
//! What is held, and what a failure therefore means:
//!
//! 1. no call, careful or careless, panics in the builder;
//! 2. a closer returns a group or a `Misuse`; for a typed or careful group it returns a group;
//! 3. every group a closer returns is submitted, and neither the session's check nor the
//!    elaboration behind it panics, and no declaration carries an error that only a bug in antt
//!    produces on what is built here (the elaborator's `Internal` and `ClauseNotConfirmed`, the
//!    kernel's `Internal`), whatever else it carries;
//! 4. the session's check does not refuse a typed or careful group (`Submitted::refused` is
//!    `None`), and a careless group IS refused, by its closer or by the session, in words;
//! 5. a typed group is admitted, and later groups mention what it declared.
//!
//! Everything is a function of the seed and the sequence's number, so a failure is replayed with
//! `--only`; the names of the calls the failing sequence made, up to the failure, are printed.
//! The last line counts sequences, groups closed, groups refused by their closer, groups the
//! session refused, and declarations by verdict; the exit status is 1 on any failure. `--self-test`
//! makes the harness wrong on purpose (it holds careless groups to what careful ones are held
//! to, and panics in its third sequence): it must print FAILED lines with their replays and end
//! with exit status 1. That shows two of the checks firing, a caught panic and a refusal of a
//! group held careful, and the reporting and the exit status that all of them share; the others
//! (a careless group let through, a typed program not admitted or without a report, an internal
//! error, an entry that does not open) have not been seen to fire, since nothing is known that
//! would make them.

use antt_elab::ast::{BinderKind, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Cof, Dim, Face, Group, LamBind, Let, LetBind, Level,
    Lhs, Misuse, Node, Pat, Var,
};
use antt_elab::names::{Brand, NameRef, NameTable, branded};
use antt_elab::session::entry::testing::RecordingSession;
use antt_elab::session::entry::{Built, Entry};
use antt_elab::session::{CheckOptions, NoModules, Status};
use antt_elab::span::Span;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

/// xorshift64*: no dependency, the same on every machine.
struct Rng(u64);

impl Rng {
    fn new(seed: u64, sequence: u64) -> Rng {
        // (splitmix64 of the seed, then of that with the sequence's number; never zero)
        let mix = |mut z: u64| {
            z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        Rng(mix(mix(seed) ^ sequence) | 1)
    }

    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }
}

/// The "front end's text": a run of names and blanks, each occurrence handed out once in a
/// sequence (it holds more than six groups of the hungriest kind, the `where`-nesting one, can
/// take; `Seq::name` stops the run if it ever ran out). A name's place is where it stands here, so
/// every place the harness gives the builder lies in this text.
struct Text {
    src: String,
    names: Vec<(String, Span)>,
    blanks: Vec<Span>,
}

impl Text {
    fn new() -> Text {
        let mut src = String::new();
        let (mut names, mut blanks) = (Vec::new(), Vec::new());
        for k in 0..9000 {
            let at = src.len();
            if k % 9 == 8 {
                src.push('_');
                blanks.push(Span::new(at, at + 1));
            } else {
                let n = format!("{}{k}", ["x", "f", "T", "a"][k % 4]);
                src.push_str(&n);
                names.push((n, Span::new(at, src.len())));
            }
            src.push(' ');
        }
        Text { src, names, blanks }
    }
}

/// One sequence's state: the text's occurrences not yet handed out, and the calls made so far.
struct Seq<'s, 't> {
    rng: Rng,
    text: &'s Text,
    table: NameTable<'s, 't>,
    next_name: usize,
    next_blank: usize,
    /// the ids earlier groups of this sequence declared, admitted or not
    declared: Vec<GlobalId>,
    /// the names of the calls made so far: the caller's, so that a panic does not lose them
    calls: &'s mut Vec<String>,
}

impl<'t> Seq<'_, 't> {
    fn say(&mut self, call: impl Into<String>) {
        self.calls.push(call.into());
    }

    fn name(&mut self) -> (NameRef<'t>, Span) {
        // (no wrapping: an occurrence handed out twice could be declared twice in one module)
        let (text, at) = self
            .text
            .names
            .get(self.next_name)
            .expect("the text has more names than a sequence can take");
        self.next_name += 1;
        let n = self
            .table
            .name(&nm(text), *at)
            .expect("a name of the text at its place");
        (n, *at)
    }

    fn var(&mut self) -> Var<'t> {
        let (n, _) = self.name();
        Var::of(&self.table, n)
    }

    fn blank(&mut self) -> Blank<'t> {
        let at = *self
            .text
            .blanks
            .get(self.next_blank)
            .expect("the text has more blanks than a sequence can take");
        self.next_blank += 1;
        Blank::at(&mut self.table, at).expect("a blank of the text at its place")
    }

    fn place(&mut self) -> Span {
        self.text.names[self.rng.below(self.text.names.len())].1
    }
}

/// A random term over the variables in `env`, each node made once and placed once.
fn term<'t>(
    s: &mut Seq<'_, 't>,
    g: &mut Group<'t>,
    env: &mut Vec<Var<'t>>,
    own: NameRef<'t>,
    fuel: u32,
) -> Node {
    let at = s.place();
    let leaf = fuel == 0 || s.rng.chance(4);
    let pick = s.rng.below(if leaf { 6 } else { 16 });
    match pick {
        0 if !env.is_empty() => {
            let x = env[s.rng.below(env.len())];
            s.say(format!(
                "local(#{})",
                x.id().place().expect("a written binder")
            ));
            g.local(x, at)
        }
        1 if !s.declared.is_empty() => {
            let d = s.declared[s.rng.below(s.declared.len())];
            s.say(format!("global({})", d.0));
            g.global(d, at)
        }
        0..=2 => {
            let k = s.rng.below(3) as u32;
            s.say(format!("universe({k})"));
            g.universe(Level::num(k), at)
        }
        3 => {
            s.say("sibling(own)");
            g.sibling(own, at)
        }
        4 => {
            s.say("placeholder");
            g.placeholder(at)
        }
        5 => {
            s.say("interval");
            g.interval(at)
        }
        6 | 7 => {
            let x = s.var();
            let ty = term(s, g, env, own, fuel - 1);
            env.push(x);
            let cod = term(s, g, env, own, fuel - 1);
            env.pop();
            s.say(format!(
                "pi(#{})",
                x.id().place().expect("a written binder")
            ));
            let binds = vec![Bind::Named {
                name: x,
                kind: if s.rng.chance(3) {
                    BinderKind::Implicit
                } else {
                    BinderKind::Explicit
                },
                ty,
            }];
            g.pi(binds, cod, at)
        }
        8 | 9 => {
            let bind = if s.rng.chance(4) {
                LamBind::Anon(s.blank())
            } else {
                let x = s.var();
                env.push(x);
                LamBind::Name(x)
            };
            let pushed = matches!(bind, LamBind::Name(_));
            let body = term(s, g, env, own, fuel - 1);
            if pushed {
                env.pop();
            }
            s.say("lam");
            g.lam(vec![bind], body, at)
        }
        10 | 11 => {
            let f = term(s, g, env, own, fuel - 1);
            let a = term(s, g, env, own, fuel - 1);
            s.say("app");
            g.app(f, Argument::Explicit(a), at)
        }
        12 => {
            let a = term(s, g, env, own, fuel - 1);
            let b = term(s, g, env, own, fuel - 1);
            s.say("tuple");
            g.tuple(vec![a, b], at)
        }
        13 => {
            let a = term(s, g, env, own, fuel - 1);
            let b = term(s, g, env, own, fuel - 1);
            let m = s.place();
            s.say("times");
            let dom = |ty, marker| Bind::Domain {
                kind: BinderKind::Explicit,
                ty,
                marker,
            };
            g.times(vec![dom(a, m), dom(b, m)], at)
        }
        14 => {
            let x = s.var();
            let value = term(s, g, env, own, fuel - 1);
            env.push(x);
            let body = term(s, g, env, own, fuel - 1);
            env.pop();
            s.say(format!(
                "let(#{})",
                x.id().place().expect("a written binder")
            ));
            g.let_(
                Let {
                    pat: LetBind::Name(x),
                    ty: None,
                    value,
                    body,
                },
                at,
            )
        }
        _ => {
            // a partial element over one face, with a dimension variable bound around it
            let i = s.var();
            let ity = g.interval(at);
            env.push(i);
            let body = term(s, g, env, own, fuel - 1);
            let cof = Cof::eq(
                Dim::var(i),
                if s.rng.chance(2) { Dim::ZERO } else { Dim::ONE },
            );
            let sys = g.sys(vec![Face { cof, at, body }], at);
            env.pop();
            s.say(format!(
                "lam(#{} : I). sys",
                i.id().place().expect("a written binder")
            ));
            g.lam(vec![LamBind::Typed { name: i, ty: ity }], sys, at)
        }
    }
}

/// One careful group: a function with an alias clause or a clause of variable patterns.
fn careful<'t>(
    s: &mut Seq<'_, 't>,
    b: &mut Builder<'t>,
) -> (Result<Built<'t>, Misuse>, NameRef<'t>) {
    let (own, own_at) = s.name();
    let mut g = b.group(&[], &[]);
    let mut env = Vec::new();
    let ty = term(s, &mut g, &mut env, own, 4);
    let at = s.place();
    if s.rng.chance(2) {
        let body = term(s, &mut g, &mut env, own, 5);
        s.say("clause(alias)");
        g.clause(Lhs::Alias, body, Vec::new(), at);
    } else {
        let n = 1 + s.rng.below(3);
        let mut pats = Vec::new();
        for _ in 0..n {
            if s.rng.chance(5) {
                pats.push(ArgPat::explicit(Pat::anon(s.blank())));
            } else {
                let x = s.var();
                env.push(x);
                pats.push(ArgPat::explicit(Pat::var(x)));
            }
        }
        let body = term(s, &mut g, &mut env, own, 5);
        s.say(format!("clause({n} patterns)"));
        g.clause(
            Lhs::Patterns {
                pats,
                head_parts: vec![own_at],
            },
            body,
            Vec::new(),
            at,
        );
    }
    s.say("function");
    (g.function(own, ty), own)
}

/// One careful group that is also WELL-TYPED, so that something is admitted and later groups have
/// admitted globals to mention: one of a few small programs, built bottom-up.
fn typed<'t>(s: &mut Seq<'_, 't>, b: &mut Builder<'t>) -> (Result<Built<'t>, Misuse>, NameRef<'t>) {
    let (own, own_at) = s.name();
    let mut g = b.group(&[], &[]);
    let at = s.place();
    let k = s.rng.below(2) as u32;
    match s.rng.below(4) {
        0 => {
            // f : Type (k+1) ; f = Type k
            s.say(format!("TYPED: f : Type {} ; f = Type {k}", k + 1));
            let body = g.universe(Level::num(k), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.universe(Level::num(k + 1), at);
            (g.function(own, ty), own)
        }
        1 => {
            // f : (A : Type k) → A → A ; f A x = x      (the body before the patterns that bind it)
            s.say(format!("TYPED: the identity at Type {k}, by patterns"));
            let (a, a2, x) = (s.var(), s.var(), s.var());
            let body = g.local(x, at);
            let pats = vec![
                ArgPat::explicit(Pat::var(a2)),
                ArgPat::explicit(Pat::var(x)),
            ];
            g.clause(
                Lhs::Patterns {
                    pats,
                    head_parts: vec![own_at],
                },
                body,
                Vec::new(),
                at,
            );
            let (cod, dom) = (g.local(a, at), g.local(a, at));
            let arrow = g.pi(
                vec![Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: dom,
                    marker: at,
                }],
                cod,
                at,
            );
            let tk = g.universe(Level::num(k), at);
            let ty = g.pi(
                vec![Bind::Named {
                    name: a,
                    kind: BinderKind::Explicit,
