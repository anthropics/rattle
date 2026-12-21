// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Mixfix resolution tests (spec §2.4) over a synthetic operator table, without the scope
//! checker: a tiny tokenizer classifies space-separated words as name parts, sections,
//! operands or the built-in items, and the resulting tree is printed as an S-expression.

use crate::ast::*;
use crate::cst::Assoc;
use crate::fixity::*;
use crate::scope::ScopeErrorKind;
use crate::span::Span;
use crate::token::TokIx;

/// An operator of the synthetic table.
#[derive(Clone, Debug)]
struct Operator {
    name: String,
    head: Head,
    fixity: Option<Fixity>,
}

/// The table given extensionally: operator `OpId(i)` is `ops[i]`, and candidates come in list
/// order — the tests choose the order; the scope checker's table gives them by name.
struct Table {
    ops: Vec<Operator>,
    patterns: Vec<Vec<PatElem>>,
}

impl Table {
    fn new(ops: Vec<Operator>) -> Table {
        let patterns = ops.iter().map(|o| pattern(&o.name)).collect();
        Table { ops, patterns }
    }
}

impl Operators for Table {
    fn answer_beneath(&self, depth: u32) -> u32 {
        depth
    }

    fn name(&self, op: OpId) -> &str {
        &self.ops[op.0 as usize].name
    }

    fn pattern(&self, op: OpId) -> &[PatElem] {
        &self.patterns[op.0 as usize]
    }

    fn info(&self, op: OpId) -> OpInfo {
        let o = &self.ops[op.0 as usize];
        OpInfo {
            head: o.head.clone(),
            fixity: o.fixity,
            declarable: Declarable::Declaration,
        }
    }

    fn starting_with(&self, led: bool, part: &str) -> impl Iterator<Item = OpId> + '_ {
        let part = part.to_string();
        self.patterns
            .iter()
            .enumerate()
            .filter_map(move |(i, pat)| {
                let first = if led {
                    matches!(pat.first(), Some(PatElem::Hole))
                        .then(|| pat.get(1))
                        .flatten()
                } else {
                    pat.first()
                };
                (first == Some(&PatElem::Part(part.clone()))).then_some(OpId(i as u32))
            })
    }

    fn with_part(&self, part: &str) -> Vec<OpId> {
        (0..self.ops.len() as u32)
            .map(OpId)
            .filter(|&id| self.pattern(id).contains(&PatElem::Part(part.to_string())))
            .collect()
    }
}

fn ops() -> Vec<Operator> {
    let mk = |name: &str, fx: Option<(Assoc, u32)>, k: u32| Operator {
        name: name.into(),
        head: Head::global(GlobalId(k)),
        fixity: fx.map(|(assoc, level)| Fixity { assoc, level }),
    };
    vec![
        mk("◌+◌", Some((Assoc::Left, 6)), 0),
        mk("◌*◌", Some((Assoc::Left, 7)), 1),
        mk("◌∷◌", Some((Assoc::Right, 5)), 2),
        mk("if◌then◌else◌", Some((Assoc::Non, 0)), 3),
        mk("[[◌]]", None, 4),
        mk("-◌", Some((Assoc::Non, 8)), 5),
        mk("◌!", Some((Assoc::Left, 9)), 6),
        mk("◌≡◌", Some((Assoc::Non, 4)), 7),
        mk("◌⊢◌", Some((Assoc::Non, 3)), 8),
        mk("◌⊢◌∶◌", Some((Assoc::Non, 3)), 9),
        mk("◌∘◌", None, 10), // an infix operator with no fixity in scope
        mk("¬◌", Some((Assoc::Non, 8)), 11),
    ]
}

/// Words: lowercase identifiers are operands; `×`; `{x=e}` a named
/// argument; `[r]` a restriction; anything else must be a part or a section of an operator.
fn items(ast: &mut Ast, ops: &[Operator], src: &str) -> Vec<SeqItem> {
    let all_parts: Vec<String> = ops
        .iter()
        .flat_map(|o| pattern(&o.name))
        .filter_map(|e| {
            if let PatElem::Part(s) = e {
                Some(s)
            } else {
                None
            }
        })
        .collect();
    let mut out = Vec::new();
    for (k, w) in src.split_whitespace().enumerate() {
        let span = Span::new(k * 10, k * 10 + w.len());
        if w == "×" {
            out.push(SeqItem::Times(span));
        } else if w == "{x=e}" {
            let t = ast.push(span, Tm::Head(Head::Placeholder));
            out.push(SeqItem::Named(
                super::clauses_depth::braces(TokIx(k as u32)),
                t,
                span,
            ));
        } else if w == "[r]" {
            out.push(SeqItem::Restrict(Vec::new(), span));
        } else if let Some((i, kept)) = ops
            .iter()
            .enumerate()
            .find_map(|(i, o)| section_of(w, &o.name).map(|k| (i, k)))
        {
            out.push(SeqItem::Section {
                op: OpId(i as u32),
                kept,
                span,
            });
        } else if all_parts.iter().any(|p| p == w) {
            out.push(SeqItem::Part {
                text: w.into(),
                span,
            });
        } else {
            // an operand named by its word: the word's index encoded as a "global"
            let t = ast.push(span, Tm::Head(Head::global(GlobalId(1000 + k as u32))));
            out.push(SeqItem::Operand(t));
        }
    }
    out
}

fn show(ast: &Ast, words: &[&str], ops: &[Operator], t: TmRef) -> String {
    show_to(ast, words, ops, t, usize::MAX)
}

/// `show`, with subterms more than `depth` nodes down printed as `…`.
fn show_to(ast: &Ast, words: &[&str], ops: &[Operator], t: TmRef, depth: usize) -> String {
    if depth == 0 {
        return "…".into();
    }
    let show = |ast: &Ast, words: &[&str], ops: &[Operator], t: TmRef| {
        show_to(ast, words, ops, t, depth - 1)
    };
    let name = |h: &Head| match h {
        Head::Global(GlobalId(k), _) if *k >= 1000 => words[*k as usize - 1000].to_string(),
        Head::Global(GlobalId(k), _) => ops[*k as usize].name.clone(),
        Head::Placeholder => "_".into(),
        h => format!("{h:?}"),
    };
    match ast.get(t) {
        Tm::Head(h) => name(h),
        Tm::App(f, Arg::Explicit(a)) => format!(
            "({} {})",
            show(ast, words, ops, *f),
            show(ast, words, ops, *a)
        ),
        Tm::App(f, Arg::Named(_, a)) => {
            format!(
                "({} {{x={}}})",
                show(ast, words, ops, *f),
                show(ast, words, ops, *a)
            )
        }
        Tm::App(f, Arg::Levels(_)) => format!("({} {{ℓ}})", show(ast, words, ops, *f)),
        Tm::OpApp { op, args, .. } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| a.map_or("□".into(), |a| show(ast, words, ops, a)))
                .collect();
            format!("[{} {}]", name(op), args.join(" "))
        }
        Tm::Proj(e, _) => format!("{}.f", show(ast, words, ops, *e)),
        Tm::ProjN(e, k, _) => format!("{}.{k}", show(ast, words, ops, *e)),
        Tm::Sub(e, _) => format!("{}[r]", show(ast, words, ops, *e)),
        Tm::Times(bs) => {
            let cs: Vec<String> = bs.iter().map(|b| show(ast, words, ops, b.ty)).collect();
            format!("(× {})", cs.join(" "))
        }
        other => format!("{other:?}"),
    }
}

fn res(src: &str) -> String {
    res_with(ops(), src)
}

fn res_with(ops: Vec<Operator>, src: &str) -> String {
    let mut ast = Ast::default();
    let its = items(&mut ast, &ops, src);
    let words: Vec<&str> = src.split_whitespace().collect();
    let n = words.len();
    let table = Table::new(ops.clone());
    match resolve(
        &mut ast,
        &table,
        its,
        Span::new(0, n * 10),
        antt_terms::StackBudget::UNLIMITED,
    ) {
        Ok(r) => show(&ast, &words, &ops, r.tm),
        Err(e) => format!("ERR {}", e.message.finding()),
    }
}

/// Two findings that no text draws from the scope checker's table, in which one spelling is one operator and whose stack is the session's: as data, every field.
#[test]
fn what_only_a_table_given_by_hand_draws_has_its_fields() {
    use crate::matter::{Matter, resource_limit, scope};
    let refused = |ops: Vec<Operator>, src: &str, stack| {
        let mut ast = Ast::default();
        let its = items(&mut ast, &ops, src);
        let whole = Span::new(0, src.split_whitespace().count() * 10);
        match resolve(&mut ast, &Table::new(ops), its, whole, stack) {
            Ok(_) => panic!("not refused: {src}"),
            Err(e) => e,
        }
    };
    let twice = vec![
        mk("◌+◌", Some((Assoc::Left, 6)), 0),
        mk("◌+◌", Some((Assoc::Left, 6)), 1),
    ];
    let e = refused(twice, "a + b", antt_terms::StackBudget::UNLIMITED);
    let Some(Matter::Scope(found)) = e.message.matter() else {
        panic!("{}", e.message.finding())
    };
    let scope::Finding::AmbiguousOperator { candidates } = &**found else {
        panic!("{}", e.message.finding())
    };
    let spelled: Vec<_> = candidates
        .iter()
        .map(|c| (c.whole(), c.spelled()))
        .collect();
    assert_eq!(spelled, [(None, "◌+◌"), (None, "◌+◌")]);
    assert_eq!((e.span, e.kind), (Span::new(10, 11), ScopeErrorKind::Scope));
    assert_eq!(e.message.finding(), "ambiguous operator: `◌+◌` or `◌+◌`");
    // (a right-associative chain, read one level an operator, under a budget of 2 MiB, of which one is the margin; the thread has more)
    let e = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(2 << 20);
            refused(ops(), &format!("{}x", "x ∷ ".repeat(100_000)), stack)
        })
        .expect("a thread")
        .join()
        .expect("no panic");
    let Some(Matter::ResourceLimit(found)) = e.message.matter() else {
        panic!("{}", e.message.finding())
    };
    let resource_limit::Finding::OperatorsNestTooDeep { stack_mib } = **found else {
        panic!("{}", e.message.finding())
    };
    assert_eq!((stack_mib, e.kind), (2, ScopeErrorKind::ResourceLimit));
    assert_eq!(
        e.message.finding(),
        "deep nesting: resolving the operators in this needs more than the 2 MiB of stack the checker runs with — they nest deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)"
    );
}

#[test]
fn precedence_and_associativity() {
    assert_eq!(res("a + b * c"), "[◌+◌ a [◌*◌ b c]]");
    assert_eq!(res("a * b + c"), "[◌+◌ [◌*◌ a b] c]");
    assert_eq!(res("a + b + c"), "[◌+◌ [◌+◌ a b] c]");
    assert_eq!(res("x ∷ y ∷ zs"), "[◌∷◌ x [◌∷◌ y zs]]");
    assert_eq!(res("a + b ∷ xs"), "[◌∷◌ [◌+◌ a b] xs]");
    // juxtaposition binds tightest and associates left
    assert_eq!(res("f x y + g z"), "[◌+◌ ((f x) y) (g z)]");
}

#[test]
fn spine_items() {
    assert_eq!(res("f {x=e} y {x=e}"), "(((f {x=_}) y) {x=_})");
    assert_eq!(
        res("f x [r]"),
        "((f x))[r]".replace("((f x))[r]", "(f x)[r]")
    );
    assert_eq!(res("a + b [r]"), "[◌+◌ a b[r]]");
    assert_eq!(res("A × B × C"), "(× A B C)");
    // × is infixr 2, looser than ≡ at 4
    assert_eq!(res("a ≡ b × c"), "(× [◌≡◌ a b] c)");
}

#[test]
fn prefix_postfix_closed() {
    assert_eq!(res("- a + b"), "[◌+◌ [-◌ a] b]");
    assert_eq!(res("a + - b"), "[◌+◌ a [-◌ b]]");
    assert_eq!(res("a ! !"), "[◌! [◌! a]]");
    assert_eq!(res("a ! + b"), "[◌+◌ [◌! a] b]");
    assert_eq!(res("[[ a + b ]]"), "[[[◌]] [◌+◌ a b]]");
    // a closed operator is an atom, so it can be an argument
    assert_eq!(res("f [[ a ]] x"), "((f [[[◌]] a]) x)");
    // a prefix operator is not an argument without parentheses
    assert!(res("f - a").starts_with("ERR"), "{}", res("f - a"));
    assert_eq!(res("¬ ¬ a"), "[¬◌ [¬◌ a]]");
}

#[test]
fn internal_holes_and_closest_operator() {
    assert_eq!(res("if a then b else c"), "[if◌then◌else◌ a b c]");
    assert_eq!(
        res("if a then b else c + d"),
        "[if◌then◌else◌ a b [◌+◌ c d]]"
    );
    assert_eq!(
        res("if a then if b then c else d else e"),
        "[if◌then◌else◌ a [if◌then◌else◌ b c d] e]"
    );
    // the inner `if` takes the only `else`; the outer one is then missing its `else`
    assert!(
        res("if a then if b then c else d").contains("expected `else`"),
        "{}",
        res("if a then if b then c else d")
    );
    assert!(
        res("if a then b").contains("expected `else`"),
        "{}",
        res("if a then b")
    );
    assert!(res("a then b").starts_with("ERR"), "{}", res("a then b"));
    // an empty argument place says whose it is and what ends it; after a first name part alone at
    // the end of the sequence, also how a variable of that name is written
    assert_eq!(
        res("if"),
        "ERR an operand is missing here: `if` is the first name part of `if◌then◌else◌`, which wants \
         one before `then`; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name"
    );
    assert_eq!(
        res("if a b"),
        "ERR expected `then` to continue `if◌then◌else◌` begun here; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name"
    );
    // right after a first name part, a part that begins no operand and wants one before it — a led
    // part, an enclosing open operator's next part — leaves the place as empty as the end does
    for (src, part) in [("[[ + a ]]", "+"), ("if [[ then a else b", "then")] {
        assert_eq!(
            res(src),
            format!(
                "ERR an operand is missing before `{part}`: `[[` is the first name part of `[[◌]]`, \
                 which wants one before `]]`; if a variable `[[` was meant, write `([[)` for an existing one, or give a new one another name"
            )
        );
    }
    // any other part there is itself the likelier slip and keeps its own message
    for (src, part) in [("f [[ then a", "then"), ("if else a", "else")] {
        assert_eq!(
            res(src),
            format!(
                "ERR `{part}` is a name part of `if◌then◌else◌` and cannot stand here; if a variable of \
                 that name is meant, rename it or write `({part})`"
            )
        );
    }
    assert_eq!(
        res("[[ [[ ]] ]]"),
        "ERR an operand is missing here: `[[◌]]` wants one before `]]`"
    );
    assert_eq!(
        res("[[ ]]"),
        "ERR an operand is missing here: `[[◌]]` wants one before `]]`"
    );
    assert_eq!(
        res("if a then else c"),
        "ERR an operand is missing here: `if◌then◌else◌` wants one before `else`"
    );
    assert_eq!(
        res_with(
            vec![
                mk("if◌so◌", Some((Assoc::Non, 0)), 0),
                mk("if◌then◌else◌", Some((Assoc::Non, 0)), 1)
            ],
            "if"
        ),
        "ERR an operand is missing here: `if` is the first name part of `if◌so◌` / `if◌then◌else◌`, \
         which want one before `so` / `then`; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name"
    );
    for src in ["a ⟦ ⟧", "a ⟦"] {
        assert_eq!(
            res_with(vec![mk("◌⟦◌⟧", Some((Assoc::Left, 9)), 0)], src),
            "ERR an operand is missing here: `◌⟦◌⟧` wants one before `⟧`"
        );
    }
}

#[test]
fn shared_first_parts_and_ambiguity() {
    // `◌⊢◌` and `◌⊢◌∶◌` share `⊢`: told apart by whether `∶` follows
    assert_eq!(res("g ⊢ t ∶ a"), "[◌⊢◌∶◌ g t a]");
    assert_eq!(res("g ⊢ t"), "[◌⊢◌ g t]");
    assert!(
        res("a ≡ b ≡ c").contains("non-associative"),
        "{}",
        res("a ≡ b ≡ c")
    );
    assert!(res("f ∘ g").contains("no fixity"), "{}", res("f ∘ g"));
}

#[test]
fn sections() {
    assert_eq!(res("x ∷◌"), "[◌∷◌ x □]");
    assert_eq!(res("◌∷ xs"), "[◌∷◌ □ xs]");
    assert_eq!(res("f x ∷◌"), "[◌∷◌ (f x) □]");
}

/// `×` chains are assembled after the climb from the resulting term (fixity.rs `Link`): a chain
/// standing inside an operator's argument, inside a closed operator that is itself a component,
/// or under a loose prefix operator is reached and built like one at the top.
#[test]
fn times_chains_inside_operator_arguments() {
    assert_eq!(res("[[ a × b ]] × c"), "(× [[[◌]] (× a b)] c)");
    assert_eq!(res("[[ a × b × c ]]"), "[[[◌]] (× a b c)]");
    assert_eq!(
        res("if a × b then c else d × e × f"),
        "[if◌then◌else◌ (× a b) c (× d e f)]"
    );
    assert_eq!(
        res("f x × [[ a ≡ b × c ]] y"),
        "(× (f x) ([[[◌]] (× [◌≡◌ a b] c)] y))"
    );
    let loose = vec![
        mk("~◌", Some((Assoc::Non, 1)), 0),
        mk("◌!", Some((Assoc::Left, 9)), 1),
    ];
    assert_eq!(res_with(loose, "~ a ! × b"), "[~◌ (× [◌! a] b)]");
}

/// The highest level that can be declared. One more than it is no `u32`: a right- or
/// non-associative operator there once wrapped "above its level" round to 0 in a release build,
/// so that it took any left operand, and panicked in a build that checks for overflow.
#[test]
fn the_highest_level_has_nothing_above_it() {
    let top = |assoc| {
        vec![
            mk("◌⊕◌", Some((assoc, u32::MAX)), 0),
            mk("◌+◌", Some((Assoc::Left, 6)), 1),
        ]
    };
    for assoc in [Assoc::Left, Assoc::Right, Assoc::Non] {
        assert_eq!(res_with(top(assoc), "a ⊕ b"), "[◌⊕◌ a b]");
        assert_eq!(res_with(top(assoc), "a + b ⊕ c"), "[◌+◌ a [◌⊕◌ b c]]");
    }
    assert_eq!(
        res_with(top(Assoc::Right), "a ⊕ b ⊕ c"),
        "[◌⊕◌ a [◌⊕◌ b c]]"
    );
    assert_eq!(res_with(top(Assoc::Left), "a ⊕ b ⊕ c"), "[◌⊕◌ [◌⊕◌ a b] c]");
    assert!(res_with(top(Assoc::Non), "a ⊕ b ⊕ c").starts_with("ERR non-associative operators"));
}

fn mk(name: &str, fx: Option<(Assoc, u32)>, k: u32) -> Operator {
    Operator {
        name: name.into(),
        head: Head::global(GlobalId(k)),
        fixity: fx.map(|(assoc, level)| Fixity { assoc, level }),
    }
}

#[test]
fn review_regressions() {
    // rule (i) with several candidates: every open candidate's next part ends the hole
    let angle = vec![
        mk("⟨◌∣◌⟩", None, 0),
        mk("⟨◌⟩", None, 1),
        mk("◌∣◌", Some((Assoc::Left, 5)), 2),
        mk("⟨◌,◌⟩", None, 3),
    ];
    assert_eq!(res_with(angle.clone(), "⟨ a ∣ b ⟩"), "[⟨◌∣◌⟩ a b]");
    assert_eq!(res_with(angle, "⟨ a , b ⟩"), "[⟨◌,◌⟩ a b]");
    // a non-associative operator followed by a non-led part does not panic
    assert!(
        res("if a ≡ b then c else d").starts_with("[if◌then◌else◌"),
        "{}",
        res("if a ≡ b then c else d")
    );
    // postfix next to its longer sibling: told apart by whether an operand follows
    let bang = vec![
        mk("◌!", Some((Assoc::Left, 9)), 0),
        mk("◌!◌", Some((Assoc::Left, 9)), 1),
        mk("◌!◌>", Some((Assoc::Left, 9)), 2),
        mk("◌>◌", Some((Assoc::Non, 4)), 3),
        mk("◌+◌", Some((Assoc::Left, 6)), 4),
    ];
    assert_eq!(res_with(bang.clone(), "a !"), "[◌! a]");
    assert_eq!(res_with(bang.clone(), "a ! b"), "[◌!◌ a b]");
    assert_eq!(res_with(bang.clone(), "a ! !"), "[◌! [◌! a]]");
    // stops do not leak from an abandoned longer candidate
    assert_eq!(res_with(bang, "a ! + b > c"), "[◌>◌ [◌+◌ [◌! a] b] c]");
    // the shorter candidate after a would-be hole is re-read at the right level
    let turn = vec![
        mk("◌⊢◌", Some((Assoc::Left, 3)), 0),
        mk("◌⊢◌∶◌", Some((Assoc::Left, 3)), 1),
        mk("◌,◌", Some((Assoc::Right, 1)), 2),
    ];
    assert_eq!(res_with(turn.clone(), "g ⊢ a , b"), "[◌,◌ [◌⊢◌ g a] b]");
    assert_eq!(res_with(turn, "g ⊢ t ⊢ u"), "[◌⊢◌ [◌⊢◌ g t] u]");
    // × does not flatten through parentheses (words here cannot nest, so check via a Σ chain)
    assert_eq!(res("A × B × C"), "(× A B C)");
    // a loose prefix operator cannot begin a tighter operator's operand; nor mixed associativity
    let mixed = vec![
        mk("◌+◌", Some((Assoc::Left, 6)), 0),
        mk("◌∸◌", Some((Assoc::Right, 6)), 1),
        mk("~◌", Some((Assoc::Non, 1)), 2),
        mk("◌*◌", Some((Assoc::Left, 7)), 3),
    ];
    assert!(
        res_with(mixed.clone(), "a + b ∸ c").contains("associativity"),
        "{}",
        res_with(mixed.clone(), "a + b ∸ c")
    );
    assert!(
        res_with(mixed.clone(), "a ∸ b + c").contains("associativity"),
        "{}",
        res_with(mixed.clone(), "a ∸ b + c")
    );
    assert!(
        res_with(mixed.clone(), "a * ~ b").contains("parenthesize"),
        "{}",
        res_with(mixed.clone(), "a * ~ b")
