// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt knows of a name that nothing binds, as data ([`NotInScope`]; docs/elaborator/messages-as-data.md).
//!
//! The words are made of the data, in `matter/scope.rs`.

use super::*;
use crate::fixity::Operators;
use crate::matter::scope::{self as home, Guess, HowToBind, NotInScope, Unbound};
use crate::nearest::Near;

/// `Foo-a` read as the `a` of a module `Foo`.
struct Below {
    /// `Foo.a`
    name: String,
    /// the module's whole name
    module: String,
    /// the module's table has `a`. A child's table is not at hand, so it is not asked
    confirmed: bool,
}

/// Whether `Foo.a` is a better guess for `written`, `Foo-a`, than the `nearest` name. It is not if that differs from `written` in joints and case alone. One that no table has
/// `confirmed` gives way to any near name but `Foo` itself.
fn goes_before(nearest: Option<(Near, &str)>, written: &str, confirmed: bool) -> bool {
    let first = at_its_first_joint(written).map(|it| it.0);
    nearest.is_none_or(|(near, name)| near.edits > 0 && (confirmed || Some(name) == first))
}

/// `Foo` and `a` of `Foo::a`, `Foo-a`, `Foo·a` or `Foo_a`. `None`: the name has a dot or a hole, or no joint inside it.
fn at_its_first_joint(name: &str) -> Option<(&str, &str)> {
    let (first, rest) = (name.split_once("::")).or_else(|| name.split_once(['-', '·', '_']))?;
    let plain = !name.contains('.') && !atoms::has_a_hole(name);
    (plain && !first.is_empty() && !rest.is_empty()).then_some((first, rest))
}

pub(super) struct Free {
    /// where the undotted, unescaped names stand that no binder takes; without names like a variable's, names with a `◌` and names in probes
    all: Vec<Span>,
    /// what the file declares or opens, the parts of the operators that it binds, tactics' words, and what has been told
    left_out: TextSet<String>,
    /// the places of the names that the text binds
    bound: Vec<Span>,
    /// the last names of its dotted names, which may begin operators
    last: TextSet<String>,
}

impl Scoper<'_, '_> {
    /// What is known of `text`, a name that nothing binds: that it is [`Self::hidden`] here (`text` may be dotted: its first segment is looked at); that a module on a `use` line has it, which the
    /// line left out or renamed; that `Prim.Axiom` or a native extension's module has it; that it is a part of an operator of such a module; that a signature being read binds it; or that
    /// punctuation is glued to it.
    pub(super) fn unbound(&self, text: &str) -> NotInScope {
        let of = |why| NotInScope {
            name: Self::name_spelling(text),
            why,
            also: None,
            option_of: None,
            guess: None,
        };
        // (a name part, and what is no name, are stated as the text has them)
        let as_it_stands = || Self::as_it_is_kept(text);
        let head = text.split('.').next().unwrap_or(text);
        let refused = self.the_host_refuses(head);
        if let Some((f, why)) = (self.hidden.iter().rev())
            .find(|(o, _)| o.as_str() == head || !refused && atoms::atoms(o).any(|p| p == text))
        {
            let (owner, name_part) = (Self::name_spelling(f), (f != head).then(|| name_part(text)));
            let whose = match why {
                Hidden::OwnWhere => home::WhoseWhere::ItsOwn,
                Hidden::SiblingsWhere => home::WhoseWhere::OfAFunctionOfItsMutualBlock,
                Hidden::ByTheHost(reason) => {
                    let why = Unbound::RefusedByTheHost { reason: *reason };
                    let name = owner;
                    return NotInScope { name, ..of(why) };
                }
                Hidden::Fields => return of(Unbound::InItsOwnFields { record: owner }),
                Hidden::Own(part) => {
                    return of(Unbound::InItsOwn {
                        owner,
                        part: *part,
                        name_part,
                    });
                }
            };
            return of(Unbound::InAWhereBlock {
                function: owner,
                whose,
                name_part,
                in_a_pattern: self.pattern_mode,
            });
        }
        let prim = crate::session::PRIM_MODULE_NAME;
        // (behind a named block's name a member of a type of that name comes first, on a `use` line too)
        let covered = |e: &ModuleExports| {
            let shared = e.block_path().and_then(|it| self.shared(it));
            shared.is_some_and(|item| self.has_member(item, text))
        };
        let mut imported: Vec<(&str, &ModuleExports)> = (self.named_on_lines())
            .filter(|(q, e)| *q != prim && self.asked.has_a_row(e, text))
            .filter(|(_, e)| !covered(e))
            .map(|(q, e)| (q, &**e))
            .collect();
        imported.sort_unstable_by_key(|(q, _)| *q);
        let has = |e: &ModuleExports, g| {
            (self.asked.named(e, text).iter()).any(|it| it.global == g && e.passes(it).is_empty())
        };
        let brought = |g| {
            Some(format!(
                "{}.{text}",
                imported.iter().find(|it| has(it.1, g))?.0
            ))
        };
        let a_block = self.it_is_a_block(text, brought);
        if self.frames.means(text).is_none() && self.frames.means_past(text, true).is_some() {
            return of(a_block.unwrap_or(Unbound::AModule));
        }
        if let Some((q, e)) = imported.first() {
            if let Some(alias) =
                (self.asked.named(e, text).iter()).find_map(|i| self.frames.spelling_of(i.global))
                && alias != text
            {
                return of(Unbound::BroughtUnderAnotherName {
                    from: Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q))),
                    alias: Self::name_spelling(alias),
                });
            }
            let module =
                |q: &str| Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q)));
            return of(Unbound::AModuleHasIt {
                add: self.line_bringing(q, text),
                group: Self::as_it_is_kept(&match self.applied_as_written(q, text) {
                    Some((group, true)) => crate::names::without_parentheses(&group).to_string(),
                    Some(_) => String::new(),
                    None => self.group_as_written(q),
                }),
                module: module(q),
                also: imported[1..].iter().map(|(q, _)| module(q)).collect(),
            });
        }
        let axiom = crate::session::AXIOM_MODULE_NAME;
        let has_it = |e: &Result<Arc<ModuleExports>, _>| {
            (e.as_ref()).is_ok_and(|e| self.asked.has_a_row(e, text))
        };
        if self.available.get(axiom).is_some_and(has_it)
            && !self.taken_from.has(&Unmarked::of(axiom))
        {
            let add = crate::message::Import::of(axiom, text);
            return of(Unbound::TheAxiomModuleHasIt { add });
        }
        let mut native: Vec<&str> = (self.available.sorted())
            .filter(|(m, e)| {
                m.starts_with(crate::session::NATIVE_MODULE_PREFIX)
                    && has_it(e)
                    && !self.taken_from.has(&Unmarked::of(m.as_str()))
            })
            .map(|(m, _)| m.as_str())
            .collect();
        native.sort_unstable();
        if let Some(m) = native.first() {
            return of(Unbound::ANativeModuleHasIt {
                module: Self::as_it_is_kept(m),
                add: crate::message::Import::of(m, text),
            });
        }
        if !atoms::has_a_hole(text) {
            let mut ops: Vec<(String, &str)> = (self.named_on_lines())
                .filter(|(q, _)| *q != prim)
                .flat_map(|(q, e)| {
                    (self.asked.all_of(e).some_names().not_on_a_shelf().iter())
                        .filter(|i| {
                            atoms::has_a_hole(&i.spelling)
                                && atoms::atoms(&i.spelling).any(|p| p == text)
                        })
                        .map(move |i| (i.spelling.clone(), q))
                })
                .filter(|(op, _)| self.frames.means(op).is_none())
                .collect();
            ops.sort_unstable();
            ops.dedup();
            if let [(op, q)] = ops.as_slice() {
                return of(Unbound::NamePartOfAnOperatorNotBrought {
                    name_part: name_part(text),
                    operator: Self::name_spelling(op),
                    module: Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q))),
                    add: self.line_bringing(q, op),
                });
            }
        }
        if let Some((f, how)) = (self.signatures.iter().rev())
            .find_map(|f| Some((f, self.bound_by_telescope(f.ty, text)?)))
        {
            return of(Unbound::BoundByTheSignature {
                function: self.named_at(f.name),
                remedy: self.how_to_bind_it(f, &how, text, text),
            });
        }
        if let Some(part) = crate::token::glued_punctuation(text) {
            return of(Unbound::GluedPunctuation {
                written: as_it_stands(),
                part: Self::as_it_is_kept(part),
            });
        }
        let declared = || self.named_with_underscores(text);
        if let Some(meant) = crate::names::with_holes(text).or_else(declared) {
            return of(Unbound::UnderscoresForHoles {
                meant: Self::as_it_is_kept(&meant),
            });
        }
        match self.a_block_that_has(text, false) {
            Some(in_it) => of(Unbound::ABlockHasIt { in_it }),
            None => of(a_block.unwrap_or(Unbound::NothingMoreIsKnown)),
        }
    }

    /// The operator of which `part` would be a part, if a name in scope looks like it with `_` for each hole: `◌::◌` of `::`, where `_::_` is in scope. Of the local
    /// names only those count that have no letter or digit.
    fn named_with_underscores(&self, part: &str) -> Option<String> {
        let locals = (self.locals.iter().filter_map(|local| local.name.as_deref()))
            .filter(|name| !name.contains(char::is_alphanumeric));
        (self.frames.all_spellings().chain(locals))
            .filter_map(crate::names::with_holes)
            .filter(|meant| atoms::atoms(meant).any(|it| it == part))
            .min()
    }

    /// `refusal`, of the text at `within`. But if that binds a name with no letter or digit, as `x :: xs` binds `::`, and `_::_` is in scope: what a term is told of `::`.
    #[cold]
    pub(super) fn unless_a_sign_was_bound(&self, refusal: ScopeError, within: Span) -> ScopeError {
        let inside = |at: Span| within.start <= at.start && at.end <= within.end;
        let mut bound = self.locals.iter().filter(|local| inside(local.site));
        let told = bound.find_map(|local| {
            let sign = (local.name.as_deref()).filter(|n| !n.contains(char::is_alphanumeric))?;
            let meant = Self::as_it_is_kept(&self.named_with_underscores(sign)?);
            let what = Box::new(NotInScope {
                name: Self::name_spelling(sign),
                why: Unbound::UnderscoresForHoles { meant },
                also: None,
                option_of: None,
                guess: None,
            });
            Some(ScopeError::of(
                local.site,
                home::Finding::NotInScope { what },
            ))
        });
        told.unwrap_or(refusal)
    }

    /// What [`Self::not_meant`] adds to the refusal of a use of `name`, as data. `to_unfold`: it is a name to unfold, so no constructor is offered.
    pub(super) fn not_meant_either(
        &self,
        name: &str,
        to_unfold: bool,
    ) -> Option<home::NotMeantEither> {
        let stated = || Self::name_spelling(name);
        let others = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => vec![g],
            Some(Visible::Cons(gs) | Visible::Ambiguous(gs)) => gs,
            Some(Visible::Where(_) | Visible::Opened(_)) => Vec::new(),
            None if self.frames.qualifier(name).is_some() => {
                return Some(home::NotMeantEither::AModule { name: stated() });
            }
            None => return None,
        };
        let mut qualified: Vec<String> = (others.iter())
            .filter_map(|g| {
                (self.frames.qualifiers().into_iter()).find_map(|(q, e)| {
                    let export = (self.asked.all_of(e).names().iter()).find(|i| i.global == *g)?;
                    (self.passes_alike(e, export, name)).then(|| format!("{q}.{}", export.spelling))
                })
            })
            .collect();
        let imported = !qualified.is_empty();
        qualified.retain(|q| q.split('.').next() != Some(name));
        let behind_its_type = |g: &GlobalId| {
            let row = self.globals.get(*g);
            let GlobalKind::Con { sort } = row.kind else {
                return None;
            };
            let names_it = |it: &&str| {
                matches!(self.lookup_frames(it), Some(Visible::Global(g)) if g == sort)
                    && self.lookup_local(it).is_none()
                    && !self.is_refused_here(it)
            };
            let ty = self.frames.all_spellings().find(names_it)?;
            let own = antt_text::names::bare(row.name);
            Some(Self::name_spelling(&format!("{ty}.{own}")))
        };
        let write: Vec<_> = others.iter().filter_map(behind_its_type).collect();
        // (a constructor that is declared under a brought name has to give way, so the advice to rename stays)
        let clashes = self.hidden.why(name) == Some(Hidden::Own(home::OwnPart::Type));
        if !imported && !to_unfold && !clashes && !write.is_empty() {
            let name = stated();
            return Some(home::NotMeantEither::AConstructor { name, write });
        }
        Some(match (imported, qualified.is_empty()) {
            (true, false) => home::NotMeantEither::Brought {
                name: stated(),
                write: qualified.iter().map(|q| Self::name_spelling(q)).collect(),
            },
            (true, true) => home::NotMeantEither::BroughtWithItsModuleSoNamed { name: stated() },
            (false, _) if self.lookup_blocks(name).is_none() => {
                home::NotMeantEither::BroughtWithoutItsModule { name: stated() }
            }
            (false, _) => home::NotMeantEither::AnotherOfTheFile { name: stated() },
        })
    }

    /// What to do about `bound`, a name that the signature of `f` binds as [`Self::bound_by_telescope`] says, so that the clause's text can write it as `written`.
    fn how_to_bind_it(&self, f: &InHand, how: &BoundSo, bound: &str, written: &str) -> HowToBind {
        let left_out = how.kind.is_implicit() && (how.again || !self.has_the_label(f, bound));
        let (function, bound, written) = (
            self.named_at(f.name),
            Self::name_spelling(bound).of_an_instance(how.kind == BinderKind::Instance),
            Self::name_spelling(written),
        );
        match (left_out, how.explicit_before) {
            (true, false) => HowToBind::OnTheLeft {
                function,
                bound,
                written,
            },
            (true, true) => HowToBind::AtItsPlaceAmongTheArguments {
                function,
                bound,
                written,
            },
            (false, _) => HowToBind::UseWhatTheLeftWrites,
        }
    }

    /// If `e` refuses the declaration `name` for a name that is not in scope, notes a refusal for each other plain name in `group` that nothing binds ([`Admit::refused_too`]).
    /// Call it in the scope of the block around. It notes nothing where a `use *` could bring names, or a missing word is of another language ([`crate::habits`]).
    pub(super) fn may_miss_more(&mut self, name: Option<TokIx>, group: &[DeclId], e: &ScopeError) {
        let missed = e.message.matter().map(|it| it.code()) == Some("not-in-scope");
        let told = missed && !self.reads_on && self.names_may_be_lent.is_none();
        let (Some(name), Some(first), Some(last), true) = (name, group.first(), group.last(), told)
        else {
            return;
        };
        let (first, last) = (
            self.whole.first_of_a_decl(*first),
            self.whole.last_of_a_decl(*last),
        );
        let a_star = |k| {
            self.toks.kind(TokIx(k)) == TokKind::Rw(crate::token::Rw::Use)
                && self.text(TokIx(k + 1)) == "*"
        };
        if (first.0..last.0).any(a_star) {
            return;
        }
        let mut free = (self.free_names.take()).unwrap_or_else(|| self.names_that_may_be_missing());
        let (
            Free {
                all,
                left_out,
                bound,
                last,
            },
            group,
        ) = (&mut free, self.span(first).join(self.span(last)));
        left_out.insert(e.span.text(self.src).to_string());
        let from = all.partition_point(|at| at.start < group.start);
        let more = self.leaving_no_mark(|this| {
            let here = all[from..].iter().take_while(|at| at.end <= group.end);
            let here = here.map(|at| (*at, at.text(this.src)));
            let bound = bound.iter().filter(|at| group.covers(**at));
            let bound = TextSet::from_iter(bound.map(|at| at.text(this.src)));
            let missing = here.filter(|(_, it)| {
                !(left_out.contains(*it) || bound.contains(it) || this.means_something(it))
            });
            let missing = Vec::from_iter(missing);
            let foreign = |it: &str| {
                (crate::habits::way(it).or(crate::habits::way_of_a_name(it))).is_some()
                    && it.starts_with(|c: char| c.is_ascii())
            };
            let words = missing.iter().map(|it| it.1).chain([e.span.text(this.src)]);
            let told = (!{ words }.any(foreign)).then_some(missing);
            let new = |(_, it): &(_, &str)| left_out.insert(it.to_string());
            Vec::from_iter(
                told.into_iter()
                    .flatten()
                    .filter(new)
                    .filter_map(|(at, it)| {
                        let what = Box::new(this.unbound(it));
                        if let Unbound::NamePartOfAnOperatorNotBrought { operator, .. } = &what.why
                            && atoms::atoms(operator.spelled()).any(|part| last.contains(part))
                        {
                            return None;
                        }
                        let finding = crate::matter::scope::Finding::NotInScope { what };
                        Some(ScopeError::of(at, finding))
                    }),
            )
        });
        let name = self.span(name);
        self.missed.extend(more.into_iter().map(|it| (name, it)));
        self.free_names = Some(free);
    }

    fn names_that_may_be_missing(&mut self) -> Free {
        use term_names::{BoundKind, MentionKind};
        let read = term_names::names_in_parsed((self.src, self.toks, self.whole), self.stack);
        let names = read.map(|it| it.names).unwrap_or_default();
        let items = self.whole.exprs().iter().flat_map(|it| match it {
            cst::Expr::Seq(items) => &items[..],
            _ => &[],
        });
        let mut probes = Vec::from_iter(items.filter_map(|it| match it {
            Item::HoleFilled { open, close, .. } => Some(self.span(*open).join(self.span(*close))),
            _ => None,
        }));
        probes.sort_by_key(|it| std::cmp::Reverse(it.start));
        let free = names.mentioned.iter().filter(|it| {
            while probes.pop_if(|probe| probe.end <= it.at.start).is_some() {}
            it.kind == MentionKind::Name
                && it.binder.is_none()
                && it.at.text(self.src) == it.name
                && !atoms::has_a_hole(&it.name)
                && !crate::names::like_a_variable(&it.name)
                && !probes.last().is_some_and(|probe| probe.covers(it.at))
        });
        let all = Vec::from_iter(free.map(|it| it.at));
        let words = self.leaving_no_mark(|this| {
            let brought = (this.frames.lines().map(|it| &it.imports))
                .flat_map(|all| all.spellings().filter_map(|it| all.members(it).next()));
            let tables = this.frames.qualifiers().into_iter();
            let tables = tables.flat_map(|it| this.asked.all_of(it.1).names());
            let all = (brought.map(|it| it.global)).chain(tables.map(|it| it.global));
            let tactics = all.map(|it| this.globals.get(it).kind);
            Vec::from_iter(tactics.flat_map(|kind| match kind {
                GlobalKind::Tactic(shapes, besides) => {
                    let places = shapes.iter().flat_map(|it| it.places);
                    let words = places.filter_map(|it| match it {
                        crate::tactic::Place::Word(word) => Some(*word),
                        _ => None,
                    });
                    words
                        .chain(besides.options.iter().map(|it| it.word))
                        .collect()
                }
                _ => Vec::new(),
            }))
        });
        let its_own =
            |it: &&term_names::Bound| it.kind != BoundKind::Variable || atoms::has_a_hole(&it.name);
        let own = (names.bound.iter().filter(its_own)).flat_map(|it| atoms::atoms(&it.name));
        let left_out = own.chain(words).chain([crate::tactic::BACK_MARK]);
        let left_out = left_out.map(str::to_string).collect();
        let dotted = names
            .mentioned
            .iter()
            .filter_map(|it| it.name.rsplit_once('.'));
        Free {
            all,
            left_out,
            bound: names.bound.iter().map(|it| it.at).collect(),
            last: dotted.map(|it| it.1.to_string()).collect(),
        }
    }

    /// [`Self::unbound`], which goes through all that is in scope, if someone is told; else the bare refusal.
    pub(super) fn unbound_if_told(&self, text: &str) -> NotInScope {
        match self.refusals_are_untold() {
            true => NotInScope {
                name: Self::name_spelling(text),
                why: Unbound::NothingMoreIsKnown,
                also: None,
                option_of: None,
                guess: None,
            },
            false => self.unbound(text),
        }
    }

    fn has_the_label(&self, f: &InHand, name: &str) -> bool {
        f.labels.iter().any(|label| self.text(*label) == name)
    }

    /// [`Self::unbound_at`] without the guess.
    fn unbound_as_far_as_is_known(&self, text: &str, start: usize, at: Span) -> NotInScope {
        let mut said = self.unbound(text);
        if let Some((before, from)) = self.src.split_at_checked(at.start as usize)
            && before.ends_with(['(', '{', '⦃'])
            && let Some(names) = from.split(['(', ')', '{', '}', '"', '\n']).next()
            && let Some(tight) = (names
                .split(' ')
                .take_while(|it| *it != ":" && !it.starts_with("--")))
            .find(|word| {
                let a_type = |(_, ty): (&str, &str)| ty.starts_with(char::is_alphabetic);
                (word.ends_with(':') && !word.ends_with("::")
                    || word.split_once(':').is_some_and(a_type))
                    && self.lookup_local(word).is_none()
                    && self.lookup_frames(word).is_none()
            })
        {
            let written = Self::as_it_is_kept(tight);
            said.why = Unbound::ColonSetTight { written };
            return said;
        }
        let line_to_add = match &said.why {
            Unbound::AModuleHasIt { add, .. }
            | Unbound::TheAxiomModuleHasIt { add }
            | Unbound::ANativeModuleHasIt { add, .. }
            | Unbound::NamePartOfAnOperatorNotBrought { add, .. } => Some(add),
            _ => None,
        };
        // (No line can bring a name that the file declares, or that a child module of it has, so the advice to add one gives way, and the line goes with it. It is met under a glob: the
        // module has the name, and the declaration further down covers the glob's row.)
        if let Some(line) = line_to_add {
            let instead = match self.declared_below(text, at) {
                Some(line) => Some(Unbound::DeclaredFurtherDown { line: line as u64 }),
                None => {
                    let is_a_childs = |c: &Unmarked<'_>| takes_the_name(text, c);
                    let a_child = self.declared_children().any(|c| is_a_childs(&c))
                        || self.given_children.iter().any(is_a_childs);
