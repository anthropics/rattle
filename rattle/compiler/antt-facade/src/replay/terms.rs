// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replays one term.

use antt_elab::ast::BinderKind;
use antt_elab::ast::GlobalId;
use antt_elab::build::ArgPat;
use antt_elab::build::Argument;
use antt_elab::build::Bind;
use antt_elab::build::Case;
use antt_elab::build::Group;
use antt_elab::build::LamBind;
use antt_elab::build::Let;
use antt_elab::build::LetBind;
use antt_elab::build::Level;
use antt_elab::build::Node;
use antt_elab::build::PatHead;
use antt_elab::build::Var;
use antt_elab::names::Name;
use antt_elab::names::NameRef;
use antt_elab::plugin::Refusal;
use antt_elab::scope::GlobalKind;
use antt_elab::scope::Import;
use antt_elab::session::entry::GuestUse;
use antt_elab::span::Handle;
use antt_elab::span::Span;
use antt_elab::tactic::Place;
use antt_elab::tactic::Shape;
use antt_elab::tactic::shape_with;

use super::Replay;
use super::UNNAMED;
use super::name;
use crate::HOST;
use crate::levels::Levels;
use crate::module::arithmetic_module;
use crate::module::tactics_module;
use crate::outline::unescaped;
use crate::packed::Named;
use crate::packed::Subterm;
use crate::positions::has_dollar_pattern;
use crate::project::Path;
use crate::term::Snippet;
use crate::term::Term;

/// What comes next in building a term.
enum Step<'a, 't> {
    Needs(Waiting<'a, 't>, Subterm<'a>),
    /// The term stands for another.
    Is(Subterm<'a>),
    Built(Node),
}

/// A term that waits for the child that the variant names. It holds the earlier children as nodes
/// and the later ones as terms.
enum Waiting<'a, 't> {
    Function(Subterm<'a>),
    Argument(Node),
    LambdaBody(Var<'t>),
    Domain(&'a str, BinderKind, Subterm<'a>),
    /// With the number of variables in scope outside the Π.
    Codomain(Bind<'t>, usize),
    LetValue(&'a str, fn(Var<'t>) -> LetBind<'t>, Subterm<'a>),
    LetBody(LetBind<'t>, Node),
    /// The last part says whether it is a telescope.
    FieldType(Vec<(Var<'t>, Node)>, Name, Var<'t>, Named<'a>, bool),
    FieldValue(Vec<(NameRef<'t>, Node)>, NameRef<'t>, Named<'a>),
    Projected(&'a str),
    /// With its constructor, its patterns, and the number of variables in scope outside it.
    CaseBody(Cases<'a, 't>, PatHead<'t>, Vec<ArgPat<'t>>, usize),
    Listed(Tactic<'a>, Vec<Node>, Named<'a>),
    First(Subterm<'a>),
    Second(Node),
}

struct Cases<'a, 't> {
    module: &'a Path,
    built: Vec<Case<'t>>,
    rest: Named<'a>,
}

struct Tactic<'a> {
    name: &'a str,
    id: GlobalId,
    shapes: &'static [Shape],
    /// Whether it builds its proofs from a set of lemmas.
    has_set: bool,
}

impl<'t> Replay<'_, '_, '_, 't> {
    /// After a refusal the scope is stale, until the next group.
    pub(super) fn term(
        &mut self,
        group: &mut Group<'t>,
        term: Subterm<'_>,
        at: Span,
    ) -> Result<Node, Refusal> {
        let mut waiting = Vec::new();
        let mut step = self.enter(group, term, at)?;
        loop {
            step = match step {
                Step::Needs(parent, child) => {
                    waiting.push(parent);
                    self.enter(group, child, at)?
                }
                Step::Is(other) => self.enter(group, other, at)?,
                Step::Built(node) => match waiting.pop() {
                    Some(parent) => self.resume(group, parent, node, at)?,
                    None => return Ok(node),
                },
            };
        }
    }

    fn enter<'a>(
        &mut self,
        group: &mut Group<'t>,
        term: Subterm<'a>,
        at: Span,
    ) -> Result<Step<'a, 't>, Refusal> {
        let refuse = |message| Err(Refusal::new(at, message));
        let (node, first) = (term.node(), term.first_child());
        Ok(match node {
            Term::Global(module, item) => {
                Step::Built(self.global_at(group, node, (module, item), None, at)?)
            }
            Term::GlobalAt(module, item, Levels(written)) => {
                Step::Built(self.global_at(group, node, (module, item), Some(written), at)?)
            }
            Term::LevelNumber(level) => Step::Built(self.level_number(group, level, at)?),
            Term::UniverseAt(level) => {
                let level = self.level(group, level, at)?;
                Step::Built(group.universe(level, at))
            }
            Term::Innermost(index) => match self.scope.locals.iter().nth_back(*index) {
                Some((_, var)) => Step::Built(group.local(*var, at)),
                None => return refuse(format!("variable {index} isn't bound")),
            },
            Term::Local(level) => match self.scope.locals.get(*level) {
                Some((_, var)) => Step::Built(group.local(*var, at)),
                None => return refuse(format!("variable {level} isn't bound")),
            },
            Term::Variable(spelling) => {
                let wanted = name(spelling, at)?;
                match self.scope.locals.iter().rfind(|(name, _)| *name == wanted) {
                    Some((_, var)) => Step::Built(group.local(*var, at)),
                    None => return refuse(format!("`{spelling}` isn't bound")),
                }
            }
            Term::Number(number) => Step::Built(group.numeral_of(*number, at)),
            Term::Apply(..) => Step::Needs(Waiting::Function(term.second_child()), first),
            Term::Lambda(binder, _) => {
                Step::Needs(Waiting::LambdaBody(self.bind(binder, at)?), first)
            }
            Term::Pi(binder, ..) => Step::Needs(
                Waiting::Domain(binder, BinderKind::Explicit, term.second_child()),
                first,
            ),
            Term::InstancePi(binder, ..) => Step::Needs(
                Waiting::Domain(binder, BinderKind::Instance, term.second_child()),
                first,
            ),
            Term::Let(binder, ..) => Step::Needs(
                Waiting::LetValue(binder, LetBind::Name, term.second_child()),
                first,
            ),
            Term::LetInstance(..) => Step::Needs(
                Waiting::LetValue("_", LetBind::Instance, term.second_child()),
                first,
            ),
            Term::RecordType(fields) => {
                self.record_type(group, Vec::new(), term.fields(fields), false, at)?
            }
            Term::Telescope(fields) => {
                self.record_type(group, Vec::new(), term.fields(fields), true, at)?
            }
            Term::Record(fields) => self.record(group, Vec::new(), term.fields(fields), at)?,
            Term::Project(_, field) => Step::Needs(Waiting::Projected(field), first),
            Term::Snippet(snippet) => Step::Built(self.snippet(group, snippet)?),
            Term::Tactic(tactic, fields) => {
                let tactic = self.tactic(tactic, at)?;
                self.call(group, tactic, Vec::new(), term.fields(fields), at)?
            }
            Term::Cases(module, fields) => {
                let (built, rest) = (Vec::new(), term.fields(fields));
                self.next_case(
                    group,
                    Cases {
                        module,
                        built,
                        rest,
                    },
                    at,
                )?
            }
            Term::Pair(..) => Step::Needs(Waiting::First(term.second_child()), first),
            Term::OrElse(..) => match first.head().node() {
                Term::Global(module, item) if self.find(module, item, at).is_err() => {
                    Step::Is(term.second_child())
                }
                _ => Step::Is(first),
            },
            Term::Universe(level) => Step::Built(group.universe(Level::num(*level), at)),
            Term::UniverseAboveLevel(steps) => {
                let level = group.level_plus(Level::param(self.logic()), u64::from(*steps), at);
                Step::Built(group.universe(level, at))
            }
            Term::UniverseOfBody => Step::Built(group.universe(Level::blank(), at)),
            Term::OwnUniverse => Step::Built(group.universe(Level::param(self.logic() + 1), at)),
            Term::UniverseAboveBothLevels => {
                let (logic, own) = (self.logic(), self.logic() + 1);
                let both = group.level_max(Level::param(own), Level::param(logic), at);
                let level = group.level_plus(both, 1, at);
                Step::Built(group.universe(level, at))
            }
            Term::Data(_) | Term::Declared(_) | Term::Opened(_) => {
                return refuse("a declaration is inside a term".to_string());
            }
            Term::Missing => return refuse("a compiler bug left this term incomplete".to_string()),
        })
    }

    /// Goes on with a term, now that the child it waited for is built.
    fn resume<'a>(
        &mut self,
        group: &mut Group<'t>,
        parent: Waiting<'a, 't>,
        child: Node,
        at: Span,
    ) -> Result<Step<'a, 't>, Refusal> {
        Ok(match parent {
            Waiting::Function(argument) => Step::Needs(Waiting::Argument(child), argument),
            Waiting::Argument(function) => {
                Step::Built(group.app(function, Argument::Explicit(child), at))
            }
            Waiting::LambdaBody(var) => {
                self.scope.locals.pop();
                Step::Built(group.lam(vec![LamBind::Name(var)], child, at))
            }
            Waiting::Domain(binder, kind, codomain) => {
                let outer = self.scope.locals.len();
                let name = if binder.is_empty() && matches!(kind, BinderKind::Instance) {
                    let unnamed = self.bind("_", at)?;
                    self.scope.locals.pop();
                    unnamed
                } else {
                    self.bind(binder, at)?
                };
