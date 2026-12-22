
































                        built,
                        module,
                        rest,
                    at,
                    at,
                    body,
                    body: child,
                    body: child,
                    Cases {
                    codomain,
                    con,
                    group,
                    let unnamed = self.bind("_", at)?;
                    None => return Ok(node),
                    None => return refuse(format!("`{spelling}` isn't bound")),
                    pat,
                    pat: LetBind::Arguments(given.variable),
                    pats,
                    self.bind(binder, at)?
                    self.enter(group, child, at)?
                    self.scope.locals.pop();
                    self.scope.locals.push((name, var));
                    Some((_, var)) => Step::Built(group.local(*var, at)),
                    Some(parent) => self.resume(group, parent, node, at)?,
                    Step::Is(term.second_child())
                    ty: None,
                    ty: None,
                    unnamed
                    value,
                    value: given.value,
                    waiting.push(parent);
                    Waiting::Codomain(Bind::Named { name, kind, ty }, outer),
                    },
                !self.large_uses.contains(it) || it.path.last().is_some_and(is_named)
                )
                )?
                _ => Step::Is(first),
                body = group.let_below_implicits(binding, given.at);
                built.push((field, child));
                built.push((var, child));
                cases.built.push(Case {
                first,
                first,
                first,
                first,
                if is_telescope {
                let (built, rest) = (Vec::new(), term.fields(fields));
                let (logic, own) = (self.logic(), self.logic() + 1);
                let binding = Let {
                let both = group.level_max(Level::param(own), Level::param(logic), at);
                let field = self.names.given(&name(field, at)?, HOST, at)?;
                let level = group.level_plus(both, 1, at);
                let level = group.level_plus(Level::param(self.logic()), u64::from(*steps), at);
                let level = self.level(group, level, at)?;
                let name = if binder.is_empty() && matches!(kind, BinderKind::Instance) {
                let outer = self.scope.locals.len().saturating_sub(built.len());
                let outer = self.scope.locals.len();
                let tactic = self.tactic(tactic, at)?;
                let ty = child;
                let wanted = name(spelling, at)?;
                let whole = Let {
                list.push(child);
                match self.scope.locals.iter().rfind(|(name, _)| *name == wanted) {
                None => return refuse(format!("variable {index} isn't bound")),
                None => return refuse(format!("variable {level} isn't bound")),
                return refuse("a declaration is inside a term".to_string());
                self.call(group, tactic, list, rest, at)?
                self.call(group, tactic, Vec::new(), term.fields(fields), at)?
                self.next_case(
                self.next_case(group, cases, at)?
                self.record(group, built, rest, at)?
                self.record_type(group, built, rest, is_telescope, at)?
                self.record_type(group, Vec::new(), term.fields(fields), false, at)?
                self.record_type(group, Vec::new(), term.fields(fields), true, at)?
                self.scope.locals.pop();
                self.scope.locals.pop();
                self.scope.locals.truncate(outer);
                self.scope.locals.truncate(outer);
                self.scope.locals.truncate(outer);
                Some((_, var)) => Step::Built(group.local(*var, at)),
                Some((_, var)) => Step::Built(group.local(*var, at)),
                Step::Built(group.app(function, Argument::Explicit(child), at))
                Step::Built(group.lam(vec![LamBind::Name(var)], child, at))
                Step::Built(group.let_(whole, at))
                Step::Built(group.pi(vec![bind], child, at))
                Step::Built(group.proj(child, field, at))
                Step::Built(group.universe(level, at))
                Step::Built(group.universe(level, at))
                Step::Built(group.universe(level, at))
                Step::Built(node) => match waiting.pop() {
                Step::Built(self.global_at(group, node, (module, item), None, at)?)
                Step::Built(self.global_at(group, node, (module, item), Some(written), at)?)
                Step::Is(other) => self.enter(group, other, at)?,
                Step::Needs(
                Step::Needs(parent, child) => {
                Step::Needs(Waiting::LambdaBody(self.bind(binder, at)?), first)
                Step::Needs(Waiting::LetBody(pat(self.bind(binder, at)?), child), body)
                Term::Global(module, item) if self.find(module, item, at).is_err() => {
                Waiting::Domain(binder, BinderKind::Explicit, term.second_child()),
                Waiting::Domain(binder, BinderKind::Instance, term.second_child()),
                Waiting::LetValue("_", LetBind::Instance, term.second_child()),
                Waiting::LetValue(binder, LetBind::Name, term.second_child()),
                }
                }
                }
                }
                } else {
                });
                },
                };
                };
                };
            ),
            ),
            ),
            ),
            .filling
            .locals
            .retain(|(name, _)| name.canonical() != UNNAMED);
            .stretch(self.snippets.partition_point(|other| *other < snippet));
            body,
            for given in all_given.into_iter().rev() {
            has_set: besides.set.is_some(),
            id,
            if is_telescope {
            let is_named = |name: &Name| snippet.text.contains(name.canonical());
            let is_needed = |it: &GuestUse| {
            let key = (snippet.location_id, item.spelling.clone());
            let message = "a `$name` would match anything in a pattern; compare with it instead";
            let message = "a name with `r#` can't be in a clause yet; rename it";
            let message = format!("`{name}` begins a library's path, so rename this variable");
            let mut body = self.read(group, snippet)?;
            let spelling = name(&parameter.name, at)?;
            let spelling = name(&snippet.level, at)?;
            list = vec![group.tuple(list, at)];
            name,
            Ok(all_given)
            Ok(body)
            return Err(misused(name, at));
            return Err(Refusal::new(at, message));
            return Err(Refusal::new(at, message));
            return Err(Refusal::new(at, message));
            return Ok(Step::Built(call));
            return Ok(Step::Built(group.elim(None, Vec::new(), cases.built, at)));
            return Ok(Step::Built(group.record_lit(built, at)));
            return Ok(Step::Built(group.record_type(built, at)));
            return Ok(Step::Needs(Waiting::Listed(tactic, list, rest), term));
            self.bring_in(snippet.location_id, &lines)?;
            self.module.withheld.contains(&key)
            self.scope.levels.push((spelling, index as u32));
            self.scope.levels.push((spelling, self.logic()));
            self.scope.uses.retain(is_needed);
            shapes,
            step = match step {
            Term::Apply(..) => Step::Needs(Waiting::Function(term.second_child()), first),
            Term::Cases(module, fields) => {
            Term::Data(_) | Term::Declared(_) | Term::Opened(_) => {
            Term::Global(module, item) => {
            Term::GlobalAt(module, item, Levels(written)) => {
            Term::Innermost(index) => match self.scope.locals.iter().nth_back(*index) {
            Term::InstancePi(binder, ..) => Step::Needs(
            Term::Lambda(binder, _) => {
            Term::Let(binder, ..) => Step::Needs(
            Term::LetInstance(..) => Step::Needs(
            Term::LevelNumber(level) => Step::Built(self.level_number(group, level, at)?),
            Term::Local(level) => match self.scope.locals.get(*level) {
            Term::Missing => return refuse("a compiler bug left this term incomplete".to_string()),
            Term::Number(number) => Step::Built(group.numeral_of(*number, at)),
            Term::OrElse(..) => match first.head().node() {
            Term::OwnUniverse => Step::Built(group.universe(Level::param(self.logic() + 1), at)),
            Term::Pair(..) => Step::Needs(Waiting::First(term.second_child()), first),
            Term::Pi(binder, ..) => Step::Needs(
            Term::Project(_, field) => Step::Needs(Waiting::Projected(field), first),
            Term::Record(fields) => self.record(group, Vec::new(), term.fields(fields), at)?,
            Term::RecordType(fields) => {
            Term::Snippet(snippet) => Step::Built(self.snippet(group, snippet)?),
            Term::Tactic(tactic, fields) => {
            Term::Telescope(fields) => {
            Term::Universe(level) => Step::Built(group.universe(Level::num(*level), at)),
            Term::UniverseAboveBothLevels => {
            Term::UniverseAboveLevel(steps) => {
            Term::UniverseAt(level) => {
            Term::UniverseOfBody => Step::Built(group.universe(Level::blank(), at)),
            Term::Variable(spelling) => {
            Waiting::Argument(function) => {
            Waiting::CaseBody(cases, con, pats, outer),
            Waiting::CaseBody(mut cases, con, pats, outer) => {
            Waiting::Codomain(bind, outer) => {
            Waiting::Domain(binder, kind, codomain) => {
            Waiting::FieldType(mut built, name, var, rest, is_telescope) => {
            Waiting::FieldValue(mut built, field, rest) => {
            Waiting::First(second) => Step::Needs(Waiting::Second(child), second),
            Waiting::Function(argument) => Step::Needs(Waiting::Argument(child), argument),
            Waiting::LambdaBody(var) => {
            Waiting::LetBody(pat, value) => {
            Waiting::LetValue(binder, pat, body) => {
            Waiting::Listed(tactic, mut list, rest) => {
            Waiting::Projected(field) => {
            Waiting::Second(first) => Step::Built(group.tuple(vec![first, child], at)),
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
            },
            },
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        ))
        // A macro's `$name` reads as its value, even in a pattern.
        // For each snippet, antt lists every item of each module in scope. So leave out a large generated
        // module that the text doesn't name. Text with cases keeps them all, since antt searches them for
        // The checks of a clause's words would read it as two.
        // what a pattern's variable may have been meant to be.
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        built: Vec<(NameRef<'t>, Node)>,
        built: Vec<(Var<'t>, Node)>,
        child: Node,
        else {
        for (index, parameter) in self.signature.further.iter().enumerate() {
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        if !snippet.level.is_empty() && !self.signature.has_no_level {
        if !snippet.text.contains('↦') {
        if !tactic.has_set {
        if let Some((_, term)) = rest.next() {
        if let Some(name) = self.variable_like_a_library(&unescaped(&snippet.text)) {
        if list.len() > 1 {
        if node.is_ok() && has_dollar_pattern(snippet, self.filling.stack()) {
        if snippet.text.contains("r#") {
        is_telescope: bool,
        let (arithmetic, _) = self.find(&arithmetic_module(), "arith", at)?;
        let (id, _) = self.find(&tactics_module(), name, at)?;
        let (node, first) = (term.node(), term.first_child());
        let (opened, used) = (self.scope.globals.len(), self.scope.uses.clone());
        let (outer, (binders, body)) = (self.scope.locals.len(), term.without_lambdas());
        let all = self.scope.locals.clone();
        let applied = self.apply_imports(group, snippet);
        let at = self.names.place(Handle(snippet.location_id));
        let at = self.names.place(Handle(snippet.location_id));
        let call = group.tactic(tactic.id, shape, at, list, at);
        let con = PatHead::Con(self.find(cases.module, constructor, at)?.1);
        let field = self.names.given(&name(field, at)?, HOST, at)?;
        let imported = applied.and_then(|(lines, all_given)| {
        let is_withheld = |item: &mut Import| {
        let mut step = self.enter(group, term, at)?;
        let mut waiting = Vec::new();
        let name = name(field, at)?;
        let node = imported.and_then(|all_given| {
        let node = self.filling.term(&mut self.names, group, text, &self.scope);
        let pats = self.patterns(&binders, at)?;
        let places = Vec::from_iter(list.iter().map(|_| Place::List));
        let refuse = |message| Err(Refusal::new(at, message));
        let shape = shape_with(tactic.shapes, &places).ok_or_else(|| misused(tactic.name, at))?;
        let Some(&GlobalKind::Tactic(shapes, besides)) = self.filling.global(id).map(|it| &it.kind)
        let Some((constructor, term)) = cases.rest.next() else {
        let Some((field, ty)) = rest.next() else {
        let Some((field, value)) = rest.next() else {
        let text = self
        let var = Var::given(&mut self.names, &name, HOST, at)?;
        let waiting = Waiting::FieldType(built, name, var, rest, is_telescope);
        let withheld = Vec::from_iter(self.scope.globals.extract_if(.., is_withheld));
        loop {
        mut cases: Cases<'a, 't>,
        mut list: Vec<Node>,
        mut rest: Named<'a>,
        mut rest: Named<'a>,
        mut rest: Named<'a>,
        node
        node
        Ok(match node {
        Ok(match parent {
        Ok(Step::Built(group.with_its_own_set(call, arithmetic, at)))
        Ok(Step::Needs(
        Ok(Step::Needs(waiting, ty))
        Ok(Step::Needs(Waiting::FieldValue(built, field, rest), value))
        Ok(Tactic {
        parent: Waiting<'a, 't>,
        self.scope
        self.scope.globals.extend(withheld);
        self.scope.globals.truncate(opened);
        self.scope.instances.clear();
        self.scope.levels.clear();
        self.scope.locals = all;
        self.scope.uses = used;
        tactic: Tactic<'a>,
        term: Subterm<'_>,
        term: Subterm<'a>,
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
        })
        })
        })
        });
        });
        };
        };
        };
        };
        };
    ) -> Result<Node, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    ) -> Result<Step<'a, 't>, Refusal> {
    /// After a refusal the scope is stale, until the next group.
    /// Goes on with a term, now that the child it waited for is built.
    /// In a telescope, the fields that are built are the innermost variables.
    /// Reads an author's text in the present scope.
    /// The last part says whether it is a telescope.
    /// The term stands for another.
    /// Whether it builds its proofs from a set of lemmas.
    /// With its constructor, its patterns, and the number of variables in scope outside it.
    /// With the number of variables in scope outside the Π.
    Argument(Node),
    Built(Node),
    built: Vec<Case<'t>>,
    CaseBody(Cases<'a, 't>, PatHead<'t>, Vec<ArgPat<'t>>, usize),
    Codomain(Bind<'t>, usize),
    Domain(&'a str, BinderKind, Subterm<'a>),
    FieldType(Vec<(Var<'t>, Node)>, Name, Var<'t>, Named<'a>, bool),
    FieldValue(Vec<(NameRef<'t>, Node)>, NameRef<'t>, Named<'a>),
    First(Subterm<'a>),
    fn call<'a>(
    fn enter<'a>(
    fn next_case<'a>(
    fn record<'a>(
    fn record_type<'a>(
    fn resume<'a>(
    fn snippet(&mut self, group: &mut Group<'t>, snippet: &Snippet) -> Result<Node, Refusal> {
    fn tactic<'a>(&mut self, name: &'a str, at: Span) -> Result<Tactic<'a>, Refusal> {
    Function(Subterm<'a>),
    has_set: bool,
    id: GlobalId,
    Is(Subterm<'a>),
    LambdaBody(Var<'t>),
    LetBody(LetBind<'t>, Node),
    LetValue(&'a str, fn(Var<'t>) -> LetBind<'t>, Subterm<'a>),
    Listed(Tactic<'a>, Vec<Node>, Named<'a>),
    module: &'a Path,
    name: &'a str,
    Needs(Waiting<'a, 't>, Subterm<'a>),
    Projected(&'a str),
    pub(super) fn read(&mut self, group: &mut Group<'t>, snippet: &Snippet) -> Result<Node, Refusal> {
    pub(super) fn term(
    Refusal::new(at, format!("`{tactic}` isn't a tactic that takes that"))
    rest: Named<'a>,
    Second(Node),
    shapes: &'static [Shape],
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Replays one term.
/// A term that waits for the child that the variant names. It holds the earlier children as nodes
/// and the later ones as terms.
/// What comes next in building a term.
enum Step<'a, 't> {
enum Waiting<'a, 't> {
fn misused(tactic: &str, at: Span) -> Refusal {
impl<'t> Replay<'_, '_, '_, 't> {
struct Cases<'a, 't> {
struct Tactic<'a> {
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
use super::name;
use super::Replay;
use super::UNNAMED;
}
}
}
}
}
}
