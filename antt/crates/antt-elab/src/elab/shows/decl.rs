













                        .collect(),
                        .flat_map(|d| d.cons.iter().filter(|c| c.sort == around.sort))
                        .map(|c| self.named_bare_of(&c.name))
                    constructors: (data.into_iter())
                    named: named(data.map(|d| &*d.sorts[around.sort as usize].name)),
                    named: named(self.def_read(d).map(|def| &**def.name)),
                    NoSignature::NotAFieldsForm { declared, written },
                    op: Head::Local(_), ..
                    self.span(head),
                );
                ..
                _,
                around,
                Around::Data {
                Around::Definition {
                declared,
                let data = self.data_read(around.data);
                named: named(self.record_read(r).map(|record| &*record.name)),
                op: Head::Global(g, _) | Head::FromOutside(g),
                out.push((b.name).and_then(|tok| ImplicitBinder::of(b.kind, self.text(tok))));
                return ElabError::of(
                Tm::Head(Head::Local(_))
                written,
                | Tm::OpApp {
                }
                }
                },
            (
            (_, Some(super::KernelRef::Def(d) | super::KernelRef::Sealed(d))) => {
            (_, Some(super::KernelRef::Record(r))) => Around::Record {
            (_, Some(super::KernelRef::Sort(around))) => {
            (Tm::Ext(..), _) => Around::ExtensionType,
            (Tm::OpApp { .. }, Some(name)) => self.named_in(cx, name),
            (Tm::Sub(..), _) => Around::Subtype,
            (Tm::Times(_), _) => Around::Pair,
            ) => Around::Variable,
            **found,
            // (of a row that waits the kernel has nothing yet; the look at it was a miss, so the run in hand counts for nothing: `Table::get`)
            // inside, and it is the text that is at fault.
            // Nothing that a type can be headed by: a tuple, a constructor, a λ, a `let`, a hole, a projection, a name that was not admitted. There is no type for the sort to stand
            // these Π nodes, and only these, may carry implicit binders
            _ => None,
            _ => self.named_as_written(head, kernel_name),
            _ => {
            ast: std::mem::replace(&mut self.ast, ast),
            crate::matter::nested_recursion::Declared,
            crate::matter::Quoted,
            Finding::InsideAnotherType {
            for b in binders {
            matches!(**found, Arity::InAFace { fields, given, .. } if given == fields)
            None => format!("?ℓ{}", p.0),
            None if p.0 == u32::MAX => "_".to_string(),
            NoSignature::LambdaInAFace | NoSignature::DefinitionInAFace { .. }
            R::Con(c) => (self.data_read(c.data)).map(|d| &*d.cons[c.con as usize].name),
            R::Def(d) | R::Sealed(d) | R::Field(d) => self.def_read(d).map(|def| &**def.name),
            R::Record(r) => self.record_read(r).map(|record| &*record.name),
            R::Set | R::Tactic(_) | R::Unadmitted | R::Waiting(_) => None,
            R::Sort(s) => (self.data_read(s.data)).map(|d| &*d.sorts[s.sort as usize].name),
            said,
            self.anon()
            self.arenas.push(ast);
            self.name(tok)
            self.signature_pis.insert(self.node_key(ty));
            self.span(head),
            Some(n) => n.to_string(),
            Tm::Head(Head::Global(g, _) | Head::FromOutside(g))
            ty = *cod;
            | Tm::OpApp {
            }
            }
            }
            }
            } => Some(self.seen.row(*g)),
            },
            },
        &self,
        (declared, written): (
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        (whole.and_then(|it| self.free_way(None, it))).unwrap_or(row.name)
        )
        ),
        ),
        // has no one text: it is named as a term printed here would name it, by its kernel name.
        // The head as the author wrote it, `L` after `use A.{List as L}`: the name that it was declared by may not be in scope here, or may be another's. An operator applied
        _ => false,
        Around {
        cx: &Cx,
        ElabError::of(
        head: TmRef,
        if !self.arenas.iter().any(|known| std::ptr::eq(*known, ast)) {
        if self.text(tok) == "_" {
        let added = crate::matter::Added::APathOfPathsIsASquare { declared };
        let around = match (self.ast.get(head), global.map(|row| row.kernel)) {
        let global = match self.ast.get(head) {
        let in_a_block = row.name.contains('.') && !row.name.contains('@');
        let mut out = Vec::new();
        let named = |kernel_name: Option<&str>| match (self.ast.get(head), kernel_name) {
        let names = self.metas.level_names(&self.level_names);
        let row = self.seen.row(g);
        let said = std::mem::replace(&mut self.metas.now.tree, ast.tree());
        let whole = in_a_block.then(|| self.whole_name_of(row.kernel)).flatten();
        let whole = self.whole_name_of(self.seen.row(g).kernel);
        match kernel {
        out
        self.ast = around.ast;
        self.metas.now.tree = around.said;
        self.named_bare(self.name_of_the_row(g), whole)
        self.toks.binder_id(tok)
        ShownLevel::as_printed(l.show_with(&|p| match names.get(p.0 as usize) {
        Some(Matter::ConstructorArity(found)) => {
        Some(Matter::NotASignature(found)) => matches!(
        use crate::matter::nested_recursion::{Around, Finding};
        use super::KernelRef as R;
        while let Tm::Pi(binders, cod) = self.ast.get(ty) {
        }
        }
        }
        }
        }
        }
        } else {
        }))
        };
        };
        };
    ) -> ElabError {
    /// Back to what was around: the arena, and what was said to be in hand. The two can differ: between the members of a `mutual` block its task
    /// explicit position.
    /// From now on `ast` is the current arena, and what is made is stamped with its number ([`super::meta::MadeIn`]). The one way into an arena.
    /// It returns what was around, for [`Self::back_to`].
    /// leading Π-binder, `Some` when it is implicit. `A → B`'s anonymous domain counts as an
    /// says that no arena is in hand.
    /// That name; of an item of a named block, as a term shows it here.
    /// The admitted item `g` as a datum of a message, named by its row's own name, as the sentences on a `data` declaration print it.
    /// The id of the binder whose name is the token `tok`.
    /// The implicit structure of a declared type's leading telescope (spec §4.11): one entry per
    /// The level `l` as a datum of a message, as this declaration writes it.
    /// The refusal of a nested recursion, where no sort stands to the left of an arrow.
    /// The whole name of the item that `kernel` stands for, as the kernel has it; none of what stands for nothing there. (It lists an interface read of the item's declaration.)
    ast: &'a crate::ast::Ast,
    if a_path {
    let a_path = match refusal.message.matter() {
    pub fn skeleton(&mut self, mut ty: TmRef) -> Vec<Option<ImplicitBinder>> {
    pub(crate) fn back_to(&mut self, around: Around<'a>) {
    pub(crate) fn binder_id(&self, tok: TokIx) -> crate::ast::BinderId {
    pub(crate) fn in_arena(&mut self, ast: &'a crate::ast::Ast) -> Around<'a> {
    pub(crate) fn whole_name_of(&self, kernel: super::KernelRef) -> Option<&'a str> {
    pub(super) fn binder_name(&self, tok: TokIx) -> Name {
    pub(super) fn inside_another_type(
    pub(super) fn level_as_written(&self, l: &antt_terms::level::Level) -> ShownLevel {
    pub(super) fn name_of_the_row(&self, g: crate::ast::GlobalId) -> &'a str {
    pub(super) fn named_by_its_row(&self, g: crate::ast::GlobalId) -> NamedItem {
    refusal
    said: u32,
    use crate::matter::Matter;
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
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Words on declarations (spec §4.9).
/// Adds the advice on squares if what is refused, a side of `x ≡ y` in a constructor's type, may be a path.
/// The arena that an elaborator was in, and the number that it said was in hand ([`Elab::in_arena`]).
/// The data of the refusals of a `data` declaration, and the refusals that several places share.
impl<'a> Elab<'a> {
impl<'a> Elab<'a> {
impl<'a> Elab<'a> {
pub(crate) struct Around<'a> {
pub(super) fn perhaps_a_square(mut refusal: ElabError, declared: NamedItem) -> ElabError {
use antt_terms::syntax::Name;
use crate::ast::{Head, ImplicitBinder, Tm, TmRef};
use crate::matter::constructor_arity::Finding as Arity;
use crate::matter::not_a_signature::Finding as NoSignature;
use crate::matter::{NamedItem, ShownLevel};
use crate::token::TokIx;
use super::error::ElabError;
use super::{Cx, Elab};
}
}
}
}
}
