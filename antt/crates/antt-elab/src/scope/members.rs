// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The members of a type, of a definition or of a module, behind a dot.

use super::*;
use antt_text::names::bare;

/// The derived definition that `word` names behind any data type's name.
pub(super) fn derived_for_all(word: &str) -> Option<crate::ast::Derived> {
    match word {
        "NoConfusion" => Some(crate::ast::Derived::NoConfusion),
        "no_confusion" => Some(crate::ast::Derived::NoConfusionFn),
        "diag" => Some(crate::ast::Derived::Diag),
        "Below" => Some(crate::ast::Derived::BelowTy),
        "below" => Some(crate::ast::Derived::Below),
        "rec_below" => Some(crate::ast::Derived::RecBelow),
        "set_by_fields" => Some(crate::ast::Derived::IsSet),
        "discrete_by_fields" => Some(crate::ast::Derived::Discrete),
        _ => None,
    }
}

/// Of `ap_c` and `tail_c_d`: `c`, which may itself hold a `_`, and `d`, in canonical decimal only (`+0` and `00` are not spellings of it).
pub(super) fn derived_for_one(word: &str) -> Option<(&str, Option<u32>)> {
    let tail = || {
        let (c, d) = word.strip_prefix("tail_")?.rsplit_once('_')?;
        Some((
            c,
            Some(d.parse::<u32>().ok().filter(|n| n.to_string() == d)?),
        ))
    };
    (word.strip_prefix("ap_").map(|c| (c, None))).or_else(tail)
}

impl<'a, 't> Scoper<'a, 't> {
    /// For the words of a refusal at a place that reads no member (after `unfolding` and `unfold`, the value of an `open`). If what stands
    /// before the last dot of `name` names a record or a data type here: what that is ([`OwnerBehind`]), and
    /// what `name` is of it. `None` under a variable spelled like the first segment: in a term a member behind it is refused there too.
    pub(super) fn member_behind<'n>(&self, name: Dotted<'n>) -> Option<(OwnerBehind<'n>, Behind)> {
        use crate::matter::scope::OwnerKind;
        let (m, f) = name.names.rsplit_once('.')?;
        if !name.rooted && self.lookup_local(name.names.split('.').next()?).is_some() {
            return None;
        }
        let head = match self.path_begins(name) {
            Begins::Modules(exports, rest) => {
                match self.asked.named(&exports, rest.rsplit_once('.')?.0)[..] {
                    [row] => row.global,
                    _ => return None,
                }
            }
            // (behind the whole path of the file's own module)
            Begins::Own(rest) => match self.frames.of_the_module(rest.rsplit_once('.')?.0)? {
                (_, Visible::Global(g)) => *g,
                _ => return None,
            },
            _ if name.rooted => return None,
            _ => match self.lookup_frames(m) {
                Some(Visible::Global(g)) => g,
                _ => return None,
            },
        };
        let looks = self.globals.looks();
        let generated = |found: bool| {
            if found {
                Behind::Generated
            } else {
                Behind::Nothing
            }
        };
        let (kind, what) = match self.globals.get(head).kind {
            GlobalKind::Record => (
                OwnerKind::Record,
                generated(looks.field_of(head, f).is_some()),
            ),
            GlobalKind::Sort if self.derived_named(head, f).is_some() => {
                (OwnerKind::DataType, Behind::DerivedName)
            }
            GlobalKind::Sort if looks.con_of(head, f).is_some() => {
                (OwnerKind::DataType, Behind::Constructor)
            }
            GlobalKind::Sort => (OwnerKind::DataType, Behind::Nothing),
            _ => return None,
        };
        let written = Dotted { names: m, ..name };
        let owner = OwnerBehind {
            kind,
            item: head,
            written,
        };
        Some((owner, what))
    }

    /// What the dotted `name` is told after `unfolding` or `unfold` (`after`) if it is written like a member ([`Self::member_behind`]).
    #[cold]
    #[inline(never)]
    pub(super) fn member_is_not_unfolded(
        &self,
        name: Dotted<'_>,
        after: crate::matter::scope::UnfoldWord,
    ) -> Option<crate::message::Message> {
        use crate::matter::scope::{Finding, WrittenLikeAMember};
        let (of, what) = self.member_behind(name)?;
        let finding = Finding::NamedToUnfoldIsWrittenLikeAMember {
            name: Self::dotted_name(name),
            after,
            of: Box::new(self.owner(&of)),
            it_is: match what {
                Behind::Constructor => WrittenLikeAMember::AConstructor,
                Behind::Generated => WrittenLikeAMember::Generated,
                Behind::DerivedName => WrittenLikeAMember::ADerivedName,
                Behind::Nothing => WrittenLikeAMember::NoMember,
            },
        };
        Some(ScopeError::of(Span::default(), finding).message)
    }

    /// The message of the dotted `name` after `unfolding` or `unfold` (`after`), which leads into a module that has no definition under it.
    #[cold]
    #[inline(never)]
    pub(super) fn is_no_definition_of_its_module(
        name: Dotted<'_>,
        after: crate::matter::scope::UnfoldWord,
    ) -> crate::message::Message {
        let finding = crate::matter::scope::Finding::NamedToUnfoldIsNoDefinitionOfItsModule {
            name: Self::dotted_name(name),
            after,
        };
        ScopeError::of(Span::default(), finding).message
    }

    /// Refuses, at `at`, the field `field` of the record written `record` if this text cannot name it: the field is not
    /// marked `pub`, and this module is neither the record's nor below it. (A record's module is known by what the
    /// session says of its file, [`Self::with_homes`], or else by a line of this file that names the module. Where neither
    /// tells, the field is refused.)
    pub(super) fn field_refused(
        &self,
        field: GlobalId,
        record: impl std::fmt::Display,
        at: Span,
    ) -> SResult<()> {
        let (e, file) = (self.globals.get(field), self.globals.file_of(field));
        let GlobalKind::Field {
            public: false,
            record: of,
            ..
        } = e.kind
        else {
            return Ok(());
        };
        if file == self.file {
            return Ok(());
        }
        let home = self.module_of_the_file(file);
        let below = matches!(
            (home, self.module_name.as_deref()),
            (Some(home), Some(here)) if ModuleExports::seen_whole_from(home, here)
        );
        if below {
            return Ok(());
        }
        let f = crate::names::label(e.name);
        self.finds_cold(at, |s| crate::matter::scope::Finding::PrivateField {
            field: s.item(field, f.to_string()),
            record: Box::new(s.item(of, record.to_string())),
            module: home.map(|home| Box::new(s.module_by_its_name(home))),
        })
    }

    /// Whether `of`, another module's item, has a member `name`: a record's field, whether or not this file may name it; a data type's constructor, or a
    /// definition that antt has derived for the type. It is asked where a module shares the item's spelling:
    /// a member covers the module's name, and what the item does not have covers nothing.
    pub(super) fn has_member(&self, of: GlobalId, name: &str) -> bool {
        let looks = self.globals.looks();
        match looks.get(of).kind {
            GlobalKind::Record => self.fields_or_constructors(of).contains(name),
            GlobalKind::Sort => {
                self.fields_or_constructors(of).contains(name)
                    || (self.derived_named(of, name)).is_some_and(|which| {
                        looks.file_of(of) == self.file || looks.has_derived(of, which)
                    })
            }
            _ => false,
        }
    }

    /// The names of the fields of the record `of`, or of the constructors of the data type `of`. They are gathered once: to find one takes a walk of the
    /// session's table, and `List.map` is asked for as often as it is written. Each call leaves the same marks: `of` and its members.
    pub(super) fn fields_or_constructors(&self, of: GlobalId) -> Arc<TextSet<String>> {
        let looks = self.globals.looks();
        if let Some((rows, names)) = self.members_known.borrow().get(&of) {
            looks.again(of, rows);
            return Arc::clone(names);
        }
        let rows = match looks.get(of).kind {
            GlobalKind::Record => looks.fields_of(of),
            _ => looks.cons_of(of),
        };
        let names: TextSet<String> =
            (rows.iter().map(|g| bare(looks.get(*g).name).to_string())).collect();
        let names = Arc::new(names);
        (self.members_known.borrow_mut()).insert(of, (rows, Arc::clone(&names)));
        names
    }

    /// Whether `item` has a member that is spelled like `row`, a row of the table of a module that shares the item's spelling, and is another thing than what the
    /// row denotes: then `Q.x` is the member, and the module's `x` is covered. A data type's constructor under its own name is one thing by
    /// both roads. Under the name of another constructor of the type, `pub use c.D.{T.a as b}`, it is covered like anything else.
    pub(super) fn covers(&self, item: GlobalId, row: &Import) -> bool {
        let looks = self.globals.looks();
        let name = row.spelling.as_str();
        match looks.get(item).kind {
            GlobalKind::Record => {
                self.fields_or_constructors(item).contains(name)
                    && looks.field_of(item, name) != Some(row.global)
            }
            GlobalKind::Sort => {
                (self.derived_named(item, name)).is_some_and(|which| {
                    looks.file_of(item) == self.file || looks.has_derived(item, which)
                }) || (self.fields_or_constructors(item).contains(name)
                    && looks.con_of(item, name) != Some(row.global))
            }
            _ => false,
        }
    }

    /// The names of the module whose table is `table` that a member of `item` covers where the two share a spelling ([`Self::covers`]), sorted. Of a data type or a
    /// record the table is asked for each member's name, and for nothing else: the type's own row says which members it has. A definition has none.
    pub(super) fn covered_by(&self, item: GlobalId, table: &ModuleExports) -> Vec<String> {
        let looks = self.globals.looks();
        let mut members: Vec<String> = match looks.get(item).kind {
            GlobalKind::Def | GlobalKind::Bundle => Vec::new(),
            _ => (self.fields_or_constructors(item).sorted().cloned()).collect(),
        };
        for which in looks.all_derived(item) {
            let constructors = self.fields_or_constructors(item);
            let name_of = |c| bare(looks.get(c).name).to_string();
            members.push(which.written(name_of, |name| constructors.contains(name)));
        }
        members.sort();
        members.dedup();
        members.retain(|name| {
            (self.asked.named(table, name).iter()).any(|row| self.covers(item, row))
        });
        members
    }

    /// Which derived definition `f` names behind the name of the data sort `head` (§6.7), going by the name alone: whether the type has it is another
    /// question ([`Looks::has_derived`]), which can be asked only of another module's type. None is named like a constructor of the type ([`crate::names::given_way`]).
    pub(super) fn derived_named(
        &self,
        head: GlobalId,
        written: &str,
    ) -> Option<crate::ast::Derived> {
        let con_named = |c: &str| self.globals.looks().con_of(head, c);
        let f = &*crate::names::before_it_gave_way(written);
        let which = derived_for_all(f).or_else(|| match derived_for_one(f)? {
            (c, None) => con_named(c).map(crate::ast::Derived::Ap),
            (c, Some(n)) => con_named(c).map(|g| crate::ast::Derived::Tail(g, n)),
        });
        which.filter(|_| crate::names::given_way(f, |c| con_named(c).is_some()) == written)
    }

    /// `R.f` for a record `R` (its projection function `f`)
    /// or `Y.d` for a data sort `Y` (a definition derived for it, §6.7:
    /// `Y.NoConfusion`, `Y.no_confusion`, `Y.diag`, `Y.ap_c`, `Y.tail_c_d`, `Y.Below`, `Y.below`,
    /// `Y.rec_below`, `Y.set_by_fields`, `Y.discrete_by_fields`; or its constructor `d`) —
    /// `head` being the record or sort, however it was reached (this file, an import, a module
    /// path). `from_outside`: it was reached by the whole path of the file's own module, and a `module _` block that is still open declares it, so a
    /// projection function or a derived definition is meant as other modules see it. `m` and `name` are for messages.
    pub(super) fn dotted_member(
        &mut self,
        (head, from_outside, passes): (GlobalId, bool, Passes),
        m: &str,
        f: &str,
        span: Span,
        name: Dotted<'_>,
    ) -> SResult<Node> {
        use crate::matter::scope::OwnerOfMembers;
        let no_such = |this: &Self, of_is| {
            this.finds_cold(span, |s| crate::matter::scope::Finding::NoSuchMember {
                written: Self::dotted_name(name),
                of: Box::new(s.item(head, crate::names::shown(m).into_owned())),
                of_is,
                member: Box::new(Self::name_spelling(f)),
            })
            .map_err(|mut refusal: ScopeError| {
                if this.is_bare_in_its_block(m, f) {
                    let (m, f) = (crate::names::shown(m), crate::names::shown(f));
                    (refusal.message).append(format!(
                        " — here `{m}` is the type; for the `{f}` of the block write `{f}`"
                    ));
                }
                refusal
            })
        };
        match self.globals.get(head).kind {
            GlobalKind::Record => match self.globals.looks().field_of(head, f) {
                Some(g) => {
                    self.field_refused(g, crate::names::shown(&m), span)?;
                    let s = self.globals.for_the_editor(g);
                    self.record(span, s, ResKind::Field);
                    Ok(match from_outside {
                        true => self.group_mut().global_from_outside(g, span),
                        false => {
                            let passes = self.all_given(passes, (name.names, span))?;
                            self.group_mut().global_at(g, passes, span)
                        }
                    })
                }
                None => no_such(self, OwnerOfMembers::Record),
            },
            GlobalKind::Sort => {
                let con = || self.globals.looks().con_of(head, f);
                match self.derived_named(head, f).ok_or_else(con) {
                    Ok(which) => {
                        let s = self.globals.for_the_editor(head);
                        self.record(span, s, ResKind::Def);
                        let met = (from_outside, self.all_given(passes, (name.names, span))?);
                        Ok(self.group_mut().derived_at(head, which, met, span))
                    }
                    Err(Some(c)) => {
                        let s = self.globals.for_the_editor(c);
                        self.record(span, s, ResKind::Con);
                        Ok((self.group_mut()).constructor_written(vec![c], from_outside, span))
                    }
                    Err(None) => {
                        let of_is = self.a_data_type_that_lacks(head, f);
                        no_such(self, of_is)
                    }
                }
            }
            GlobalKind::Def => no_such(self, OwnerOfMembers::Definition),
            _ => no_such(self, OwnerOfMembers::SomethingElse),
        }
    }

    /// The item that the file's own module has declared so far under `head`, the first name behind the module's whole path in `name`, whatever nearer name is
    /// spelled like it; and whether a `module _` block that is still open declares it ([`Frames::of_the_module`]). Or why there is none.
    pub(super) fn own_item(
        &self,
        head: &str,
        span: Span,
        name: Dotted<'_>,
    ) -> SResult<(bool, Visible)> {
        if let Some((in_an_open_block, found)) = self.frames.of_the_module(head) {
            return Ok((in_an_open_block, found.clone()));
        }
        use crate::matter::scope::{Finding, NotDeclaredSoFar};
        use fixity::Operators;
        let brought = self.frames.means(head).is_some_and(|it| !it.own)
            || matches!(self.lookup_blocks(head), Some(Visible::Opened(_)));
        let has_the_part = |it: &&str| {
            atoms::atoms(it).next() == Some(head) && self.frames.of_the_module(it).is_some()
        };
        let ops = self.ops_at(usize::MAX);
        let operators = || ops.with_part(head).into_iter().map(|op| ops.name(op));
        let in_the_file = |frame| self.frames.scope_of(frame) == FILE;
        let why = match self.lookup_pending(head) {
