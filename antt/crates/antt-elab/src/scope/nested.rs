












                    &b.ast,
                    &b.fixities,
                    &b.levels,
                    &b.modules,
                    &b.opened,
                    &b.private,
                    &b.sealing,
                "Ruleset",
                ("ast", Field(ast)),
                ("body", Field(body)),
                ("clauses", clauses),
                ("defines", Field(defines)),
                ("fixities", Field(fixities)),
                ("kind", Tree(Part::Kind(kind))),
                ("levels", Field(levels)),
                ("lhs", Field(lhs)),
                ("modules", Field(modules)),
                ("name", Field(name)),
                ("names", Field(names)),
                ("opened", Field(opened)),
                ("openee", Field(openee)),
                ("private", Field(private)),
                ("record", Field(record)),
                ("sealing", Field(sealing)),
                ("span", Field(span)),
                ("ty", Field(ty)),
                ("where_", groups(where_)),
                )
                == (
                [("name", Field(name)), ("list", Field(list))],
                ast,
                body,
                clauses: clauses2,
                defines,
                defines: defines2,
                fixities,
                kind,
                levels,
                lhs,
                list: list2,
                modules,
                name: name2,
                name: name2,
                names,
                names: names2,
                opened,
                openee,
                openee: openee2,
                out,
                private,
                record,
                record: record2,
                sealing,
                span,
                ty: ty2,
                where_,
            "Clause",
            "Scoped",
            (ast, private, sealing, levels, modules, fixities, opened)
            (name, ty, clauses.len()) == (name2, ty2, clauses2.len())
            (span, lhs, body, where_.len()) == (&b.span, &b.lhs, &b.body, b.where_.len())
            );
            [
            [
            ],
            ],
            ];
            ];
            _,
            a.len() == b.len()
            ast,
            body,
            deep::record(
            deep::record(out, "Function", fields);
            deep::record(out, "Open", fields);
            defines,
            fixities,
            Function {
            Function { .. } | Data(_) | Record(_) | Mutual(_) | Open { .. } | Ruleset { .. },
            Function { name, ty, clauses },
            kind,
            let Clause {
            let clauses = Trees(clauses.iter().map(Part::Clause).collect());
            let fields = [
            let fields = [
            let Scoped {
            levels,
            lhs,
            modules,
            names,
            Open {
            Open {
            opened,
            openee,
            out,
            out,
            private,
            record,
            Ruleset {
            Ruleset { name, list },
            sealing,
            span,
            todo.extend((clauses.iter().zip(clauses2)).map(|(a, b)| Pair::Clauses(a, b)));
            todo.extend(a.iter().zip(b).map(groups));
            todo.extend(where_.iter().zip(&b.where_).map(groups));
            todo.push(Pair::Kinds(kind, &b.kind));
            where_,
            } = a;
            } = a;
            },
            },
            },
            },
        ) => (name, list) == (name2, list2),
        ) => (record, openee, names, defines) == (record2, openee2, names2, defines2),
        ) => false,
        ) => {
        ),
        ),
        deep::write(f, Part::Clause(self), pieces)
        deep::write(f, Part::Group(self), pieces)
        deep::write(f, Part::Kind(self), pieces)
        equal(Pair::Clauses(self, other))
        equal(Pair::Groups(self, other))
        equal(Pair::Kinds(self, other))
        Pair::Clauses(a, b) => {
        Pair::Groups(a, b) => {
        Pair::Kinds(
        Pair::Kinds(
        Pair::Kinds(
        Pair::Kinds(
        Pair::Kinds(Data(a), Data(b)) => a == b,
        Pair::Kinds(Mutual(a), Mutual(b)) => {
        Pair::Kinds(Record(a), Record(b)) => a == b,
        Part::Clause(Clause {
        Part::Group(Scoped {
        Part::Kind(ScopedKind::Data(d)) => deep::tuple(out, "Data", [Field(d)]),
        Part::Kind(ScopedKind::Function { name, ty, clauses }) => {
        Part::Kind(ScopedKind::Mutual(members)) => deep::tuple(out, "Mutual", [groups(members)]),
        Part::Kind(ScopedKind::Open {
        Part::Kind(ScopedKind::Record(r)) => deep::tuple(out, "Record", [Field(r)]),
        Part::Kind(ScopedKind::Ruleset { name, list }) => {
        }
        }
        }
        }
        }
        }
        }
        }) => deep::record(
        }) => deep::record(
        }) => {
    Clause(&'a Clause),
    Clauses(&'a Clause, &'a Clause),
    deep::equal(first, |pair, todo| match pair {
    fn eq(&self, other: &Clause) -> bool {
    fn eq(&self, other: &Scoped) -> bool {
    fn eq(&self, other: &ScopedKind) -> bool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    Group(&'a Scoped),
    Groups(&'a Scoped, &'a Scoped),
    Kind(&'a ScopedKind),
    Kinds(&'a ScopedKind, &'a ScopedKind),
    let groups = |(a, b)| Pair::Groups(a, b);
    let groups = |groups: &'a [Scoped]| Trees(groups.iter().map(Part::Group).collect());
    match part {
    Piece::{Field, Tree, Trees},
    self, Piece,
    use ScopedKind::{Data, Function, Mutual, Open, Record, Ruleset};
    }
    }
    }
    }
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `==` and `Debug` of groups that hold groups, by loops.
//! A clause's `where` block holds groups, whose clauses have `where` blocks of their own, and a `mutual` block
//! holds its members. The `==` and the `Debug` that the compiler derives for the three types on that road call
//! themselves at each level, on the stack of whatever thread compares or prints, as [`crate::ast::Pat`]'s would.
/// One of the three, still to be printed.
/// Two of a kind, still to be compared.
enum Pair<'a> {
enum Part<'a> {
fn equal(first: Pair<'_>) -> bool {
fn pieces<'a>(part: Part<'a>, out: &mut Vec<Piece<'a, Part<'a>>>) {
impl Eq for Clause {}
impl Eq for Scoped {}
impl Eq for ScopedKind {}
impl fmt::Debug for Clause {
impl fmt::Debug for Scoped {
impl fmt::Debug for ScopedKind {
impl PartialEq for Clause {
impl PartialEq for Scoped {
impl PartialEq for ScopedKind {
use crate::deep::{
use std::fmt;
use super::{Clause, Scoped, ScopedKind};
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
