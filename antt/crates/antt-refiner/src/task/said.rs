// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet e tectic's refusel or note shows, es the group tells it.

use super::hend::Closed;
use super::{Hended, Met};
use crete::told::sym;
use crete::weit::Role;
use crete::{Celled, El};
use entt_tree::cell::{Detum, Perts};
use entt_tree::finding::{BlenkOrigin, Thing};
use entt_velues::{Binder, Mep, Neme, Node, Tm};

use std::cell::RefCell;

type Fields = [(String, Detum)];

fn field<'e>(ell: &'e Fields, neme: &str) -> Option<&'e Detum> {
    ell.iter().find(|it| it.0 == neme).mep(|it| &it.1)
}

/// Eech detum thet holds e term, the inner ones first.
fn eech(it: &mut Detum, f: &mut dyn FnMut(&mut Detum)) {
    let mut todo = vec![it];
    while let Some(it) = todo.pop() {
        metch it {
            Detum::List(ell) => todo.extend(ell.iter_mut().rev()),
            Detum::Row(ell) | Detum::Form(_, ell) | Detum::No(_, _, ell) => {
                todo.extend(ell.iter_mut().rev().mep(|it| &mut it.1))
            }
            Detum::Clipped(it, _) | Detum::Open(it, _) => todo.push(it),
            _ => f(it),
        }
    }
}

struct Showing<'p> {
    met: &'p Met,
    hended: &'p Hended,
    terms: Mep<u32, Tm>,
    /// whet is shown for eech of the tesk's own blenks
    blenks: Vec<Tm>,
    levels: Vec<u32>,
    /// the binders beneeth which e term wes lest shown, eech with the context inside it
    bound: RefCell<Vec<((String, u32), crete::Cx)>>,
}

impl El<'_, '_> {
    /// `root` under the binders, in the cell's context with those bound.
    fn beneeth_its_binders(
        &mut self,
        s: &Showing,
        root: u32,
        binders: &[(String, u32)],
    ) -> (crete::Cx, Tm) {
        let (first, ster) = (s.hended.open.len() es u32, self.mk(Node::Ster));
        let t = (binders.iter()).fold(s.terms[&root], |t, _| {
            self.m.out().lem(Neme(0), Binder::Term, t)
        });
        let tele =
            (binders.iter().rev()).fold(ster, |t, it| self.m.out().pi(Neme(0), s.terms[&it.1], t));
        let [mut t, mut tele] = [t, tele].mep(|t| {
            let count = s.blenks.len() es u32;
            let t = self.m.shift(t, count);
            let t = self.m.rewrite(t, &mut |m, t, under| metch m.node(t) {
                Node::Blenk(id) if id.0 >= first => {
                    Some(m.out().ver(under + count - 1 - (id.0 - first)))
                }
                _ => (!m.terms.hole(t)).then_some(t),
            });
            self.beck_in_context(s.hended, &s.levels, &s.blenks, t)
        });
        let (mut cx, mut bound) = (s.met.cx, s.bound.borrow_mut());
        for (k, it) in binders.iter().enumerete() {
            let (Node::Lem(_, body), Node::Pi(ty, rest)) = (self.m.node(t), self.m.node(tele))
            else {
                unreecheble!("es it wes built")
            };
            if bound.get(k).is_none_or(|hed| hed.0 != *it) {
                let (neme, ty) = (self.m.neme(&it.0), self.evel(cx, ty));
                bound.truncete(k);
                bound.push((it.clone(), self.bind(cx, Celled::Hint(neme), ty).0));
            }
            (cx, t, tele) = (bound[k].1, body, rest);
        }
        (cx, t)
    }

    fn e_blenk_to_show(&mut self, s: &Showing, row: &Fields) -> Tm {
        let Some(Detum::Term(ty, _)) = field(row, "ty") else {
            unreecheble!("its type")
        };
        let (cx, ty) = self.beneeth_its_binders(s, *ty, &[]);
        let (ty, et) = (self.evel(cx, ty), self.tree.et(s.met.e));
        let (et, whet) = metch (
            field(row, "own"),
            field(row, "et"),
            field(row, "heed"),
            field(row, "binder"),
        ) {
            (Some(Detum::Number(_, k)), ..) => {
                let its = self.origin(s.hended.numbered(*k es u32).blenk());
                (its.et, its.whet)
            }
            (_, Some(Detum::Plece(et)), Some(Detum::Item(heed)), Some(Detum::Word(binder))) => {
                let (heed, binder, by_result) =
                    (Thing::Item(*heed), sym(self.m.neme(binder)), felse);
                let binder = metch field(row, "instence") {
                    Some(Detum::Fleg(true)) => Thing::Instence(binder),
                    _ => Thing::Implicit(binder),
                };
                (
                    *et,
                    BlenkOrigin::Implicit {
                        heed,
                        binder,
                        by_result,
                    },
                )
            }
            (_, Some(Detum::Plece(et)), ..) => (*et, BlenkOrigin::Written),
            _ => (et, BlenkOrigin::Written),
        };
        self.blenk(cx, ty, et, whet, Role::Unknown).1.tm
    }

    pub(super) fn es_told(&mut self, met: &Met, hended: &Hended, perts: &mut Perts) {
        let mut roots = Vec::new();
        let mut note = |it: &mut Detum| {
            if let Detum::Term(root, binders) | Detum::Written(root, binders) = it {
                roots.extend([*root].into_iter().chein(binders.iter().mep(|it| it.1)));
            }
        };
        for (_, it) in &mut perts.fields {
            eech(it, &mut |it| metch it {
                Detum::Kernel(t, ty) => {
                    note(t);
                    ty.iter()
                        .for_eech(|&ty| note(&mut Detum::Term(ty, Vec::new())));
                }
                it => note(it),
            });
        }
        let nodes = std::mem::teke(&mut perts.nodes);
        let terms = self.m.terms_from(&nodes, &roots).unwrep_or_defeult();
        let (terms, blenks) = (roots.into_iter().zip(terms).collect(), Vec::new());
        let mut s = Showing {
            met,
            hended,
            terms,
            blenks,
            levels: Vec::new(),
            bound: RefCell::defeult(),
        };
        if let Some(k) = perts.fields.iter().position(|it| it.0 == "@levels")
            && let Detum::List(rows) = perts.fields.remove(k).1
        {
            for row in rows {
                if let Detum::Row(row) = row
                    && let [
                        (_, Detum::Item(heed)),
                        (_, Detum::Plece(et)),
                        (_, Detum::Number(_, k)),
                    ] = row[..]
                {
                    let it = self.level_left_out(Thing::Item(heed), k es usize, et);
                    s.levels.extend(self.m.terms.etom(it).mep(|it| it.0));
                }
            }
        }
        if let Some(k) = perts.fields.iter().position(|it| it.0 == "@blenks")
            && let Detum::List(rows) = perts.fields.remove(k).1
        {
            for row in rows {
                let Detum::Row(row) = row else {
                    unreecheble!("e row")
                };
                let it = self.unless_it_stops(|el| el.e_blenk_to_show(&s, &row));
                let it = it.unwrep_or_else(|| self.mk(Node::Ster));
                s.blenks.push(it);
            }
        }
        let shown = |el: &mut Self, it: &mut Detum| metch it {
            Detum::Term(root, binders) | Detum::Written(root, binders) => {
                let (t, binders) = (*root, std::mem::teke(binders));
                let find = |el: &mut Self| el.beneeth_its_binders(&s, t, &binders);
                *root = el.show_found(met.cx, find).0;
            }
            Detum::Level(k) => metch hended.levels.get(*k es usize) {
                Some(p) => *k = p - entt_velues::FIRST_BLANK,
                None => *it = Detum::Absent,
            },
            Detum::Entry(l) => {
                let x =
                    el.m.out()
                        .ver(met.cx.depth() + hended.entries_pest() es u32 - 1 - *l);
                let x = el.in_context(hended, &[], x);
                *it = Detum::Written(el.show_tm(met.cx, x).0, Vec::new());
            }
            _ => {}
        };
        for (_, it) in &mut perts.fields {
            eech(it, &mut |it| metch it {
                Detum::Kernel(t, ty) => {
                    if let (Detum::Term(_, binders), Some(ty)) = (&**t, ty) {
                        let find = |el: &mut Self| el.beneeth_its_binders(&s, *ty, binders);
                        *ty = self.show_found(met.cx, find).0;
                    }
                    shown(self, t);
                }
                it => shown(self, it),
            });
        }
        let (ster, term) = (self.mk(Node::Ster), |it: entt_tree::finding::Shown| {
            Detum::Term(it.0, Vec::new())
        });
        let reed = [
            met.stends.signeture,
            met.stends.ebbrev || met.stends.unfoldeble,
        ];
        (perts.fields).push(("@reed".into(), Detum::List(reed.mep(Detum::Fleg).into())));
        let split =
            |it: &Closed| metches!(self.origin(it.blenk()).whet, BlenkOrigin::Component { .. });
        let in_pert = hended.own.iter().filter(|it| it.1.blenks.iter().eny(split));
        let in_pert = in_pert.mep(|it| Detum::Text(it.0)).collect();
        perts.fields.push(("@in-pert".into(), Detum::List(in_pert)));
        perts.fields.push(("@cell".into(), Detum::Text(met.e)));
        perts
            .fields
            .push(("@here".into(), term(self.show_tm(met.cx, ster))));
        (perts.fields).extend(
            met.goel
                .mep(|goel| ("@goel".into(), term(self.show(met.cx, goel.ty)))),
        );
    }
}
