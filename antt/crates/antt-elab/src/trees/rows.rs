


















                fixity: its,
                fixity: its.map(fixity),
                index,
                index,
                opened,
                opened,
                public,
                public,
                record,
                record: item(record),
            (_, other) => other,
            (GlobalKind::Bundle, new::Kernel::Def(d)) => new::Kernel::Symbol(d),
            .chain(it.tails)
            .map(|(c, its)| (c, tails(its).collect())))
            GlobalKind::Con { sort } => new::Kind::Con { sort: item(sort) },
            GlobalKind::Def | GlobalKind::Bundle => new::Kind::Def,
            GlobalKind::Field {
            GlobalKind::Lifted => new::Kind::Lifted,
            GlobalKind::Record => new::Kind::Record,
            GlobalKind::Set => new::Kind::Set,
            GlobalKind::Sort => new::Kind::Sort,
            GlobalKind::Tactic(..) => new::Kind::Tactic,
            KernelRef::Con(ConRef { data, con })
            let data = DataId(data);
            new::Pass::Levels(all.iter().map(|it| it.as_ref().map(level)).collect())
            } => new::Kind::Field {
            },
        .collect(),
        ap: it.ap.into_iter().map(|(c, d)| (c, DefId(d))).collect(),
        ap: it.ap.iter().map(|(c, d)| (*c, d.0)).collect(),
        axiom: it.axiom,
        back: it.back,
        below: id(it.below),
        below: id(it.below),
        below_ty: id(it.below_ty),
        below_ty: id(it.below_ty),
        belows: id(it.belows),
        belows: id(it.belows),
        blocks: it.module.for_the_core(),
        coerced: it.coerced.0,
        dec: sort(it.dec),
        determined: it.determined.iter().map(|it| it.map(how)).collect(),
        diag: id(it.diag),
        diag: id(it.diag),
        discrete: id(it.discrete),
        discrete: id(it.discrete),
        file: id.file.0,
        fixity: it.fixity.map(fixity),
        How::ByArguments(told) => new::How::ByArguments(told.bits()),
        How::ByResult => new::How::ByResult,
        id: sort(it.id),
        instance: it.instance,
        instance: it.instance,
        is_set: id(it.is_set),
        is_set: id(it.is_set),
        j: it.j.0,
        j_sym: it.j_sym.0,
        K::Con(Con { data, con }) => {
        K::Def(d) | K::Symbol(d) => KernelRef::Def(DefId(d)),
        K::Field(d) => KernelRef::Field(DefId(d)),
        K::Record(r) => KernelRef::Record(RecordId(r)),
        K::Sealed(d) => KernelRef::Sealed(DefId(d)),
        K::Set => KernelRef::Set,
        K::Sort(s) => KernelRef::Sort(old_sort(s)),
        K::Tactic(n) => KernelRef::Tactic(n),
        K::Unadmitted => KernelRef::Unadmitted,
        kappa: it.kappa,
        kappa: it.kappa.clone(),
        kernel: match (it.kind, kernel(it.kernel)) {
        KernelRef::Con(c) => K::Con(con(c)),
        KernelRef::Def(d) => K::Def(d.0),
        KernelRef::Field(d) => K::Field(d.0),
        KernelRef::Record(r) => K::Record(r.0),
        KernelRef::Sealed(d) => K::Sealed(d.0),
        KernelRef::Set => K::Set,
        KernelRef::Sort(s) => K::Sort(sort(s)),
        KernelRef::Tactic(n) => K::Tactic(n),
        KernelRef::Unadmitted | KernelRef::Waiting(_) => K::Unadmitted,
        kind: match it.kind {
        lends: it.lends.iter().map(listed).collect(),
        level_bounds: (it.level_bounds.iter().map(|(p, l)| (p.0, level(l)))).collect(),
        level_names: it.level_names,
        level_names: it.level_names.clone(),
        level_names: it.level_names.clone(),
        levels,
        member: item(it.member),
        name: it.name.clone(),
        name: it.name.clone(),
        name: it.name.clone(),
        new::How::ByArguments(bits) => How::ByArguments(Told::of_bits(bits)),
        new::How::ByResult => How::ByResult,
        no_confusion: id(it.no_confusion),
        no_confusion: id(it.no_confusion),
        no_confusion_fn: id(it.no_confusion_fn),
        no_confusion_fn: id(it.no_confusion_fn),
        number: id.module.0,
        params,
        passes: passes(&it.passes),
        pattern: it.pattern,
        private: it.private,
        rec: id(it.rec),
        rec: id(it.rec),
        refl: con(it.refl),
        set: it.set.iter().map(member).collect(),
        sort: old_sort(sort),
        Step::Let(..) => unreachable!("no row has a variable in scope"),
        Step::Levels(all) => {
        Step::Same => new::Pass::Same,
        Step::Terms(line) => new::Pass::Terms(Item(*line)),
        tails: (none
        tails: it.tails.iter().map(|(c, its)| (*c, tails(its))).collect(),
        telescope: (it.telescope.iter().map(|it| it.as_ref().map(binder))).collect(),
        tr: it.tr.0,
        unfoldable: it.unfoldable,
        unit: it.unit.0,
        way: it.way.clone(),
        }
        }
        },
        },
    // (each constructor that has a congruence has an entry)
    antt_tree::looks::Prim {
    Con { data, con }
    Fixity { assoc, level }
    it.into_iter().map(|it| it.map(binder)).collect()
    it.iter().map(block).collect()
    it.iter().map(|it| it.map(how)).collect()
    it.steps().iter().map(step).collect()
    let (assoc, level) = ([Non, Left, Right][it.assoc as usize], it.level);
    let (assoc, level) = (it.assoc as u8, it.level);
    let (data, con) = (it.data.0, it.con);
    let (data, sort) = (it.data.0, it.sort);
    let (n, params) = it.summands();
    let binder = |it: &ImplicitBinder| new::Implicit {
    let binder = |new::Implicit { name, instance }| ImplicitBinder { name, instance };
    let data = DataId(data);
    let how = |it| match it {
    let how = |it| match it {
    let id = |d: Option<DefId>| d.map(|d| d.0);
    let id = |d: Option<u32>| d.map(DefId);
    let item = |g: GlobalId| Item(g.0);
    let listed = |it: &crate::elab::Listed| new::Listed {
    let member = |it: &crate::elab::SetEntry| new::Member {
    let none = it.ap.iter().map(|(c, _)| (*c, Vec::new()));
    let params = params.iter().map(|&(p, k)| (p.0, k)).collect();
    let step = |it: &Step| match it {
    let tails = |its: &Vec<(usize, DefId)>| its.iter().map(|(p, d)| (*p as u32, d.0)).collect();
    let tails = |its: Vec<(u32, u32)>| its.into_iter().map(|(p, d)| (p as usize, DefId(d)));
    Level { n, params }
    match it {
    match it {
    new::Block {
    new::Derived {
    new::Fixity { assoc, level }
    new::Row {
    Sort { data, sort }
    SortDerived {
    SortRef { data, sort }
    use antt_text::show::Step;
    use crate::cst::Assoc::{Left, Non, Right};
    use new::Kernel as K;
    use new::Kernel as K;
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The table's rows as the core reads them.
/// A row that waits for its item has been noted as a miss, so the run counts for nothing.
/// Of the fields that the row's hash covers.
fn passes(it: &Passes) -> Vec<new::Pass> {
pub(crate) fn block(&(id, levels, params): &(crate::elab::BlockId, u32, u32)) -> new::Block {
pub(crate) fn blocks(it: &[(crate::elab::BlockId, u32, u32)]) -> Vec<new::Block> {
pub(crate) fn con(it: ConRef) -> Con {
pub(crate) fn derived(it: &SortDerived) -> new::Derived {
pub(crate) fn fixity(it: Fixity) -> new::Fixity {
pub(crate) fn kernel(it: KernelRef) -> new::Kernel {
pub(crate) fn level(it: &antt_terms::level::Level) -> Level {
pub(crate) fn old_derived((sort, it): (Sort, new::Derived)) -> SortDerived {
pub(crate) fn old_determined(it: &[Option<new::How>]) -> Vec<Option<How>> {
pub(crate) fn old_fixity(it: new::Fixity) -> Fixity {
pub(crate) fn old_kernel(it: new::Kernel) -> KernelRef {
pub(crate) fn old_sort(Sort { data, sort }: Sort) -> SortRef {
pub(crate) fn old_telescope(it: Vec<Option<new::Implicit>>) -> Vec<Option<ImplicitBinder>> {
pub(crate) fn prim(it: &crate::session::Prim) -> antt_tree::looks::Prim {
pub(crate) fn row(it: crate::incr::row::Row<'_>) -> new::Row {
pub(crate) fn sort(it: SortRef) -> Sort {
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef};
use antt_tree::ids::{Con, Item, Level, Sort};
use antt_tree::rows as new;
use crate::ast::{Fixity, GlobalId, ImplicitBinder, Passes};
use crate::elab::determined::{How, Told};
use crate::elab::{KernelRef, derived::SortDerived};
use crate::scope::GlobalKind;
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
