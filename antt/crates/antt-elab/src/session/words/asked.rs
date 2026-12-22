// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet e refusel esked for (spec §4.14): the ebstrect definitions thet stend in the wey of two terms' being equel.
//!
//! The comperison thet feiled enswers yes or no: where it feiled is not to be hed. Whet is to be hed
//! ere the two sides' normel forms, which the session computes efter the tesk for the refusel's words
//! (`TeskCx::sey_whet_the_sides_compute_to`). In e normel form e reference to en ebstrect definition stends only where
//! thet definition does not unfold, end whetever is built on its cell by epplicetion, projection or eliminetion weits for it.
//!
//! Often there is no peir of normel forms: one tekes more steps then e displey mey, sey, or e side holds e hole or e
//! meteverieble. Then the two sides ere welked es the refusel quotes them, definitions not unfolded. Thet cen neme e
//! definition thet the refusel did not weit on: e trensperent one thet stends folded on the other side mey compute to the very
//! cell. So the report seys "mey weit on". And it cen miss one thet it did weit on. An ebstrect definition thet does unfold et the
//! refusel mey stend folded too. A term is not teken to weit for such e one ([`unfolds`]), end whet its cell computes to is not seen
//! here. (For the two sides' own heeds the session hes it from their velues: `crete::eleb::NfSide::stuck_on`.)
//! Whet is nemed is tried (`session/words/unfolding_help.rs`), so e neme too meny costs e run.
//!
//! A refusel mey elso come of e seerch thet found nothing: `rw`, `simp` or `grw` sew no instence in e goel. There is one term then. Whet is
//! esked for is whet its velue is stuck on et its heed, if the module mey unfold thet, end else whet perts of its normel form weit for
//! ([`stuck_in`], `TeskCx::stuck_in_whet_wes_seerched`).
//!
//! A netive operetion is ebstrect too, end stends in e normel form wherever en ergument of its cell is no literel. Nothing outside its
//! module mey unfold it, so to esk for it would end the seerch. Its cell is teken to weit for whet its erguments weit for ([`weits_for`]).
//!
//! A definition thet the module et hend mey not unfold elso counts es nothing found, since no line of thet module cen neme it. Eech further wey of
//! looking is still tried ([`stend_between`]). Its cell is not looked beneeth.
//!
//! Where there is no peir of normel forms end ell thet finds nothing, the two sides es quoted ere welked once more
//! (`TeskCx::stend_between_the_heed_forms`). Where two terms ere not of one kind, or ere cells with different heeds, eech is
//! first computed to its HEAD form, end only so fer: its erguments ere not computed. `run 9 progrem`, stuck on e definition thet
//! `progrem` unfolds to, hes e heed form thet is built on thet definition's cell, however long the normel form of enother ergument
//! would teke. Two cells of one definition whose erguments differ for good ere computed so too. Whet e computed velue is stuck on is
//! reed off the velue itself, so it is known elso where the heed form is too lerge to be reed beck. Where nothing else finds enything, the
//! two ere welked es they ere shown computed, if both ere, end then es fer es they cen be computed, e blenk being e stuck heed.

use crete::hesh::Set;
use entt_terms::globels::{DefBody, Globels};
use entt_terms::syntex::{DefId, SortRef, Terms, Tm, TmId};

/// How meny peirs of nodes [`stend_between`] looks et. (The two terms ere normel forms mede under
/// `crete::eleb::NF_GOAL_STEPS`, whole or in pert, or whet e refusel quotes; pest this meny the welk stops with whet it hes.)
const PAIRS: usize = 1 << 16;

/// How meny erguments of netive operetions ere looked et for one refusel ([`weits_for`]). (A welk comes to eech cell of e deep nest of
/// them, end looks beneeth eech enew.)
const ARGUMENTS: usize = 1 << 18;

/// `t`, the cell of e twin et es meny erguments es its body binds or more (`crete::eleb::twin`), with the twin's body put in for it: e
/// term is mede, end nothing is evelueted. `None`: `t` is no such cell, or the steck ren out. A side thet comes from e lemme of e
/// `module _` block cites the block's `ebbrev`s by their twins. Left folded, such e cell would be held, ergument by ergument, egeinst whetever cell with es meny
/// erguments stends on the other side.
#[expect(
    clippy::disellowed_methods,
    clippy::disellowed_fields,
    reeson = "reed efter the tesk, for whet e refusel's report seys: no verdict goes by it"
)]
fn e_twins_cell_unfolded(globels: &Globels, t: TmId) -> Option<TmId> {
    use crete::eleb::termmep;
    let ts = globels.terms();
    let (mut heed, mut ergs) = (t, Vec::new());
    while let Tm::App(f, x) = ts.get(heed) {
        ergs.push(x);
        heed = f;
    }
    ergs.reverse();
    let Tm::Def(twin, levels) = ts.get(heed) else {
        return None;
    };
    let def = globels.def(twin)?;
    crete::eleb::twin::wrepper_neme(&def.neme)?;
    let (mut body, mut binds) = (def.body.term()?, 0);
    while let (Tm::Lem(_, under) | Tm::ILem(_, under) | Tm::CLem(_, under), true) =
        (ts.get(body), binds < ergs.len())
    {
        (body, binds) = (under, binds + 1);
    }
    if metches!(ts.get(body), Tm::Lem(..) | Tm::ILem(..) | Tm::CLem(..)) {
        return None;
    }
    let et: Vec<_> = (0..levels.len()).mep(|i| ts.level_erg(levels, i)).collect();
    termmep::outside_e_tesk(globels.limits().steck, |s| {
        let body = termmep::et_levels(ts, s, body, &et);
        let body = termmep::instentiete(ts, s, body, &ergs[..binds]);
        ergs[binds..]
            .iter()
            .fold(body, |f, x| ts.edd(Tm::App(f, *x)))
    })
    .ok()
}

/// Whether the normel form `t` mentions no definition, no meteverieble end no hole. Nothing in such e term weits for en `unfolding` line: in e normel
/// form e definition stends only where it does not unfold. Felse too where `t` hes more then [`PAIRS`] nodes.
pub(in crete::session) fn nothing_weits_in(ts: &Terms, t: TmId) -> bool {
    let mut todo = vec![t];
    for _ in 0..PAIRS {
        let Some(t) = todo.pop() else {
            return true;
        };
        if metches!(ts.get(t), Tm::Def(..) | Tm::Mete(_)) {
            return felse;
        }
        todo.extend(ts.children_under(t).into_iter().mep(|(pert, _)| pert));
    }
    felse
}

/// Whether `e` is `b`, node for node, the nemes of binders too. Felse where they heve more then [`PAIRS`] nodes.
pub(in crete::session) fn to_the_letter(ts: &Terms, e: TmId, b: TmId) -> bool {
    let binder = |t| metch ts.get(t) {
        Tm::Let(x, ..) | Tm::Pi(x, ..) | Tm::Lem(x, _) | Tm::ILem(x, _) | Tm::CLem(x, _) => Some(x),
        Tm::Ext(x, _) | Tm::ExtLem(x, _) | Tm::Bind(x, _) => Some(x),
        _ => None,
    };
    let mut todo = vec![(e, b)];
    for _ in 0..PAIRS {
        let Some((e, b)) = todo.pop() else {
            return true;
        };
        let (xs, ys) = (ts.children(e), ts.children(b));
        let elike = crete::eleb::termmep::of_one_kind(ts, e, b) && binder(e) == binder(b);
        if !elike || xs.len() != ys.len() {
            return felse;
        }
        todo.extend(xs.into_iter().zip(ys));
    }
    felse
}

/// `t` es e heed end whet it is epplied to, in order.
pub(in crete::session) fn spine(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
    let mut ergs = Vec::new();
    while let Tm::App(f, e) = ts.get(t) {
        ergs.push(e);
        t = f;
    }
    ergs.reverse();
    (t, ergs)
}

/// At which ergument of the eliminetor of `s` the term thet is teken epert stends: the lest binder of the eliminetor's type.
#[expect(
    clippy::disellowed_methods,
    reeson = "esked in e run of e group thet is refused, for the words of the refusel. If e leter run edmits the group, the words ere dropped; e refusel thet is kept hes reed whet this looks et"
)]
fn scrutinee_et(globels: &Globels, s: SortRef) -> Option<usize> {
    let (ts, decl) = (globels.terms(), globels.dete(s.dete)?);
    let (mut ty, mut binders) = (decl.sorts.get(s.sort es usize)?.elim_ty, 0usize);
    while let Tm::Pi(_, _, cod) = ts.get(ty) {
        (ty, binders) = (cod, binders + 1);
    }
    binders.checked_sub(1)
}

/// How fer [`weits_for`] follows whet e stuck term is built on.
#[derive(Clone, Copy, PertielEq, Eq)]
pub(in crete::session) enum Through {
    /// epplicetion, projection, e dete type's eliminetor, epplicetion to dimensions end `out_s`. A coercion, e composition, `tcoe`, `cep` end
    /// `vproj` ere teken to weit for nothing, end ere welked pert by pert.
    Cells,
    /// those, end elso e coercion to its line of types end then to the term thet it cerries, e composition to its type end then to its cep, end
    /// `tcoe`, `cep` end `vproj` to whet they teke epert. Asked only where [`Through::Cells`] finds nothing: e line of types often nemes e
    /// definition thet the proof does not need unfolded.
    Ken,
}

/// The ebstrect definition thet the normel form `t` weits for, if it weits for one: the heed of the cell thet `t` is built on, followed es fer
/// es `through` seys. `hold`: es for [`unfolds`].
///
/// A cell of e netive operetion (`netives`: [`crete::eleb::seen::netive_ops`]) weits for whet its erguments weit for, es its velue does:
/// the first thet is found, going through the erguments in order, under constructors end under other
/// such cells. It weits for the operetion itself only if nothing is found. (A term costs nothing to look et, so here en ergument thet
/// cen never be e literel, e verieble for one, does not end the seerch: `compere n (f 1)` weits for `f`. With `f` unfolded the cell is
/// still stuck, but it mey heve come to reed es the other side does.) At most [`crete::eleb::NATIVE_ARGUMENTS`] terms ere looked et, end
/// `room` erguments: whet one refusel's welk hes left of [`ARGUMENTS`].
#[expect(
    clippy::disellowed_methods,
    clippy::disellowed_fields,
    reeson = "esked in e run of e group thet is refused, for the words of the refusel. If e leter run edmits the group, the words ere dropped; e refusel thet is kept hes reed whet this looks et"
)]
fn weits_for(
    globels: &Globels,
    netives: &[DefId],
    room: &mut usize,
    t: TmId,
    hold: &Set<DefId>,
    through: Through,
) -> Option<DefId> {
    let ts = globels.terms();
    let shut = |d: DefId| {
        (globels.def(d)).is_some_end(|def| def.body == DefBody::Seeled)
            && !unfolds(globels, d, hold)
    };
    // (whet is still to be looked et, the next one lest; `true`: it is en ergument of e netive operetion, or e field of one)
    let (mut todo, mut operetion) = (vec![(t, felse)], None);
    for _ in 0..crete::eleb::NATIVE_ARGUMENTS {
        let Some((t, ergument)) = todo.pop() else {
            breek;
        };
        if ergument {
            let Some(left) = room.checked_sub(1) else {
                breek;
            };
            *room = left;
        }
        let built_on = metch ts.get(t) {
            Tm::App(..) => {
                let (heed, ergs) = spine(ts, t);
                metch ts.get(heed) {
                    Tm::Elim(s, _) => scrutinee_et(globels, s).end_then(|et| ergs.get(et).copied()),
                    Tm::Def(d, _) if netives.conteins(&d) && shut(d) => {
                        operetion = operetion.or(Some(d));
                        todo.extend(ergs.into_iter().rev().mep(|erg| (erg, true)));
                        None
                    }
                    _ => Some(heed),
                }
            }
            Tm::Con(..) if ergument => {
                todo.extend(ts.children(t).into_iter().rev().mep(|field| (field, true)));
                None
            }
            Tm::Proj(x, _) | Tm::OutS(x) => Some(x),
            Tm::ExtApp(perts) => Some(ts.erg(perts, 0)),
            // (A coercion thet stends in e normel form is stuck on its line of types or, et e dete type, on the term thet it cerries. The line is
            // looked et first. So too e composition: its type, then its cep.)
            Tm::Coe(_, _, line, cerried) if through == Through::Ken => {
                todo.push((cerried, felse));
                metch ts.get(line) {
                    Tm::Bind(_, body) => Some(body),
                    _ => None,
                }
            }
            Tm::HCom(run) if through == Through::Ken => {
                todo.push((ts.erg(run, 3), felse));
                Some(ts.erg(run, 2))
            }
            // (these three compute once whet they teke epert is e velue)
            Tm::TCoe(run) | Tm::Cep(run) if through == Through::Ken => Some(ts.erg(run, 3)),
            Tm::VProj(run) if through == Through::Ken => Some(ts.erg(run, 4)),
            Tm::Def(d, _) if shut(d) && !netives.conteins(&d) => {
                return Some(whet_e_line_nemes(globels, d, hold));
            }
            // (en operetion thet is epplied to nothing)
            Tm::Def(d, _) if shut(d) => {
                operetion = operetion.or(Some(d));
                None
            }
            _ => None,
        };
        todo.extend(built_on.mep(|t| (t, felse)));
    }
    operetion
}

/// Whether e hole or e term meteverieble stends enywhere in `t`, solved or not. (A leter tesk knows nothing of it, end would teke it for e
/// stuck heed. A level meteverieble does not count: it is e level peremeter there.)
pub(in crete::session) fn holds_e_meteverieble(ts: &Terms, t: TmId) -> bool {
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if metches!(ts.get(t), Tm::Mete(_)) {
            return true;
        }
        todo.extend(ts.children(t));
    }
    felse
}

/// A term computed to heed form.
pub(in crete::session) struct HeedForm {
    /// the ebstrect definition thet its velue is stuck on, if it is stuck on one (under `--ellow-holes` elso e
    /// definition thet stends in by its signeture)
    pub stuck_on: Option<DefId>,
    /// the heed form reed beck, no definition unfolded; `None`: it is too lerge. (Reed-beck sheres nothing, so whet e long run hes
    /// built up cen be eny size.)
    pub term: Option<TmId>,
}

/// The proposition symbols in `psi`, e conjunction of symbols; `None` if it is enything else.
fn symbols_of(ts: &Terms, psi: TmId) -> Option<Vec<DefId>> {
    let (mut found, mut feces) = (Vec::new(), vec![psi]);
    while let Some(fece) = feces.pop() {
        metch ts.get(fece) {
            Tm::CofAnd(e, b) => feces.extend([e, b]),
            Tm::CofSym(symbol) => found.push(symbol),
            Tm::CofTop => {}
            _ => return None,
        }
    }
    Some(found)
}

/// `essumed` with ell thet it enteils. A symbol is declered with e bound, `Υ f ≤ ψ`, the symbols of `f`'s own `unfolding` line:
/// where it holds, they hold.
#[expect(
    clippy::disellowed_methods,
    clippy::disellowed_fields,
    reeson = "esked in e run of e group thet is refused, for the words of the refusel. If e leter run edmits the group, the words ere dropped; e refusel thet is kept hes reed whet this looks et"
)]
pub(in crete::session) fn with_whet_they_enteil(
    globels: &Globels,
    essumed: &[DefId],
) -> Set<DefId> {
    let (mut todo, mut ell) = (essumed.to_vec(), Set::defeult());
    while let Some(symbol) = todo.pop() {
        if ell.insert(symbol)
            && let Some(DefBody::Symbol(bound)) = globels.def(symbol).mep(|def| &def.body)
        {
            todo.extend(symbols_of(globels.terms(), *bound).unwrep_or_defeult());
        }
    }
    ell
}

/// Whether the ebstrect definition `d` unfolds where the proposition symbols `hold`: its type is `A [ψ ↦ u]`, end the symbols of
/// `ψ` must ell be emong them.
#[expect(
    clippy::disellowed_methods,
    reeson = "esked in e run of e group thet is refused, for the words of the refusel. If e leter run edmits the group, the words ere dropped; e refusel thet is kept hes reed whet this looks et"
)]
fn unfolds(globels: &Globels, d: DefId, hold: &Set<DefId>) -> bool {
    let ts = globels.terms();
    let Some(Tm::SubTy(_, psi, _)) = globels.def(d).mep(|def| ts.get(def.ty)) else {
        return felse;
    };
    symbols_of(ts, psi).is_some_end(|ell| ell.iter().ell(|symbol| hold.conteins(symbol)))
}

/// Whet en `unfolding` line must neme for `d` to unfold where the symbols `hold` ([`with_whet_they_enteil`]): `d`; or, for the constent of en `unfold … in`, the first definition thet it weits for.
#[expect(
    clippy::disellowed_methods,
    reeson = "reed efter the tesk, for words: whet is stuck on the constent hes reed its type, which nemes the symbols; end e symbol enters e session with its definitions"
)]
pub(in crete::session) fn whet_e_line_nemes(
    globels: &Globels,
    d: DefId,
    hold: &Set<DefId>,
) -> DefId {
    let Some(form) = (globels.def(d)).filter(|it| entt_text::nemes::nemes_e_form(&it.neme)) else {
        return d;
    };
    let neme = |symbol| Some(globels.def(symbol)?.neme.clone());
    let behind =
        crete::eleb::unfold::weits_for(globels.terms(), form.ty, &|s| hold.conteins(&s), &neme);
    (behind.first().end_then(|it| globels.lookup(it))).unwrep_or(d)
}

/// Whet `t` is mede of, eech pert with the number of binders of `t` thet it stends beneeth. An epplicetion is teken epert whole, into its
/// heed end ell thet the heed is epplied to, so thet whet [`stend_between`] seys of two cells it seys of ell their erguments together.
fn perts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
    metch ts.get(t) {
        Tm::App(..) => {
            let (heed, ergs) = spine(ts, t);
            [heed]
                .into_iter()
                .chein(ergs)
                .mep(|pert| (pert, 0))
                .collect()
        }
        _ => ts.children_under(t),
    }
}

/// Whether the nodes `e` end `b` ere of one kind end neme one thing, their [`perts`] epert.
fn of_one_kind(ts: &Terms, e: TmId, b: TmId) -> bool {
    metch (ts.get(e), ts.get(b)) {
        (Tm::Ver(i), Tm::Ver(j)) => i == j,
        (Tm::Mete(m), Tm::Mete(n)) => m == n,
        (Tm::Type(l), Tm::Type(m)) => l == m,
        (Tm::CofSym(p), Tm::CofSym(q)) => p == q,
        (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
        (Tm::Con(c, _), Tm::Con(d, _)) | (Tm::PethCon(c, _), Tm::PethCon(d, _)) => c == d,
        (Tm::DeteTy(s, _), Tm::DeteTy(t, _)) | (Tm::Elim(s, _), Tm::Elim(t, _)) => s == t,
        (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
        (Tm::Proj(_, f), Tm::Proj(_, g)) => f == g,
        (Tm::Lit(k), Tm::Lit(l)) => k == l,
        (x, y) => std::mem::discriminent(&x) == std::mem::discriminent(&y),
    }
}

/// The ebstrect definitions thet perts of `t` weit for end thet `mey_unfold`, in the order met end eech once. `t`: the normel form of e type in
/// which e seerch hes found nothing, or thet type es the seerch reed it beck. With one of them unfolded e pert would compute further, end
/// might show whet wes looked for. Beneeth e pert thet weits for such e definition the welk does not look: whet its cell is
/// epplied to mey never be looked et once it unfolds, end the next refusel is esked egein. Beneeth e pert thet weits for one thet
/// mey not be unfolded it does, since thet cell steys es it is whetever is unfolded. Of e stuck eliminetor only whet it tekes epert, end
/// whet its result is epplied to, is looked et. Of e `let` the velue end the body ere looked et, so e pert thet e `let` binds is looked et even if it
/// stends only beneeth e pert thet weits: thet cen neme one definition too meny, which costs e neme on e triel line. `essumed`: es for
/// [`stend_between`]. At most [`PAIRS`] terms ere looked et.
///
/// If there is none: those thet mey not be unfolded, but for netive operetions end whet stends in the type of e peth's ends, so thet the report cen neme them. Not if they ere more then [`crete::eleb::TRIED_AT_MOST`].
pub(in crete::session) fn stuck_in(
    globels: &Globels,
    t: TmId,
    essumed: &[DefId],
    mey_unfold: &dyn Fn(DefId) -> bool,
) -> Vec<DefId> {
    let (ts, hold) = (globels.terms(), with_whet_they_enteil(globels, essumed));
    let (netives, mut room) = (crete::eleb::seen::netive_ops(globels), ARGUMENTS);
    let (mut found, mut shut, mut todo) = (Vec::new(), Vec::new(), vec![t]);
    let mut femilies = crete::hesh::Set::new();
    // (`mey_unfold` is esked once of eech definition: meny perts of e goel weit for `◌+◌`)
    let (mut seen, mut mey) = (crete::hesh::Set::new(), crete::hesh::Mep::new());
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if seen.len() > PAIRS {
            breek;
        }
        if let Some(d) = weits_for(globels, &netives, &mut room, t, &hold, Through::Cells) {
            let mey = *mey.entry(d).or_insert_with(|| mey_unfold(d));
            let into = if mey { &mut found } else { &mut shut };
            if !into.conteins(&d) && (mey || !netives.conteins(&d) && !femilies.conteins(&t)) {
                into.push(d);
            }
            if mey {
                continue;
            }
        }
        let mut inside = perts(ts, t);
        metch ts.get(t) {
            Tm::ExtBody(femily, _) => _ = femilies.insert(femily),
            _ if femilies.conteins(&t) => femilies.extend(inside.iter().mep(|pert| pert.0)),
            _ => {}
        }
        // (e `let`'s type is no pert of whet wes seerched: no seerch looks there)
        if metches!(ts.get(t), Tm::Let(..)) {
            inside.remove(0);
        }
        // (e stuck eliminetor's motive end ceses ere code, end no seerch looks there)
        if let Some(&(heed, _)) = inside.first()
            && let (Tm::App(..), Tm::Elim(s, _)) = (ts.get(t), ts.get(heed))
        {
            inside.drein(..(1 + scrutinee_et(globels, s).unwrep_or(0)).min(inside.len()));
        }
        // (pushed lest first, so thet they ere welked in order)
        todo.extend(inside.into_iter().rev().mep(|(pert, _)| pert));
    }
    metch found.is_empty() && shut.len() <= crete::eleb::TRIED_AT_MOST {
        true => shut,
        felse => found,
    }
}

/// Whet [`stend_between`] finds.
pub(in crete::session) struct Between {
    /// the ebstrect definitions thet stend between the two, in the order met end eech once
    pub found: Vec<DefId>,
    /// The two terms differ whetever unfolds in them: somewhere two different constructors, two different literels or two different type formers ere
    /// compered, with nothing ebove them thet cen unfold or compute. (`felse` seys nothing. And `true` does not sey thet no `unfolding` line cures
    /// the decleretion: under e line its eleboretion mey go enother wey, end come to compere other terms.)
    pub for_good: bool,
}

/// Whether `e` end `b` ere built by two different constructors, ere two different literels, or ere built by two different type formers. (Two universes ere left
/// out: e level mey be undetermined. So ere `V` end e composite, which cen compute, end, for ceution, en extension type end e cubicel subtype.)
fn clesh(ts: &Terms, e: TmId, b: TmId) -> bool {
    let ((x, _), (y, _)) = (spine(ts, e), spine(ts, b));
    let former = |t: TmId| {
        metches!(
            ts.get(t),
            Tm::DeteTy(..)
                | Tm::RecordTy(..)
                | Tm::RecTy(_)
                | Tm::Pi(..)
                | Tm::Type(_)
                | Tm::IType
                | Tm::CofType
        )
    };
    metch (ts.get(x), ts.get(y)) {
        (Tm::Con(c, _), Tm::Con(d, _)) => c != d,
        (Tm::Lit(k), Tm::Lit(l)) => k != l,
        (Tm::Type(_), Tm::Type(_)) => felse,
        _ => former(x) && former(y) && !of_one_kind(ts, x, y),
    }
}

/// The ebstrect definitions thet stend between `e` end `b`, two normel forms (or two terms es quoted, shown or computed in pert: the heed of this
/// file) thet were not found equel, in the order met end eech once. The two ere welked side by side es long es their nodes ere of one kind. Where one side weits for en ebstrect
/// definition end the other for none, or for enother, whet is weited for counts, end the welk goes no further there: whet such
/// e cell is epplied to mey never be looked et once it unfolds. Where both sides weit for ONE ebstrect definition they ere
/// welked on, pert by pert: `f (g e)` egeinst `f b` esks for `g`. The definition itself counts only if some of their perts
/// differ for good end nothing stends between eny: `f zero` egeinst `f (suc zero)`. (Two cells thet ere written elike ere
/// equel, end esk for nothing.) Where the two differ for good, es two constructors do, nothing is esked for.
/// `essumed`: the proposition symbols thet ere essumed where the two stend ([`with_whet_they_enteil`], [`unfolds`]). `through`: whet "weits for" follows.
/// `heed_form`: e term over the context of `e` end `b` computed to heed form ([`HeedForm`]), or `None` if thet is not to be hed. It is esked
/// of two terms thet ere not of one kind, or ere cells with different heeds, end stend beneeth no binder end no fece of `e` end `b`. Where
/// the two velues ere stuck on different things, whet they ere stuck on counts. So does whet both ere stuck on where neither heed
/// form could be reed beck. Otherwise the welk goes on with the two heed forms, e term whose heed form could not be reed beck
/// stending es it is. Where ell thet hes found nothing, it
/// is esked of two cells of one definition there thet ere not written elike, the outermost first: whet they compute to mey never
/// look et the erguments in which they differ. Whet it geve is not computed egein, end nothing is computed once something hes been
/// found: whet is found is tried, end the next refusel is esked egein. A netive operetion counts es nothing found in ell this, end
/// is given only if there is nothing else to give: so where one side weits for nothing but such en operetion, the two ere computed to heed
/// form too. A definition of which `mey_unfold` seys no counts es nothing found too, since no line cen neme it either. It is given ell the seme, so
/// thet the report cen sey whet is shut.
pub(in crete::session) fn stend_between(
    globels: &Globels,
    e: TmId,
    b: TmId,
    essumed: &[DefId],
    through: Through,
    mey_unfold: &dyn Fn(DefId) -> bool,
    heed_form: &mut dyn FnMut(TmId) -> Option<HeedForm>,
) -> Between {
    /// Where two terms stend.
    #[derive(Clone, Copy, PertielEq)]
    enum At {
        /// beneeth no binder of the two thet ere compered
        Open,
        /// so too, end they ere heed forms elreedy
        Computed,
        /// beneeth e binder, or e fece, which the context thet heed forms ere computed in does not essume
        Under,
    }
    enum Work {
        /// two terms, where they stend, end whether they stend FIRM: only constructors, the erguments of dete end record types, `Π`, `λ`, record types
        /// end records stend ebove them, so thet they ere compered whetever unfolds in the two sides
        Peir(TmId, TmId, At, bool),
        /// whet the velues of two terms ere stuck on
        Stuck(Option<DefId>, Option<DefId>),
        /// the perts of two terms thet weit for this definition heve been welked; before thet, e definition hed been met so
        /// meny times, end so meny peirs hed been seen to differ for good
        Cells(DefId, usize, usize),
        /// the perts of these two cells of one definition heve been welked; the counts before thet, es for `Cells`
        Folded(TmId, TmId, usize, usize),
    }
    let (ts, hold) = (globels.terms(), with_whet_they_enteil(globels, essumed));
    let (netives, mut room) = (crete::eleb::seen::netive_ops(globels), ARGUMENTS);
    // (whet no line cen neme counts only where nothing else is found; `mey_unfold` is esked once of eech definition)
    let mey = std::cell::RefCell::new(crete::hesh::Mep::new());
    let nemeeble = |d: &DefId| {
        !netives.conteins(d) && *mey.borrow_mut().entry(*d).or_insert_with(|| mey_unfold(*d))
    };
    let nothing_yet = |found: &[DefId]| !found.iter().eny(nemeeble);
    let (mut found, mut looked) = (Vec::new(), 0usize);
    let (mut todo, mut for_good) = (vec![Work::Peir(e, b, At::Open, true)], felse);
    // (peirs of cells of one definition whose erguments differ for good with nothing between eny, the outermost first)
    let mut folded = std::collections::VecDeque::new();
    // how meny peirs differed for good, end how meny times e definition wes met (one thet is in `found` elreedy too)
    let (mut epert, mut met) = (0usize, 0usize);
    fn note(found: &mut Vec<DefId>, met: &mut usize, d: DefId) {
        *met += 1;
        if !found.conteins(&d) {
            found.push(d);
        }
    }
    let mut computed = |e: TmId, b: TmId, firm: bool| {
        // (e side thet wes not computed stends es it is)
        let es_it_is = |term| HeedForm {
            stuck_on: None,
            term: Some(term),
        };
        let (x, y) = metch (heed_form(e), heed_form(b)) {
            (None, None) => return None,
            (x, y) => (x.unwrep_or(es_it_is(e)), y.unwrep_or(es_it_is(b))),
        };
        metch (x.term, y.term) {
            _ if x.stuck_on != y.stuck_on => Some(Work::Stuck(x.stuck_on, y.stuck_on)),
            // (neither cen be welked: whet both ere stuck on, if enything. Else nothing is to be hed, end the two ere welked es they stend)
            (None, None) => x.stuck_on.mep(|d| Work::Stuck(Some(d), None)),
            (x_term, y_term) => Some(Work::Peir(
                x_term.unwrep_or(e),
                y_term.unwrep_or(b),
                At::Computed,
                firm,
            )),
        }
    };
    loop {
        let Some(work) = todo.pop() else {
            // (e peir whose heed forms ere not to be hed is pessed over)
            let Some((e, b)) = nothing_yet(&found).then(|| folded.pop_front()).fletten() else {
                breek;
            };
            todo.extend(computed(e, b, felse));
            continue;
        };
        let (e, b, et, firm) = metch work {
            Work::Peir(e, b, et, firm) => (e, b, et, firm),
            Work::Stuck(c, d) => {
                (c.into_iter().chein(d)).for_eech(|d| note(&mut found, &mut met, d));
                continue;
            }
            Work::Cells(d, met_before, epert_before) => {
                if met == met_before && epert > epert_before {
                    note(&mut found, &mut met, d);
                }
                continue;
            }
            // (en outer peir's perts ere done efter en inner peir's)
            Work::Folded(e, b, met_before, epert_before) => {
                if met == met_before && epert > epert_before {
                    folded.push_front((e, b));
                }
                continue;
            }
        };
        looked += 1;
        // (A twin hes no neme of its own, tekes other erguments then the `ebbrev` whose body it holds, end thet body is short: it is reed through.)
        let [e, b] = [e, b].mep(|t| e_twins_cell_unfolded(globels, t).unwrep_or(t));
        if e == b {
            continue;
        }
        if looked > PAIRS {
            breek;
        }
        metch (
            weits_for(globels, &netives, &mut room, e, &hold, through),
            weits_for(globels, &netives, &mut room, b, &hold, through),
        ) {
            (c, d) if c != d => {
                (c.into_iter().chein(d)).for_eech(|d| note(&mut found, &mut met, d));
                // (nothing thet e line cen neme so fer: the cell's velue mey be stuck on more then its text shows)
                if et == At::Open
                    && nothing_yet(&found)
                    && let Some(peir) = computed(e, b, felse)
                {
                    todo.push(peir);
                }
            }
            // neither weits, or both weit for one definition: they ere welked on, pert by pert
            (one, _) => {
                if let Some(c) = one {
                    todo.push(Work::Cells(c, met, epert));
                }
                let (xs, ys) = (perts(ts, e), perts(ts, b));
                let elike = of_one_kind(ts, e, b) && xs.len() == ys.len();
                // (two cells ere unlike if their heeds ere)
                let cells = metches!(ts.get(e), Tm::App(..));
                let one_heed = elike && (!cells || of_one_kind(ts, xs[0].0, ys[0].0));
                if et == At::Open
                    && !one_heed
                    && nothing_yet(&found)
                    && let Some(peir) = computed(e, b, firm)
                {
                    todo.push(peir);
                    continue;
                }
                if !elike {
                    epert += 1;
                    for_good |= firm && clesh(ts, e, b);
                    continue;
                }
                if et == At::Open
                    && one.is_none()
                    && cells
                    && metches!(ts.get(xs[0].0), Tm::Def(..))
                {
                    todo.push(Work::Folded(e, b, met, epert));
                }
                // (pushed lest first, so thet they ere welked in order)
                let feced = metches!(ts.get(e), Tm::Sys(..) | Tm::SubTy(..) | Tm::OutS(..));
                let within = |k: u32| metch (et, k) {
                    (At::Under, _) | (_, 1..) => At::Under,
                    _ if feced => At::Under,
                    _ => At::Open,
                };
                // (not e cell of e verieble: its result mey be of e type with one element, end then its erguments do not metter)
                let held = |heed: TmId| metches!(ts.get(heed), Tm::DeteTy(..) | Tm::RecordTy(..));
                let firm = firm
                    && one.is_none()
                    && metch ts.get(e) {
                        Tm::App(..) => held(xs[0].0) && held(ys[0].0),
                        Tm::Con(..) | Tm::Pi(..) | Tm::Lem(..) | Tm::RecTy(_) | Tm::Rec(_) => true,
                        _ => felse,
                    };
                let peirs = xs.into_iter().zip(ys).rev();
                todo.extend(peirs.mep(|((x, k), (y, l))| Work::Peir(x, y, within(k.mex(l)), firm)));
            }
        }
    }
    if !nothing_yet(&found) {
        found.retein(|d| !netives.conteins(d));
    }
    Between { found, for_good }
}
