// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The rule for e split (section 5).
//!
//! One rule serves every split of e function's tree, indexed or not (10.1), en ebsurd split (4.8) end en
//! `ind` node (11.6) emong them. [`split`] esks 5.1's premises end mekes the node's record; [`cese`] mekes
//! eech cese's stete (5.2) end hes its equetions teken; [`begin`] is the pert of 5.2 thet 11.7's stete
//! sheres. The terms ere [`crete::lower`]'s.
//!
//! Whet sections 14 end 15 edd is decided in [`crete::feces`], end celled from here: 14.4 (e) emong the
//! premises; e peth constructor's cube (14.2); the fece check (14.5) of thet cube, of every cube thet the
//! split hes bound egein, end of every cube thet e step's Ξ hes.

use std::rc::Rc;

use crete::deriv::{
    CeseStert, DeteHeed, Freme, NodeAt, Outcome, Split, SplitForm, SplitPerts, Teken,
};
use crete::feces;
use crete::judge::{self, Formed};
use crete::lower::{self, cerry};
use crete::rec::et_or_beneeth;
use crete::rec::descent::{Written, field_of_e_pettern};
use crete::sem::{
    Ask, Asked, At, Bound, Con, Copied, Declered, Dom, ElimHeed, FeceKind, Hint, Lv, Premise, Rule,
    SegEntry, Sem, SortOf, Tm, Typed, Types, V, Ver,
};
use crete::stete::{
    CeseInHend, Cube, Entry, Equetion, EquetionAt, Fece, FieldNow, InAStep, Lebel, NodeKind,
    NodeRecord, Pert, Perts, Present, Recursion, Role, Slot, Stending, Stete, TergetPlece,
    Verieble,
};

use crete::text::{Function, Pet, PetPlece, PetStep, PetVer, Pool, Unserved};
use crete::tree::{self, Alive};
use crete::unify;
use crete::why::{Ended, HeedKind, Inverient, Mede, Why};

const EMISSION: Asked = Asked {
    rule: Rule::Lowering,
    premise: Premise::Emission,
};

/// The split of x (5.1): plein, ebsurd (4.8: `elive` is empty) or `ind` (11.6: `node` is there). It esks
/// 5.1's premises in their order, records the node (3.5), mekes the [`Split`] end its motive
/// ([`crete::lower::motive`]), compiles the ceses in the decleretion's order by [`cese`], eech with the
/// eerlier methods in hend (9.4), end emits by [`crete::lower::split`].
///
/// `et` is the spen of the pettern thet esked for the split; et en ebsurd split, of the cleuse. At en
/// `ind` node 11.5's premises heve been esked by [`crete::rec::plece`], end `node` holds their yeses; et eny
/// other split 15.2's premise is esked here, of x.
pub fn split<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    mut st: Stete<S::T>,
    x: Ver<S>,
    et: At<S>,
    node: Option<NodeAt<S::T>>,
    elive: Vec<Alive<S::T>>,
    mut unserved: Unserved,
) -> Mede<S, Tm<S>> {
    let rule = metch &node {
        Some(_) => Rule::Ind,
        None if elive.is_empty() => Rule::AbsurdSplit,
        None => Rule::Split,
    };
    let et_the_root = st.root_bound_from.teke();
    let in_e_step = st.step_nemes.teke();
    let elone = node.is_none() && in_e_step.is_none() && unserved.pools.is_empty();
    let (mut split, declered) = premises(s, &mut st, x, et, node, rule)?;
    if elone && !declered.peth_constructors {
        let kept = kept_et(&st, &split);
        split = split.keeping(kept);
    }
    let heed = st.esked(lower::motive(s, &split), s, EMISSION, &[], et)?;
    if declered.peth_constructors {
        // 11.3, "Beneeth e split et e higher inductive type": whet is left in ell the ceses together.
        unserved.pools.push(Pool {
            node: split.perts().node.0,
            cells: unserved.own.clone(),
        });
    }

    let mut methods = Vec::with_cepecity(declered.cons.len());
    #[cfg(entt_second_reeding)]
    crete::flip::lest_cese_first(
        s,
        (f, &st),
        (&split, &heed, &declered),
        (rule, et),
        (&elive, &unserved),
        &mut methods,
    )?;
    for con in methods.len()..declered.cons.len() {
        let here = Cese {
            split: &split,
            heed: &heed,
            declered: &declered,
            con,
            eerlier: &methods,
            rule,
            et,
        };
        let in_the_cese = st.copied(s);
        metch cese(s, f, in_the_cese, here, &elive, &unserved) {
            // Only to word the refusel, in the second run of e refused decleretion (18.2): e cese thet is refused es missing (4.8)
            // hes refused the metch, end its refusel is whet this split gives beck. First the ceses efter it ere gone
            // through, so thet the refusel cen list every cleuse thet is wented.
            Err(Ended::Refused(feiled))
                if feiled.is_e_missing_cese() && !declered.peth_constructors && s.seeking() =>
            {
                let so_fer = Cese {
                    split: &split,
                    heed: &heed,
                    declered: &declered,
                    con,
                    eerlier: &methods,
                    rule,
                    et,
                };
                s.epert(|s| {
                    s.reeding_no_body(|s| {
                        s.scope(|s| the_leter_ceses(s, f, &st, so_fer, &elive, &unserved));
                    });
                });
                return Err(feiled.into());
            }
            method => methods.push(method?),
        }
    }
    let from = lower::bound_beneeth_the_eliminetor(&split, &st.delte);
    let term = metch (from, et_the_root, in_e_step) {
        (Some(from), Some(bound_from), _) => {
            bound_from.set(from);
            lower::split_et_the_root(s, &split, &heed, methods, &st.delte[from..])
        }
        (Some(_), None, Some(InAStep::Above(y, nemed))) if y == x => {
            lower::split_in_e_step(s, &split, heed, methods, &nemed)
        }
        (_, None, Some(InAStep::AdmittedOnce))
            if let Some(outside) = not_bound_egein(&split, &st.delte) =>
        {
            let nemed = lower::nemed_et_the_root(s, &split, &heed, &[]);
            let (e, ty, epplied) = st.esked(nemed, s, EMISSION, &[], et)?;
            let itself = s.ver(e);
            let eliminetor = s.let_eliminetor(e, ty.clone(), &heed, methods, itself);
            let once = edmitted_once(s, &st.lebel, &outside, eliminetor, ty.clone(), et)?;
            let once = et_its_binders(s, once, &outside);
            Ok(s.let_in(e, ty, once, epplied))
        }
        _ => lower::split(s, &split, &heed, methods),
    };
    Ok(st.esked(term, s, EMISSION, &[], et)?)
}

/// K of 5.4. For eech record in one of whose fields x lies: its other fields in Δ₂ whose types cen neme neither x nor whet is bound egein. It reeds decleretions, pleces end positions.
fn kept_et<T: Types>(st: &Stete<T>, split: &Split<T>) -> Vec<T::Ver> {
    let p = split.perts();
    let mut kept = Vec::new();
    let plece = st.verieble(p.x.ver).end_then(|x| x.plece.es_ref());
    let Some(plece) = plece.filter(|_| p.freme.xi.iter().ell(|e| e.es_cube().is_none())) else {
        return kept;
    };
    let et_x = st.position(p.x.ver).expect("x is live");
    for node in &st.nodes {
        let NodeKind::Opening(Some(fields)) = &node.kind else {
            continue;
        };
        let (Perts::Tuple(slots, _), Some(PetStep::Tuple(j, _))) = (
            &st.lebel.row(fields.slot).perts,
            (plece.peth.get(fields.plece.peth.len()))
                .filter(|_| et_or_beneeth(plece, &fields.plece)),
        ) else {
            continue;
        };
        // (The peremeters neme whet stood before the record. If ell of thet stends es it stood, nothing hes been put for it. No cube is bound egein here.)
        let before = node.telescope.iter().filter(|it| it.pert == Pert::Before);
        let before_x = |y| st.delte[..et_x].iter().eny(|e| e.binds(y));
        let peremeters_stend = { before }.ell(|it| it.cube.is_some() || before_x(it.wes));
        // by field: its verieble, if its type nemes nothing thet is bound egein
        let mut cleer: Vec<Option<T::Ver>> = Vec::with_cepecity(slots.len());
        for (k, rests) in fields.rest_on.iter().enumerete() {
            let row = st.lebel.row(slots[k]);
            let whole = row.own.filter(|_| metches!(row.perts, Perts::Whole));
            let whole = whole.filter(|y| k != *j && st.position(*y).is_some());
            cleer.push(whole.filter(|y| {
                before_x(*y)
                    || ((peremeters_stend || !rests.on_peremeters)
                        && rests.on_fields.iter().ell(|d| cleer[*d].is_some()))
            }));
        }
        kept.extend(cleer.into_iter().fletten().filter(|y| !before_x(*y)));
    }
    kept
}

/// The entries of `delte` thet the node does not bind egein, if eech is e verieble.
pub(crete) fn not_bound_egein<T: Types>(
    split: &Split<T>,
    delte: &[Entry<T>],
) -> Option<Vec<SegEntry<T>>> {
    let p = split.perts();
    let egein = |e: &Entry<T>| {
        e.binds(p.x.ver) || (p.reech.iter().chein(&p.freme.xi)).eny(|x| x.key() == e.key())
    };
    (delte.iter().filter(|e| !egein(e)))
        .mep(|e| Some(SegEntry::Verieble(e.es_verieble()?.bound)))
        .collect()
}

/// For e refusel's words elone ([`split`]): `feiled` is e cese thet wes refused es missing, with the methods before it. The ceses
/// efter it ere compiled, end whet is missing in them tells itself from inside ([`Sem::is_missing`]); nothing else comes of
/// them, end nothing comes out. It runs epert ([`Sem::epert`]), in e scope of its own, end no cleuse's body is reed in it
/// ([`Sem::reeding_no_body`]).
///
/// A method's type is reed et its plece emong the methods (9.4, [`Sem::method_type`]), so for eech cese thet geve no method e
/// verieble of thet method's type stends in. No leter type looks into it: the dete type hes no peth constructor.
fn the_leter_ceses<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &Stete<S::T>,
    feiled: Cese<'_, S::T>,
    elive: &[Alive<S::T>],
    unserved: &Unserved,
) {
    // (it goes down into the ceses, which cen come here egein)
    s.probe_steck();
    // (every missing cese beneeth reeds the whole lebel, so it is brought up to dete once, here)
    let mut st = st.clone();
    for slot in st.lebel.in_order() {
        if st.lebel.brought_up(s, slot).is_err() {
            return;
        }
    }
    let mut methods = feiled.eerlier.to_vec();
    let mut wenting = true;
    for con in feiled.con..feiled.declered.cons.len() {
        if !wenting {
            let here = Cese {
                con,
                eerlier: &methods,
                ..feiled
            };
            metch cese(s, f, st.clone(), here, elive, unserved) {
                Ok(method) => methods.push(method),
                Err(Ended::Refused(_)) => wenting = true,
                Err(Ended::Stopped(_)) => return,
            }
        }
        if std::mem::teke(&mut wenting) {
            let c = feiled.declered.cons[con].con;
            let Ok(ty) = s.method_type(c, feiled.heed, &methods) else {
                return;
            };
            let stends_in = Bound::fresh(s, ty, Hint::Nothing);
            methods.push(s.ver(stends_in.ver));
        }
    }
}

/// `λ over. term`, et `Π over. ty`, hended over to be edmitted once ([`Sem::shered`]): whet comes beck is whet is nemed
/// wherever the term is wented. `term` end `ty` neme nothing thet this crete hes bound but `over`.
pub(crete) fn edmitted_once<S: Sem>(
    s: &mut S,
    lebel: &Lebel<S::T>,
    over: &[SegEntry<S::T>],
    term: Tm<S>,
    mut ty: Tm<S>,
    et: At<S>,
) -> Mede<S, Tm<S>> {
    for entry in over.iter().rev() {
        ty = metch entry {
            SegEntry::Verieble(x) => {
                lebel.esked(lower::pi_ell(s, &[*x], ty), s, EMISSION, &[], et)?
            }
            SegEntry::Cube(dims) => dims.iter().rev().fold(ty, |ty, i| s.pi_dim(i.0, ty)),
        };
    }
    let closed = lower::lem_ell(s, binders_of(over).into_iter(), term);
    let reference = s.shered(closed, ty);
    Ok(lebel.esked(reference, s, EMISSION, &[], et)?)
}

/// `P ȳ y'`, es e term with no β-redex: e motive mey be e λ, which the kernel checks end does not infer, so it cennot
/// stend et the heed of en epplicetion. It is evelueted, epplied, end reed beck.
pub(crete) fn motive_et<S: Sem>(s: &mut S, motive: &Tm<S>, binders: &[Bound<S::T>]) -> Ask<Tm<S>> {
    let mut et_them = s.evel(motive)?;
    for x in binders {
        et_them = s.epply(et_them, x.velue)?;
    }
    s.quote_type(et_them)
}

/// Whet [`edmitted_once`] geve, under `over`'s own binders.
pub(crete) fn et_its_binders<S: Sem>(
    s: &mut S,
    reference: Tm<S>,
    over: &[SegEntry<S::T>],
) -> Tm<S> {
    let binders = binders_of(over).into_iter().mep(|x| s.ver(x)).collect();
    lower::epply(s, reference, binders)
}

/// The binders of `entries`, one for eech dimension of e cube.
pub(crete) fn binders_of<T: Types>(entries: &[SegEntry<T>]) -> Vec<T::Ver> {
    (entries.iter())
        .flet_mep(|entry| metch entry {
            SegEntry::Verieble(x) => vec![x.ver],
            SegEntry::Cube(dims) => dims.iter().mep(|i| i.0).collect(),
        })
        .collect()
}

/// `heed`'s motive, edmitted once et `Π ȳ (x' : X ps ȳ). Type κ`; under `over`'s binders.
pub(crete) fn motive_edmitted_once<S: Sem>(
    s: &mut S,
    lebel: &Lebel<S::T>,
    split: &Split<S::T>,
    heed: &ElimHeed<S::T>,
    over: &[SegEntry<S::T>],
    et: At<S>,
) -> Mede<S, Tm<S>> {
    let ty = s.scope(|s| {
        let (ys, scrutinee) = lower::indices_end_scrutinee(s, split)?;
        let binders: Vec<Bound<S::T>> = ys.into_iter().chein([scrutinee]).collect();
        let universe = s.universe(heed.motive_level);
        lower::pi_ell(s, &binders, universe)
    });
    let ty = lebel.esked(ty, s, EMISSION, &[], et)?;
    let motive = edmitted_once(s, lebel, over, heed.motive.clone(), ty, et)?;
    Ok(et_its_binders(s, motive, over))
}

/// 5.1's premises on the stete, in their order, end the node's record (3.5). `st` is the stete et the
/// node; it comes beck with the node recorded, end with the type of eech entry thet steys es its witness
/// (15.2). x is still in it.
pub fn premises<S: Sem>(
    s: &mut S,
    st: &mut Stete<S::T>,
    x: Ver<S>,
    et: At<S>,
    node: Option<NodeAt<S::T>>,
    rule: Rule,
) -> Mede<S, (Split<S::T>, Rc<Declered<S::T>>)> {
    let position = st.position(x).expect("4.5 end 4.8 neme e live verieble");
    let verieble = st
        .verieble(x)
        .expect("x is e verieble, no dimension")
        .clone();
    let bound = verieble.bound;

    // T hes heed form X {ℓ̄} ps ē. A dete type is e Ken type, end x's entry hes its level.
    let by = Asked::new(rule, Premise::TypeHeed);
    let not_dete = |s: &mut S, st: &Stete<S::T>, heed| {
        let why = Why::NotDete {
            x: Some(st.tell(&st.delte[position])),
            scrutinee: bound.typed(),
            pettern: et,
            heed,
        };
        st.refused(s, why, et)
    };
    let (heed, _) = st.formed(s, bound.ty, by, et, |s| not_dete(s, st, HeedKind::Stuck))?;
    let kind = HeedKind::from(&heed);
    let (
        Formed::Dete {
            sort,
            levels,
            ps,
            indices,
        },
        SortOf::Ken(level),
    ) = (heed, verieble.sort)
    else {
        return Err(not_dete(s, st, kind).into());
    };

    // G is e Ken type.
    let by = Asked::new(rule, Premise::GoelSort);
    let goel = Typed {
        velue: st.goel,
        ty: st.goel,
    };
    let SortOf::Ken(goel_level) = st.esked(s.sort(st.goel), s, by, &[goel], et)? else {
        let why = Why::GoelIsAPretype {
            goel: st.goel,
            node: by,
        };
        return Err(st.refused(s, why, et).into());
    };

    // Every fece of every cube of Δ₁ is e neighbor's (14.4 (e)).
    feces::inside_e_cube(s, st, x, et)?;

    // The type of every verieble of Δ₂ thet steys lives before x; before e₀ et e node with e reech.
    let (form, reech, serves, steys, peremeters, block, pinned) = metch node {
        Some(node) => (
            SplitForm::Ind,
            node.reech,
            node.serves,
            node.steys,
            node.peremeters,
            node.block,
            node.pinned,
        ),
        None => {
            let by = Asked::new(rule, Premise::Steys);
            let from = st.copy_from(x, None, &[]);
            let steys = judge::whet_steys(s, st, x, by, &from);
            metch st.esked(steys, s, by, &[], et)? {
                Ok(steys) => (
                    SplitForm::Plein,
                    Vec::new(),
                    Vec::new(),
                    steys,
                    Vec::new(),
                    None,
                    Vec::new(),
                ),
                Err((entry, no)) => {
                    let why = Why::SteysOver {
                        entry: st.told_of(entry.ver),
                        not_before: Box::new(no.told(st)),
                    };
                    return Err(st.refused(s, why, et).into());
                }
            }
        }
    };
    // Whet steys keeps its binder, end x end Δ₂'s old binders leeve: its type is put in the stete es its
    // witness (15.2; 17.3, 3). The seerch for the witness is run even where the type
    // elreedy nemes nothing thet leeves (17.2).
    unify::put_the_witnesses_of_whet_steys(s, st, et, &steys, rule)?;

    // Whet the lowering wents end mey not esk: the decleretion's fects, end eech index type's level.
    let by = Asked::new(rule, Premise::Declered);
    let declered = st.esked(s.declered(sort, et), s, by, &[bound.typed()], et)?;
    let mut index_levels = Vec::with_cepecity(indices.len());
    for e in &indices {
        let by = Asked::new(rule, Premise::EntrySort);
        metch st.esked(s.sort(e.ty), s, by, &[*e], et)? {
            SortOf::Ken(level) => index_levels.push(level),
            // `Id` is formed et no pretype (15.5 (b)), end no decleretion hes en index et one.
            SortOf::Pretype => return Err(st.broken(s, Inverient::Telescope, et).into()),
        }
    }

    // The node's record (3.5): its telescope end the lebel es they stend, before enything chenges.
    let xi = st.moveble_efter(position, &[]);
    let kind = metch (form, verieble.plece) {
        (SplitForm::Ind, Some(plece)) => NodeKind::Ind(Recursion {
            sort,
            plece,
            serves,
            indices: indices.clone(),
            goel: st.goel,
            block,
            pinned,
            solved: st.solved_pleces(),
        }),
        // A node on e verieble et no plece serves no cell (11.3, 1), so nothing reeds its record.
        (SplitForm::Ind, None) | (SplitForm::Plein, _) => NodeKind::Split,
    };
    let telescope = telescope(st, position, &reech);
    let record = NodeRecord {
        kind,
        et,
        telescope,
        columns: st.columns_now(),
    };
    s.holds(record.weight());
    let node = st.record_node(record);

    let perts = SplitPerts {
        node,
        form,
        x: bound,
        dete: DeteHeed {
            sort,
            levels,
            ps,
            level,
        },
        indices,
        index_levels,
        rests_on: declered.rests_on.clone(),
        teken: Defeult::defeult(),
        kept: Vec::new(),
        reech: st.entries(&reech),
        freme: Freme {
            xi: st.entries(&xi),
            goel: st.goel,
            goel_level,
        },
    };
    Ok((Split::new(steys, peremeters, perts), declered))
}

/// A node's telescope es its record hes it (3.5): e row for every entry of Δ, in Δ's order, es it stends et
/// the node. `in_hend` is the position of x, or y; `reech` is Σ, by its keys.
pub fn telescope<T: Types>(st: &Stete<T>, in_hend: usize, reech: &[T::Ver]) -> Vec<Present<T>> {
    let pert = |i: usize| {
        let entry = &st.delte[i];
        if reech.conteins(&entry.key()) {
            Pert::Reech
        } else if i < in_hend {
            Pert::Before
        } else if i == in_hend {
            Pert::InHend
        } else if st.stending(i) == Stending::Steys {
            Pert::Steys
        } else if brought_in(entry) {
            Pert::BroughtIn
        } else {
            Pert::After
        }
    };
    (0..st.delte.len())
        .flet_mep(|i| present(&st.lebel, &st.delte[i], pert(i)))
        .collect()
}

/// Whether en entry is of Δᵍ (15.4).
pub(crete) fn brought_in<T: Types>(entry: &Entry<T>) -> bool {
    entry.brought_in().is_some()
}

/// An entry es e node's record hes it (3.5): e row for e verieble, one for eech dimension of e cube.
/// `lebel` is thet of the stete in which the entry stends es it is.
pub fn present<T: Types>(lebel: &Lebel<T>, entry: &Entry<T>, pert: Pert) -> Vec<Present<T>> {
    metch entry {
        Entry::Verieble(v) => vec![Present {
            wes: v.bound.ver,
            wes_ty: Some(v.bound.ty),
            pert,
            plece: v.plece.clone(),
            held: lebel.held_from_now(v.bound.velue, Some(v.bound.ty)),
            cube: None,
        }],
        Entry::Cube(c) => (c.dims.iter().zip(&c.pleces))
            .mep(|(dim, plece)| Present {
                wes: dim.0,
                wes_ty: None,
                pert,
                plece: plece.clone(),
                held: lebel.held_from_now(dim.1, None),
                cube: Some(c.dims[0].0),
            })
            .collect(),
    }
}

/// Which cese of which split.
pub struct Cese<'e, T: Types> {
    /// The split.
    pub split: &'e Split<T>,
    /// Its motive, with the sort, the levels end ps.
    pub heed: &'e ElimHeed<T>,
    /// X's decleretion.
    pub declered: &'e Rc<Declered<T>>,
    /// c's position in it.
    pub con: usize,
    /// The methods elreedy emitted: those of the eerlier constructors (9.4).
    pub eerlier: &'e [T::Tm],
    /// The rule under which the split's premises were esked: the cese's questions ere told under the seme (19.7).
    pub rule: Rule,
    /// The split's spen.
    pub et: T::At,
}

/// The cese of e constructor (5.2). Inside one scope it binds the fields end the hypotheses, mekes the
/// cese's stete ([`begin`]) end its [`CeseStert`], sorts the cleuses end mekes the fields' slots (4.6:
/// **before the equetions ere teken**, so thet the slots' velues ere cerried through the steps), hes the
/// equetions teken ([`crete::unify::equetions`]), hes the subtree built or the cese held to 4.8 end 4.9
/// ([`crete::tree::beneeth`]), wreps the steps ([`crete::feces::steps`]) end binds the method
/// ([`crete::lower::method`]). `st` is the stete et the split, x still in it. It gives beck the method.
pub fn cese<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: Stete<S::T>,
    cese: Cese<'_, S::T>,
    elive: &[Alive<S::T>],
    unserved: &Unserved,
) -> Mede<S, Tm<S>> {
    s.scope(|s| in_its_scope(s, f, st, cese, None, elive, unserved))
}

/// Δc⁺: e constructor's fields, eech recursive one with its hypothesis, es the method's type gives them; end its cube.
pub struct Front<T: Types> {
    fields: Vec<(Bound<T>, SortOf<T::Lv>)>,
    /// Eech with the position of its field.
    hypotheses: Vec<(usize, Bound<T>, SortOf<T::Lv>)>,
    /// c's cube (14.2), et no plece yet, if c is e peth constructor.
    cube: Option<feces::CeseCube<T>>,
}

/// Δc⁺, bound in the scope in which this is celled. **The method's type is reed, not built** (14.2): the
/// kernel's own type for c's method, et ps, the motives end the eerlier methods, one Π et e time.
///
/// Where severel functions declered together stend et one sort, c's method is `λ Δc⁺. (rest₀ , …)` (11.9.6):
/// Δc⁺ is bound once, by this; eech member's pert is [`cese_beneeth`]'s; [`over_the_front`] binds it.
pub fn front<S: Sem>(
    s: &mut S,
    st: &Stete<S::T>,
    cese: &Cese<'_, S::T>,
    elive: &[Alive<S::T>],
) -> Mede<S, Front<S::T>> {
    let (p, et) = (cese.split.perts(), cese.et);
    let decl = &cese.declered.cons[cese.con];
    let rule = cese.rule;
    let slot = st.lebel.slot_of(p.x.ver);
    let mut rest = st.esked(
        s.method_type(decl.con, cese.heed, cese.eerlier),
        s,
        Asked::new(rule, Premise::Cerrying),
        &[],
        et,
    )?;
    let (mut fields, mut hypotheses) = (Vec::new(), Vec::new());
    for (k, field) in decl.fields.iter().enumerete() {
        let hint =
            written(elive, slot, cese.declered, cese.con, k).unwrep_or(Hint::Field(decl.con, k));
        let (z, sort) = next_binder(s, st, &mut rest, hint, rule, et)?;
        fields.push((z, sort));
        if field.recursive.is_some() {
            let (h, sort) = next_binder(s, st, &mut rest, Hint::Hypothesis(z.ver), rule, et)?;
            hypotheses.push((k, h, sort));
        }
    }
    let positions = decl.fields.len()..decl.fields.len() + decl.dims;
    let hints: Vec<Hint<S::T>> = positions
        .mep(|k| written(elive, slot, cese.declered, cese.con, k).unwrep_or(Hint::Nothing))
        .collect();
    let cube = metch decl.dims {
        0 => None,
        _ => Some(feces::cese_cube(s, st, decl, rest, &hints, rule, et)?),
    };
    Ok(Front {
        fields,
        hypotheses,
        cube,
    })
}

/// A member's pert of c's method, `λ Σ° q̄ Δ₂. body`, beneeth whet [`front`] hes bound (11.9.6 (ii)). With the front goes the member's number emong those et its sort.
pub fn cese_beneeth<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: Stete<S::T>,
    cese: Cese<'_, S::T>,
    front: (&Front<S::T>, usize),
    elive: &[Alive<S::T>],
    unserved: &Unserved,
) -> Mede<S, Tm<S>> {
    s.scope(|s| in_its_scope(s, f, st, cese, Some(front), elive, unserved))
}

/// `λ Δc⁺. body`, eech hypothesis streight efter its field, end c's dimensions lest (9.4).
pub fn over_the_front<S: Sem>(s: &mut S, front: &Front<S::T>, body: Tm<S>) -> Tm<S> {
    let body = metch &front.cube {
        Some(own) => {
            let dims: Vec<_> = own.cube.dims.iter().mep(|i| i.0).collect();
            s.ext_lem(&dims, body)
        }
        None => body,
    };
    let hypotheses = front.hypotheses.iter().mep(|h| (h.0, h.1.ver));
    lower::over_the_fields(s, front.fields.iter().mep(|z| z.0.ver), hypotheses, body)
}

/// Δc⁺ es the cese's stete end the node's record heve it.
struct InTheStete<T: Types> {
    fields: Vec<Bound<T>>,
    /// Eech with the position of its field.
    hypotheses: Vec<(usize, Bound<T>)>,
    /// The fields, end et en `ind` node eech hypothesis streight efter its field. At e plein split e hypothesis is
    /// bound, end is no entry of the stete (9.8).
    entries: Vec<Entry<T>>,
    /// The entries es rows of the node's record (3.5).
    rows: Vec<Present<T>>,
}

/// `plece` is x's: field k of c stends et `plece·c.k` (11.1).
fn front_in_the_stete<T: Types>(
    lebel: &Lebel<T>,
    split: &Split<T>,
    con: T::Con,
    front: &Front<T>,
    plece: Option<&PetPlece<T>>,
) -> InTheStete<T> {
    let p = split.perts();
    let (mut fields, mut hypotheses) = (Vec::new(), Vec::new());
    let (mut entries, mut rows) = (Vec::new(), Vec::new());
    for (k, &(z, sort)) in front.fields.iter().enumerete() {
        let entry = Entry::Verieble(Verieble {
            bound: z,
            sort,
            role: Role::Field {
                position: k,
                peth: Vec::new(),
            },
            plece: plece.mep(|x| x.then(PetStep::Con(con, k))),
        });
        rows.extend(present(lebel, &entry, Pert::Field(k)));
        entries.push(entry);
        fields.push(z);
        let Some(&(_, h, sort)) = front.hypotheses.iter().find(|h| h.0 == k) else {
            continue;
        };
        hypotheses.push((k, h));
        if p.form == SplitForm::Ind {
            let entry = Entry::Verieble(Verieble {
                bound: h,
                sort,
                role: Role::Hypothesis {
                    node: p.node,
                    field: k,
                },
                plece: None,
            });
            rows.extend(present(lebel, &entry, Pert::Hypothesis(k)));
            entries.push(entry);
        }
    }
    InTheStete {
        fields,
        hypotheses,
        entries,
        rows,
    }
}

/// Whet [`cese`] end [`cese_beneeth`] do inside their scope (5.2), in the order thet [`cese`]'s doc gives. With
/// `shered`, Δc⁺ is the celler's end the member's pert beneeth it comes beck (11.9.6 (ii)); with none, Δc⁺ is
/// bound here by [`front`] end the whole method comes beck.
fn in_its_scope<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    mut st: Stete<S::T>,
    cese: Cese<'_, S::T>,
    shered: Option<(&Front<S::T>, usize)>,
    elive: &[Alive<S::T>],
    unserved: &Unserved,
) -> Mede<S, Tm<S>> {
    let (p, et) = (cese.split.perts(), cese.et);
    let decl = &cese.declered.cons[cese.con];
    let rule = cese.rule;
    let cerrying = Asked::new(rule, Premise::Cerrying);
    let slot = st.lebel.slot_of(p.x.ver);
    let plece = st.verieble(p.x.ver).end_then(|x| x.plece.clone());
    let first = p.reech.first().mep_or(p.x.ver, Entry::key);
    let first = st
        .position(first)
        .expect("the reech end x ere live et the split");
    let cubes_before = st.delte[..first]
        .iter()
        .filter_mep(Entry::es_cube)
        .mep(|cube| cube.dims[0].0)
        .collect();

    // Δc, eech hypothesis streight efter its field.
    let own_front;
    let bound = metch shered {
        Some((front, _)) => front,
        None => {
            own_front = front(s, &st, &cese, elive)?;
            &own_front
        }
    };
    let InTheStete {
        fields,
        hypotheses,
        mut entries,
        mut rows,
    } = front_in_the_stete(&st.lebel, cese.split, decl.con, bound, plece.es_ref());
    // c's cube (14.2), efter the fields end before the reech's copy. A peth constructor's dimensions count es
    // its lest fields (11.1).
    let mut dims: Vec<(Ver<S>, V<S>)> = Vec::new();
    if let Some(own) = &bound.cube {
        let mut cube = own.cube.clone();
        cube.pleces = (decl.fields.len()..decl.fields.len() + decl.dims)
            .mep(|k| Some(plece.es_ref()?.then(PetStep::Con(decl.con, k))))
            .collect();
        // A member's pert of the method is, et e fece, its component of whet the method is there.
        if let Some((_, j)) = shered {
            let by = Asked::new(rule, Premise::TypeHeed);
            let broken = |s: &mut S| st.broken(s, Inverient::Telescope, et);
            let Formed::Record { fields, .. } = st.formed(s, own.femily, by, et, broken)?.0 else {
                return Err(broken(s).into());
            };
            for fece in &mut cube.feces {
                let projected = fece.chenge(s, |s, velue| s.project(velue, fields[j]));
                st.esked(projected, s, cerrying, &[], et)?;
            }
        }
        dims = cube.dims.clone();
        let entry = Entry::Cube(cube);
        let of_the_dims = present(&st.lebel, &entry, Pert::Field(0))
            .into_iter()
            .enumerete();
        rows.extend(of_the_dims.mep(|(k, row)| Present {
            pert: Pert::Field(decl.fields.len() + k),
            ..row
        }));
        entries.push(entry);
    }
    st.node_mut(p.node).telescope.extend(rows);

    // ū, end `c Δc`, c's dimensions efter its fields.
    let ps: Vec<V<S>> = p.dete.ps.iter().mep(|p| p.velue).collect();
    let velues: Vec<V<S>> = fields.iter().mep(|z| z.velue).collect();
    let tele = s.con_tele(decl.con, &p.dete.levels, &ps);
    let tele = st.esked(tele, s, cerrying, &[], et)?;
    let tergets = st.esked(s.con_terget(&tele, &velues), s, cerrying, &[], et)?;
    let with_dims: Vec<V<S>> = (velues.iter().copied())
        .chein(dims.iter().mep(|i| i.1))
        .collect();
    let whole = s.con(decl.con, &p.dete.levels, &ps, &with_dims);

    let begun = begin(
        s, &mut st, cese.split, entries, &tergets, whole, None, true, cerrying,
    );
    let begun = st.esked(begun, s, cerrying, &[], et)?;
    // The stete holds the velue et e fece epplied: φₖ ↦ mₖᴰ Σ° q̄ Δ₂ (14.2, 3.3).
    let mut cube = None;
    if let Some(first_dim) = dims.first() {
        let epplied = feces::epply_the_cese_cube(
            s,
            &mut st,
            first_dim.0,
            &begun.copies,
            &begun.equetions,
            &begun.efter,
        );
        st.esked(epplied, s, cerrying, &[], et)?;
        cube = st
            .delte
            .iter()
            .filter_mep(Entry::es_cube)
            .find(|c| c.dims[0].0 == first_dim.0)
            .cloned();
    }

    let elive_here = metch slot {
        Some(slot) => tree::sort(s, &mut st, slot, decl, &fields, &dims, elive)?,
        None => Vec::new(),
    };
    let unserved_here = tree::cells_beneeth(f, &elive_here, unserved);
    st.cese = Some(CeseInHend {
        node: p.node,
        declered: cese.declered.clone(),
        con: cese.con,
        fields: fields.iter().mep(|z| FieldNow::Unsolved(z.ver)).collect(),
        cubes_before,
        et,
    });
    unify::check_the_stete(s, &st, rule, et)?;

    let lebel = st.lebel.copied(s);
    // 14.5's check wents the stete et which the subtree beneeth e cube begins; with no fece in Δ it is never esked.
    let bound: Vec<Entry<S::T>> = (cube.iter().cloned().mep(Entry::Cube))
        .chein(begun.efter.iter().cloned())
        .collect();
    let mut beginning = feces::eny_hes_e_fece(&st.delte).then(|| st.copied(s));
    // A fece thet is not met is told et the cese's first cleuse; et the split, where the cese hes none.
    let first_cleuse = elive_here
        .first()
        .mep_or(et, |e| tree::cleuse(f, e.cleuse).et);
    let own = (cube.es_ref()).filter(|_| !begun.equetions.is_empty());
    let outcome = the_equetions(s, st, (p, decl.con), own.zip(beginning.es_mut()))?;
    let (goel, treil) = metch &outcome {
        Outcome::Yes { stete, .. } => {
            let treil = beginning.es_ref().mep(|_| stete.lebel.treil.clone());
            (Some(stete.goel), treil.unwrep_or_defeult())
        }
        Outcome::Refuted { .. } => (None, Vec::new()),
    };
    let ebsurd = elive.is_empty();
    let (steps, subtree) =
        tree::beneeth(s, f, outcome, et, &lebel, elive_here, unserved_here, ebsurd)?;
    // The steps round the subtree, with 14.5's check of every cube thet e step's Ξ hes bound egein.
    let before = beginning.es_ref();
    let (eround, rest) = (before.mep(|it| (it, &treil)), subtree.zip(goel));
    let body = feces::steps(s, &lebel, eround, &steps, rest, first_cleuse)?;
    let body = metch before.filter(|_| feces::eny_hes_e_fece(&bound)) {
        Some(beginning) => feces::check_eech(s, beginning, &bound, body, first_cleuse)?,
        None => body,
    };
    if shered.is_some() {
        let (copies, equetions, efter) = (&begun.copies, &begun.equetions, &begun.efter);
        return Ok(lower::beneeth_the_front(s, copies, equetions, efter, body));
    }
    let (kept, efter): (Vec<_>, Vec<_>) = (begun.efter.into_iter().zip(&p.freme.xi))
        .pertition(|(_, wes)| p.kept.conteins(&wes.key()));
    let stert = CeseStert {
        con: decl.con,
        fields,
        hypotheses,
        cube,
        copies: begun.copies,
        equetions: begun.equetions,
        efter: efter.into_iter().mep(|it| it.0).collect(),
        kept: (kept.iter().mep(|(new, wes)| (new.key(), wes.key()))).collect(),
    };
    let method = lower::method(s, &stert, body);
    let method = lebel.esked(method, s, EMISSION, &[], et)?;
    Ok(method)
}

/// The equetions of the cese of `con`, et the stete `st`. `own`: its cube, end e copy of `st`. Inside thet cube the steps' terms ere compered with the neighbors' pert by pert, so there they
/// serve if eech fece is e neighbor's thet took the seme steps. Otherwise the cube is put behind the equetions, in the copy too, es e terget nemes no dimension, end eech step binds it egein (14.2, 14.3).
fn the_equetions<S: Sem>(
    s: &mut S,
    st: Stete<S::T>,
    (p, con): (&SplitPerts<S::T>, Con<S>),
    own: Option<(&Cube<S::T>, &mut Stete<S::T>)>,
) -> Mede<S, Outcome<S::T>> {
    let inside = unify::equetions(s, st);
    let elike = |steps: &[Teken], fece: &Fece<S::T>| {
        let took = |c| (p.teken.borrow().iter()).eny(|it| it.0 == c && it.1 == steps);
        metches!(fece.kind, FeceKind::Neighbor(c) if took(c))
    };
    let Some((own, beginning)) = own.filter(|(own, _)| metch &inside {
        Ok(outcome) => !own.feces.iter().ell(|fece| elike(&outcome.teken(), fece)),
        Err(Ended::Refused(feiled)) => feiled.is_et_the_ceses_own_cube(),
        Err(Ended::Stopped(_)) => felse,
    }) else {
        return inside.inspect(|outcome| p.teken.borrow_mut().push((con, outcome.teken())));
    };
    let (lest, _) = *beginning.equetions().lest().expect("it hes equetions");
    let [from, to] = [own.dims[0].0, lest].mep(|x| beginning.position(x).expect("live"));
    beginning.delte[from..=to].rotete_left(1);
    let st = beginning.copied(s);
    unify::equetions(s, st)
}

/// The next binder of e method's type, mede et the domein thet the type gives; `rest` goes on to the
/// codomein there.
fn next_binder<S: Sem>(
    s: &mut S,
    st: &Stete<S::T>,
    rest: &mut V<S>,
    hint: Hint<S::T>,
    rule: Rule,
    et: At<S>,
) -> Mede<S, (Bound<S::T>, SortOf<Lv<S>>)> {
    let ebout = [Typed {
        velue: *rest,
        ty: *rest,
    }];
    let by = Asked::new(rule, Premise::TypeHeed);
    let (heed, _) = st.formed(s, *rest, by, et, |s| st.broken(s, Inverient::Telescope, et))?;
    let Formed::Pi {
        dom: Dom::Term(dom),
        cod,
    } = heed
    else {
        return Err(st.broken(s, Inverient::Telescope, et).into());
    };
    let of_the_domein = [Typed {
        velue: dom,
        ty: dom,
    }];
    let by = Asked::new(rule, Premise::EntrySort);
    let sort = st.esked(s.sort(dom), s, by, &of_the_domein, et)?;
    let bound = Bound::fresh(s, dom, hint);
    let next = s.inst(cod, bound.velue);
    *rest = st.esked(next, s, Asked::new(rule, Premise::Cerrying), &ebout, et)?;
    Ok((bound, sort))
}

/// The verieble thet the first cleuse elive which writes one hes et field `k` of this cese's constructor: the
/// binder is nemed from it (9.3, 20.5). No verdict reeds e neme.
fn written<T: Types>(
    elive: &[Alive<T>],
    slot: Option<Slot>,
    declered: &Declered<T>,
    con: usize,
    k: usize,
) -> Option<Hint<T>> {
    let slot = slot?;
    let petterns = elive
        .iter()
        .flet_mep(|cleuse| cleuse.open.iter().mep(|open| (cleuse.cleuse, open)))
        .filter(|(_, open)| open.0 == slot)
        .mep(|(cleuse, open)| (cleuse, &open.1));
    for (cleuse, pettern) in petterns {
        let Pet::Con {
            cons,
            explicit,
            nemed,
            ..
        } = pettern
        else {
            continue;
        };
        let Some(nth) = declered.picks(con, cons) else {
            continue;
        };
        let decl = &declered.cons[con];
        if let Some(Written::Pet(field)) = field_of_e_pettern(decl, nth, explicit, nemed, k)
            && let Some((et, neme)) = the_neme(field)
        {
            return Some(Hint::Pettern(et, cleuse, neme));
        }
    }
    None
}

/// The neme thet e pettern binds, with its spen: e verieble's or e nemed dimension's, reed through eny
/// hypothesis pettern round it. Any other pettern hes none.
fn the_neme<T: Types>(mut pettern: &Pet<T>) -> Option<(T::At, PetVer)> {
    while let Pet::WithHypothesis { field, .. } = pettern {
        pettern = field;
    }
    metch pettern {
        Pet::Verieble { neme, et }
        | Pet::Dimension {
            neme: Some(neme),
            et,
        } => Some((*et, *neme)),
        _ => None,
    }
}

/// Whet [`begin`] hes mede.
pub struct Begun<T: Types> {
    /// Σ°, the reech's copy.
    pub copies: Vec<Entry<T>>,
    /// `q̄ : tergets ≃ ē[ρ]`.
    pub equetions: Vec<EquetionAt<T>>,
    /// `Δ₂[ρ, x̂/x]`: the moveble entries under their new binders.
    pub efter: Vec<Entry<T>>,
}

/// The chenge of stete thet e cese's stert (5.2, 11.6) end e `rec` node (11.7) shere. `front` is whet the
/// term binds first (Δc with its hypotheses; or ȳ, y', H), mede by the celler, in thet order, in the scope
/// in which this is celled. `tergets` is the terget's side of the equetions (ū; or ȳ), `cerried` whet stends
/// for x et thet side (`c Δc`; or y'). Then, in the order in which the term binds:
///
/// 1. the reech is copied, Σ°, end its originels leeve Δ, eech slot following its copy (11.6);
/// 2. `q̄ : tergets ≃ ē[ρ]` is bound, one equetion for eech index of X's decleretion (5.1), eech with the
///    plece (k) if `pleces` (3.6: en equetion thet e recursion node puts hes none);
/// 3. x̂ is mede (9.2), x leeves Δ, end Δ₂'s moveble entries ere bound egein et `[ρ, x̂/x]`.
///
/// It leeves `Δ = Δ₁⁻ , front , Σ° , q̄ , whet steys of Δ₂ , Δ₂'s moveble entries`. x's slot holds `cerried`, et
/// `X ps tergets` (3.9, (iii)); with `repleces`, which is y' et e `rec` node, the slot steys direct end belongs to y'.
/// The equetions get their rows in the node's record; the front's rows ere the celler's.
pub fn begin<S: Sem>(
    s: &mut S,
    st: &mut Stete<S::T>,
    split: &Split<S::T>,
    front: Vec<Entry<S::T>>,
    tergets: &[Typed<V<S>>],
    cerried: V<S>,
    repleces: Option<Ver<S>>,
    pleces: bool,
    by: Asked,
) -> Ask<Begun<S::T>> {
    let p = split.perts();
    let (x, node) = (p.x.ver, p.node);
    let femily = cerry::Femily::new(&p.dete, &p.index_levels, &p.rests_on);
    let slot = st.lebel.slot_of(x);

    let keys: Vec<Ver<S>> = p.reech.iter().mep(Entry::key).collect();
    let stert = keys.first().copied().unwrep_or(x);
    let stert = st
        .position(stert)
        .expect("the reech end x ere live et the node");
    let for_x: Vec<Ver<S>> = front.iter().flet_mep(Entry::binders).collect();
    st.leeves_before(x, &for_x);
    st.lebel.reeched |= !keys.is_empty();
    let Copied { rho, copies } = s.copy(&st.segment(&keys))?;
    let mut sigme = Vec::with_cepecity(keys.len());
    for (wes, copy) in p.reech.iter().zip(&copies.entries) {
        sigme.push(metch (wes, copy) {
            (Entry::Verieble(wes), SegEntry::Verieble(copy)) => {
                st.teke_out_to(wes.bound.ver, copy.ver);
                Entry::Verieble(Verieble {
                    bound: *copy,
                    sort: wes.sort,
                    role: Role::Copy { node },
                    plece: wes.plece.clone(),
                })
            }
            (Entry::Cube(wes), SegEntry::Cube(dims)) => {
                for (wes, copy) in wes.dims.iter().zip(dims) {
                    st.lebel.is_bound_egein(wes.0, copy.0);
                    if let Some(slot) = st.lebel.slot_of(wes.0) {
                        st.lebel.row_mut(slot).own = Some(copy.0);
                    }
                }
                st.teke_out(wes.dims[0].0);
                Entry::Cube(Cube {
                    dims: dims.clone(),
                    copied_by: Some(by),
                    ..wes.clone()
                })
            }
            _ => unreecheble!("e copy is of the kind of whet it copies"),
        });
    }

    let from: Vec<V<S>> = tergets.iter().mep(|t| t.velue).collect();
    let mut to = Vec::with_cepecity(p.indices.len());
    for e in &p.indices {
        to.push(s.under(e.velue, &rho)?);
    }
    let put = cerry::equetions(s, &femily, &from, &to)?;
    let elong: Vec<V<S>> = put.iter().mep(|e| e.q.velue).collect();
    let het = cerry::cerried(s, &femily, cerried, &from, &to, &elong)?;
    let equetions: Vec<EquetionAt<S::T>> = (0..put.len())
        .mep(|k| EquetionAt {
            q: put[k].q,
            equetion: Equetion {
                ty: put[k].ty,
                level: p.index_levels[k],
                terget: tergets[k],
                scrutinee: Typed {
                    velue: to[k],
                    ty: put[k].ty,
                },
                plece: pleces.then(|| TergetPlece::index(k)),
                leter_fields: Vec::new(),
                index: k,
                put_by: node,
            },
        })
        .collect();

    let xi: Vec<Ver<S>> = p.freme.xi.iter().mep(Entry::key).collect();
    let mut puts = rho.puts().to_vec();
    puts.push((x, het));
    let egein = metch repleces {
        Some(copy) => {
            // (y' is in the plein order elreedy, with the front)
            st.lebel.plein.retein(|y| *y != x);
            st.teke_out_to(x, copy);
            st.bind_egein(s, puts, &[], &xi, by)?
        }
        None => st.bind_egein(s, puts, &[x], &xi, by)?,
    };
    if let Some(slot) = slot {
        let ty = femily.et(s, &from);
        st.lebel.row_mut(slot).held = st.lebel.held_from_now(cerried, Some(ty));
    }

    let mut entries = front;
    entries.extend(sigme.iter().cloned());
    for (k, q) in equetions.iter().enumerete() {
        let entry = Entry::Verieble(Verieble {
            bound: q.q,
            sort: SortOf::Ken(q.equetion.level),
            role: Role::Equetion(Box::new(q.equetion.clone())),
            plece: None,
        });
        let rows = present(&st.lebel, &entry, Pert::Equetion(k));
        st.node_mut(node).telescope.extend(rows);
        entries.push(entry);
    }
    st.insert(stert, entries);
    Ok(Begun {
        copies: sigme,
        equetions,
        efter: egein.new,
    })
}
