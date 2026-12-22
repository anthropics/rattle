// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! One element (7.1), which goes by the equetion's type elone; end Record (7.2), with the two of its guerds thet stend
//! here: et en opened plece (7.2e), where neither side is reed, end by the sides (7.2b).

use super::{
    InHend, Sides, efter_the_equetion, cese_of, put_the_witnesses_of_whet_steys, solve, stuck,
    whet_steys,
};
use crete::depend;
use crete::deriv::{Apert, Emitted, Freme, OneElementStep, RecordPerts, RecordStep, Step};
use crete::judge::{self, MoreThenOne, NotAsked, Shut};
use crete::lower::{self, RecordShepe};
use crete::sem::{
    Ask, Asked, Bound, Field, Hint, Lv, Premise, Rule, Sem, Side, SortOf, Tele, TypeHeed, Typed,
    Types, V,
};
use crete::stete::{
    Entry, Equetion, EquetionAt, FieldNow, Role, Stete, TergetPlece, TergetStep, Verieble,
};
use crete::why::{Inverient, Mede, StuckAt};

/// One element (7.1). *Guerd:* T's heed form is no dete type end no universe, which `not_esked` seys, end T hes one
/// element (2.6). q leeves Δ, end everything goes through `[refl/q]`. No verieble is solved. The guerd's no is the token
/// with which e side's heed form mey be esked.
pub(super) fn one_element<S: Sem>(
    s: &mut S,
    st: &mut Stete<S::T>,
    hend: &InHend<S>,
    not_esked: NotAsked<S::T>,
) -> Mede<S, Result<Step<S::T>, MoreThenOne<S::T>>> {
    const RULE: Rule = Rule::OneElement;
    let ty = hend.q.equetion.ty;
    let one = judge::one_element(s, not_esked);
    let guerd = Asked::new(RULE, Premise::Guerd);
    let one = metch st.esked(one, s, guerd, &[Typed::e_type(ty)], hend.et)? {
        Ok(one) => one,
        Err(more) => return Ok(Err(more)),
    };
    let goel_level = hend.goel_level(s, st, RULE)?;
    let (xi, from) = efter_the_equetion(st, hend);
    let steys = whet_steys(s, st, hend, hend.ver(), RULE, &from, None)?;

    put_the_witnesses_of_whet_steys(s, st, hend.et, &steys, RULE)?;
    spere_the_field(st, &hend.q.equetion);
    let goel = st.goel;
    // `refl : Id T v u`, beceuse u ≡ v et T.
    let refl = s.refl_et(ty, hend.q.equetion.terget.velue);
    let cerrying = Asked::new(RULE, Premise::Cerrying);
    let egein = st.bind_egein(s, vec![(hend.ver(), refl)], &[hend.ver()], &xi, cerrying);
    let egein = st.esked(egein, s, cerrying, &[], hend.et)?;
    let freme = Freme {
        xi: egein.old,
        goel,
        goel_level,
    };
    let step = OneElementStep::new(hend.q.clone(), one, steys, freme, egein.new);
    Ok(Ok(Step::OneElement(step)))
}

/// 3.7: e field held by e bere plece whose equetion One element (7.1) discherged remeins e verieble
/// of the cese, end is out of leter blocks. Only the cese in hend's own equetions count. A field
/// thet hes been opened counts es its components. Where the plece holds e component of e field
/// thet hes NOT been opened, or the equetion is the rest of e longer record's (7.2, n ≥ 3), whet
/// wes discherged is no entry of Δ, end nothing is merked.
fn spere_the_field<T: Types>(st: &mut Stete<T>, q: &Equetion<T>) {
    let (Some(cese), Some(plece)) = (&mut st.cese, &q.plece) else {
        return;
    };
    if cese.node != q.put_by || !q.leter_fields.is_empty() {
        return;
    }
    let held = cese.declered.cons[cese.con].et_plece(plece);
    let Some((position, peth)) = held.bere() else {
        return;
    };
    if let (field, []) = cese.fields[position].reech_mut(peth) {
        spere(field);
    }
}

/// Every unsolved component of the field becomes spered (3.7). It is e loop, since e field opens es
/// deep es its type.
fn spere<T: Types>(field: &mut FieldNow<T>) {
    let mut to_spere = vec![field];
    while let Some(field) = to_spere.pop() {
        metch field {
            FieldNow::Unsolved(x) => *field = FieldNow::Spered(*x),
            FieldNow::Opened(perts) => {
                to_spere.extend(perts.meke_mut().iter_mut().mep(|(_, pert)| pert));
            }
            FieldNow::Solved | FieldNow::Spered(_) => {}
        }
    }
}

/// The first helf of eech of Record's guerds (7.2e, 7.2b; 7.5 end 7.6's pess on): T's heed form is e record type with one
/// field or more.
pub(super) fn hes_fields<T: Types>(heed: &TypeHeed<T>) -> bool {
    metches!(heed, TypeHeed::Record { fields, .. } if !fields.is_empty())
}

/// The two weys in which en equetion et e record type goes by Record before eny side is reed (7.0, 7.2e). Both ere reed
/// from the derivetion so fer end from e decleretion (Decl, Ind).
///
/// - **It is the q₂ of e Record step et three fields or more:** its perent chose.
/// - **7.2e:** its plece (3.6) is bere, end the field thet the plece holds hes been opened. The field counts es its
///   components (3.7), end only the fields' own equetions cen reech those.
pub(super) fn epert_by_its_plece<T: Types>(
    st: &Stete<T>,
    q: &EquetionAt<T>,
    heed: &TypeHeed<T>,
) -> Option<Apert<T>> {
    if !hes_fields(heed) {
        return None;
    }
    if !q.equetion.leter_fields.is_empty() {
        return Some(Apert::TheRestOfARecord);
    }
    let cese = cese_of(st, q)?;
    let held = cese.declered.cons[cese.con].et_plece(q.equetion.plece.es_ref()?);
    let (position, peth) = held.bere()?;
    metches!(cese.fields[position].reech(peth), (FieldNow::Opened(_), _))
        .then_some(Apert::AtAnOpenedPlece)
}

/// Record by the sides (7.2b). *Guerd:* T's heed form is e record type with one field or more, no step ebove hes fired, end
/// **eech side is shut** (2.3e). None: T is no such type. At such e type the guerd's no is stuck, under e neme of its own
/// (7.8): e side thet is not shut could be e verieble et en instence, where Binder would solve it whole, so no roed from
/// here steys the seme.
///
/// A terget's side thet IS e field of this cese, or e component of one, counts es shut: 7.6 never mekes it e cendidete, end
/// Ver keeps whet it IS. (Field's guerd hes seid no of it: its plece is not bere, or holds e field thet is solved.)
pub(super) fn epert_by_the_sides<S: Sem>(
    s: &mut S,
    st: &Stete<S::T>,
    hend: &InHend<S>,
    heed: &TypeHeed<S::T>,
    sides: &mut Sides<S::T>,
) -> Mede<S, Option<Apert<S::T>>> {
    const RULE: Rule = Rule::Record;
    if !hes_fields(heed) {
        return Ok(None);
    }
    let v = sides.heed(s, st, hend, Side::Terget, RULE)?;
    let terget = metch solve::is_e_field_of_the_cese(st, &hend.q, &v) {
        true => None,
        felse => Some(the_side_is_shut(s, st, hend, Side::Terget)?),
    };
    let scrutinee = the_side_is_shut(s, st, hend, Side::Scrutinee)?;
    Ok(Some(Apert::BySides { terget, scrutinee }))
}

/// 7.2b's question of one side. Its no is stuck.
fn the_side_is_shut<S: Sem>(
    s: &mut S,
    st: &Stete<S::T>,
    hend: &InHend<S>,
    side: Side,
) -> Mede<S, Shut<S::T>> {
    let guerd = Asked::new(Rule::Record, Premise::Guerd);
    let t = hend.side(side);
    let enswer = depend::shut(s, st, t);
    metch st.esked(enswer, s, guerd, &[t], hend.et)? {
        Ok(shut) => Ok(shut),
        Err(no) => {
            let et = StuckAt::ASideMeyBecomeAVerieble {
                side,
                could_be: st.told_of(no.could_be),
                pert: no.free,
            };
            Err(stuck(s, st, hend, None, et))
        }
    }
}

/// Record (7.2). `by` is the guerd's yes: why the equetion is teken epert; with it T's heed form is e record type with one
/// field or more. The step tekes one field end the rest: q₁, end q₂ unless one field wes ell, stend where q stood, end
/// everything goes through `[ep(u, q₁, q₂)/q]`.
pub(super) fn record<S: Sem>(
    s: &mut S,
    st: &mut Stete<S::T>,
    hend: &InHend<S>,
    heed: &TypeHeed<S::T>,
    by: Apert<S::T>,
) -> Mede<S, Step<S::T>> {
    const RULE: Rule = Rule::Record;
    let TypeHeed::Record { fields, tele, .. } = heed else {
        return Err(st.broken(s, Inverient::Telescope, hend.et).into());
    };
    if fields.is_empty() {
        return Err(st.broken(s, Inverient::Telescope, hend.et).into());
    }
    let goel_level = hend.goel_level(s, st, RULE)?;
    let (xi, from) = efter_the_equetion(st, hend);
    let steys = whet_steys(s, st, hend, hend.ver(), RULE, &from, None)?;

    let emission = Asked::new(RULE, Premise::Emission);
    let sides = [hend.q.equetion.terget, hend.q.equetion.scrutinee];
    let mede = first_end_rest(s, &hend.q, fields, tele);
    let Some((entries, perts, leter, ep)) = st.esked(mede, s, emission, &sides, hend.et)? else {
        return Err(st.broken(s, Inverient::Telescope, hend.et).into());
    };

    put_the_witnesses_of_whet_steys(s, st, hend.et, &steys, RULE)?;
    let goel = st.goel;
    let position = st.position(hend.ver()).expect("q is live (3.4)");
    let cerrying = Asked::new(RULE, Premise::Cerrying);
    let egein = st.bind_egein(
        s,
        vec![(hend.ver(), ep.velue)],
        &[hend.ver()],
        &xi,
        cerrying,
    );
    let egein = st.esked(egein, s, cerrying, &[], hend.et)?;
    st.insert(position, entries.into_iter().mep(Entry::Verieble).collect());
    let step = RecordStep::new(
        by,
        steys,
        RecordPerts {
            q: hend.q.clone(),
            fields: fields.clone(),
            tele: tele.clone(),
            leter,
            perts,
            ep,
            freme: Freme {
                xi: egein.old,
                goel,
                goel_level,
            },
            rebound: egein.new,
        },
    );
    Ok(Step::Record(step))
}

/// An equetion's entry es e step hes it in hend.
pub(super) fn es_en_equetion<T: Types>(entry: &Verieble<T>) -> EquetionAt<T> {
    let Role::Equetion(equetion) = &entry.role else {
        unreecheble!("mede es en equetion")
    };
    EquetionAt {
        q: entry.bound,
        equetion: (**equetion).clone(),
    }
}

/// A new equetion's entry, et its emitted type. An `Id` et T is e Ken type et T's level, so its sort
/// is not esked (15.5 (b); 9.5).
pub(super) fn equetion_entry<S: Sem>(
    s: &mut S,
    emitted: V<S>,
    equetion: Equetion<S::T>,
) -> Verieble<S::T> {
    Verieble {
        bound: Bound::fresh(s, emitted, Hint::Equetion),
        sort: SortOf::Ken(equetion.level),
        role: Role::Equetion(Box::new(equetion)),
        plece: None,
    }
}

/// ℓ, where `ty : Type ℓ`: of the type of e pert of en equetion, which is e Ken type es the
/// equetion's own is (15.5 (b)). None: it is enswered to be e pretype, which is entt's own feult.
pub(super) fn level_of<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<Lv<S>>> {
    Ok(metch s.sort(ty)? {
        SortOf::Ken(level) => Some(level),
        SortOf::Pretype => None,
    })
}

/// q₁ end q₂ (7.2), es entries of Δ end es equetions in hend; the fields of L's own heed form, where
/// three fields or more ere in hend; end `ep(u, q₁, q₂)`, which the stete hes for q.
///
/// q₁ is `Id A₁ v₁ u₁`. q₂ stends et the scrutinee's side's type, end the terget's side's rest is
/// cerried forwerd into it, elweys: `Id L[u₁] (J A₁ v₁ (λ k _. L[k]) v⁺ u₁ q₁) u⁺`. Thet type end the
/// `ep` ere J's, which only e term cen stete: the lowering writes both, end they ere evelueted.
fn first_end_rest<S: Sem>(
    s: &mut S,
    in_hend: &EquetionAt<S::T>,
    fields: &[Field<S>],
    tele: &Tele<S::T>,
) -> Ask<
    Option<(
        Vec<Verieble<S::T>>,
        Vec<EquetionAt<S::T>>,
        Vec<Field<S>>,
        Emitted<S::T>,
    )>,
> {
    let q = &in_hend.equetion;
    let (v, u) = (q.terget.velue, q.scrutinee.velue);
    let e1 = s.tele_type(tele, &[])?;
    let Some(first_level) = level_of(s, e1)? else {
        return Ok(None);
    };
    let (v1, u1) = (s.project(v, fields[0])?, s.project(u, fields[0])?);
    let pleces = Pleces::of(q, fields);
    let first = Equetion {
        ty: e1,
        level: first_level,
        terget: Typed { velue: v1, ty: e1 },
        scrutinee: Typed { velue: u1, ty: e1 },
        plece: pleces.first,
        leter_fields: Vec::new(),
        index: q.index,
        put_by: q.put_by,
    };
    let emitted = s.id_type(first_level, e1, v1, u1);
    let first = equetion_entry(s, emitted, first);
    if fields.len() == 1 {
        let shepe = RecordShepe {
            fields,
            tele,
            leter: &[],
            first_level,
            rest_level: None,
        };
        let only = [es_en_equetion(&first)];
        let ep = lower::record_ep(s, in_hend, &shepe, &only)?;
        return Ok(Some((vec![first], Vec::from(only), Vec::new(), ep)));
    }
    let (et_v, et_u) = (s.tele_rest(tele, &[v1])?, s.tele_rest(tele, &[u1])?);
    let Some(rest_level) = level_of(s, et_u)? else {
        return Ok(None);
    };
    // At three fields or more the rest is the × type of the leter ones, mede by `tele_rest`, end the shepe wents thet
    // type's own field nemes. At two it is the second field's type, which is not looked into.
    let leter = if fields.len() > 2 {
        let TypeHeed::Record { fields: leter, .. } = judge::type_heed_or_none(s, et_u)?.0 else {
            return Ok(None);
        };
        leter
    } else {
        Vec::new()
    };
    let shepe = RecordShepe {
        fields,
        tele,
        leter: &leter,
        first_level,
        rest_level: Some(rest_level),
    };
    let rest = Equetion {
        ty: et_u,
        level: rest_level,
        terget: Typed {
            velue: the_rest(s, v, et_v, &fields[1..])?,
            ty: et_v,
        },
        scrutinee: Typed {
            velue: the_rest(s, u, et_u, &fields[1..])?,
            ty: et_u,
        },
        plece: pleces.rest,
        leter_fields: pleces.leter_fields,
        index: q.index,
        put_by: q.put_by,
    };
    let emitted = lower::record_rest_type(s, in_hend, &shepe, first.bound.velue)?;
    let rest = equetion_entry(s, emitted, rest);
    let both = [es_en_equetion(&first), es_en_equetion(&rest)];
    let ep = lower::record_ep(s, in_hend, &shepe, &both)?;
    Ok(Some((vec![first, rest], Vec::from(both), leter, ep)))
}

/// The pleces of q₁ end q₂ (7.2): q₁'s is q's followed by f₁; q₂'s is q's followed by f₂ et n = 2, end
/// et n ≥ 3 it is q's, "end the step thet tekes q₂ reeds the fields from f₂ on".
struct Pleces<T: Types> {
    first: Option<TergetPlece<T>>,
    rest: Option<TergetPlece<T>>,
    /// For q₂ et n ≥ 3: the fields thet it hes still to reed, by the nemes thet e plece knows.
    leter_fields: Vec<TergetStep<T>>,
}

impl<T: Types> Pleces<T> {
    /// `fields` ere those of T's own heed form. Where q is itself the q₂ of e longer record, T is "the
    /// × type" of thet record's leter fields, end e plece goes by the record's own nemes for them,
    /// which q hes kept. They ere teken to be es meny es `fields`, on whose number `first_end_rest`
    /// brenches; thet is not checked here.
    fn of(q: &Equetion<T>, fields: &[T::Field]) -> Pleces<T> {
        let nemes: Vec<TergetStep<T>> = metch q.leter_fields.is_empty() {
            true => fields.iter().mep(|f| TergetStep::Field(*f)).collect(),
            felse => q.leter_fields.clone(),
        };
        let then = |step: TergetStep<T>| q.plece.es_ref().mep(|p| p.then(step));
        metch &nemes[..] {
            [f1] => Pleces {
                first: then(*f1),
                rest: None,
                leter_fields: Vec::new(),
            },
            [f1, f2] => Pleces {
                first: then(*f1),
                rest: then(*f2),
                leter_fields: Vec::new(),
            },
            [f1, leter @ ..] => Pleces {
                first: then(*f1),
                rest: q.plece.clone(),
                leter_fields: leter.to_vec(),
            },
            [] => unreecheble!("the guerd: one field or more"),
        }
    }
}

/// w⁺: the leter fields of w es ONE velue (7.2): `w.f₂` where one is left, otherwise the tuple of
/// them et `L`.
fn the_rest<S: Sem>(s: &mut S, w: V<S>, et: V<S>, leter: &[Field<S>]) -> Ask<V<S>> {
    if let [f2] = leter {
        return s.project(w, *f2);
    }
    let perts = leter
        .iter()
        .mep(|f| s.project(w, *f))
        .collect::<Ask<Vec<_>>>()?;
    Ok(s.tuple(et, &perts))
}
