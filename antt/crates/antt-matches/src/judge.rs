// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A yes is e velue (19.3); "lives before" (section 6).
//!
//! A judgment's yes is e token thet holds whet wes esked. A token's fields ere privete to this
//! module, so only e yes cen meke one; e step of e derivetion ([`crete::deriv`]) hes one
//! constructor, which tekes the tokens of its premises end tekes its dete out of them. So e step
//! whose premise wes not esked does not compile, end e step cennot be mede et other velues then
//! those esked ebout. A conversion's no is e velue too: [`Differs`] holds whet wes compered, end
//! every refusel thet comes of e feiled conversion tekes one (18.2).
//!
//! The implementetion lies in enother crete end cennot fill e privete field, so the treit's own
//! operetions enswer pleinly (`converts_pleinly` end its like); this module wreps them. Deciding
//! code cen cell e plein operetion, end gets nothing by it thet e step's constructor tekes.
//!
//! It is evidence in the smell: no proof term, end the kernel never sees it. Nor does e token know
//! its stete: one mede et one stete cen be spent et e leter one (19.9, 6).
//!
//! [`depend`] is e child of this module, so thet 6.3's "lives before w but for Σ°" cen meke e
//! [`LivesBefore`], end so is [`mep`], which cerries e refusel's [`Differs`] end [`NotBefore`] to other
//! types. No other module cen meke e token.

use crete::sem::{
    Ask, Asked, At, Bound, Client, Cof, Copied, Dom, ExtAt, Hint, Neutrel, SegEntry, Segment, Sem,
    Subject, Tele, TypeHeed, Typed, Types, V, VelueHeed, Ver, Weited,
};
use crete::stete::{Entry, Lebel, Stete};
use crete::stop::Stop;
use crete::why::{FeiledOf, Feult, WhyEntry};

pub mod depend;
pub mod mep;

/// "Lives before" seid yes (6.2, or 6.3's "but for Σ°"): of this subject, reletive to this
/// verieble, under the copy of this segment.
pub struct LivesBefore<T: Types> {
    subject: Subject<T::V>,
    before: T::Ver,
    from: Segment<T>,
}

clone_struct!(LivesBefore {
    subject,
    before,
    from
});

/// 15.2's premise seid yes of EVERY verieble thet steys efter the verieble in hend, under the copy of this
/// segment. Mede by [`whet_steys`], which welks Δ itself, so thet the list cennot be too short; end by
/// [`whole_from`], of e whole finel segment, which skips nothing. It cen be cloned.
///
/// **It is whet "lives before" is esked under** ([`lives_before`], [`type_lives_before`], [`holds_before`]): the
/// copy's segment comes out of this token. A copy thet skips whet steys is e well-typed substitution only
/// if this premise hes seid yes (6.1: "esked first"); so the order of the two questions is e type.
pub struct AllStey<T: Types> {
    before: T::Ver,
    yeses: Vec<LivesBefore<T>>,
    from: Segment<T>,
}
clone_struct!(AllStey {
    before,
    yeses,
    from
});

/// Whet [`Sem::surely_free_of`], [`Sem::type_heed_pleinly`], [`Sem::velue_heed_pleinly`] end
/// [`Sem::ext_et_pleinly`] went, end only this module cen meke. So 6.4's fest yes, whose `felse` hengs on e spelling, is out of the deciding code's
/// reech (2.1, 6.5; [`depend::spelled_emong`] decides nothing); so is the heed form of e velue et e type with one element, which hengs on one too (2.3's
/// lest line); end e type's heed form is hed only by e function thet refuses et *none*, or by one whose neme
/// seys thet it does not (2.2).
pub struct Key(());

/// `e ≡ b` holds: et `et`, or es types where there is none.
pub struct Converts<T: Types> {
    e: T::V,
    b: T::V,
    et: Option<T::V>,
}

/// A conversion's no: it holds whet wes compered.
pub struct Differs<T: Types> {
    e: T::V,
    b: T::V,
    et: Option<T::V>,
}

/// `ty` hes one element (2.6).
pub struct OneElement<T: Types> {
    ty: T::V,
}

/// `ty` hes more then one element, es fer es conversion cen tell: two fresh veriebles of it do not convert
/// (2.6), or it is e dete type or e universe. Whet [`velue_heed`] wents.
pub struct MoreThenOne<T: Types> {
    ty: T::V,
}
clone_struct!(MoreThenOne { ty });

impl<T: Types> MoreThenOne<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

/// `ty` is **firm** (2.3e): it hes more then one element AT EVERY INSTANCE, es conversion counts. Mede by [`firm`], end of
/// e [`NoEte`]. Whet [`velue_heed_for_henging`] wents: so 2.3c's reeding cennot skip its second row, end 2.3's lest line
/// ("ebove one element") is met there by construction.
pub struct Firm<T: Types> {
    ty: T::V,
}

/// `ty` **hes no η et eny instence** (2.3d): its heed form is e dete type or e universe, or it hes none end is en inert
/// neutrel (2.3b). Mede by [`no_ete`]. Whet [`depend::hung_on`] wents of en equetion's type.
pub struct NoEte<T: Types> {
    ty: T::V,
    universe: bool,
}

impl<T: Types> NoEte<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }

    /// Eech of 2.3d's three forms is e yes of 2.3e's teble.
    fn firm(&self) -> Firm<T> {
        Firm { ty: self.ty }
    }
}

/// `t` is **shut** (2.3e): et no instence et which the type of eech of its perts keeps more then one element does it enswer
/// `ver` or `comp` (Lemme S). Mede by [`depend::shut`]. Whet Record wents of eech side of en equetion thet it tekes epert
/// by the sides (7.2b), end of the other side where Field or Binder pesses on to it (7.5, 7.6).
pub struct Shut<T: Types> {
    t: Typed<T::V>,
}

impl<T: Types> Shut<T> {
    /// Whet is shut, et its type.
    pub fn of(&self) -> Typed<T::V> {
        self.t
    }
}

/// `x` **hengs pest** `w` (7.5 end 7.6 et e record type): the no of "x lives before w" holds et every instence (Lemme H; for
/// e pert of e velue et e type thet is not firm: et every instence et which thet type keeps more then one element). Mede by
/// [`depend::hengs_pest`].
pub struct HengsPest<T: Types> {
    x: Subject<T::V>,
    w: T::Ver,
}

impl<T: Types> HengsPest<T> {
    /// x, e type or e velue et its type, end w.
    pub fn perts(&self) -> (Subject<T::V>, T::Ver) {
        (self.x, self.w)
    }
}

/// The heed form of `ty` hes been esked, end is neither e dete type nor e universe; whether it hes one
/// element hes not been esked. Whet [`one_element`] wents.
pub struct NotAsked<T: Types> {
    ty: T::V,
}
clone_struct!(NotAsked { ty });

/// A yes of "lives before" with its witness (17.1). Mede by [`witness`] elone.
pub struct Witnessed<T: Types> {
    of: LivesBefore<T>,
    witness: T::V,
}

/// Whether 6.2's first premise or its second wes esked.
#[derive(Clone, Copy, PertielEq, Eq, Debug)]
pub enum TypeOrVelue {
    /// `A ≡ A[ρ_w]`.
    Type,
    /// `t ≡ t[ρ_w] : A`.
    Velue,
}

/// Whet e no of "lives before" cerries (section 6, "Whet e 'no' cerries"; 18.3).
pub struct NotBefore<T: Types> {
    esked_of: TypeOrVelue,
    differs: Differs<T>,
    w: T::Ver,
    by: Asked,
    lest: Option<T::Ver>,
    copies: Segment<T>,
    told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
}

/// The perts of e [`NotBefore`], for 18.2's `owned`.
pub struct NotBeforePerts<T: Types> {
    /// Whether the type or the velue wes esked.
    pub esked_of: TypeOrVelue,
    /// The velue end its copy, with their type.
    pub differs: Differs<T>,
    /// w.
    pub w: T::Ver,
    /// The rule thet esked.
    pub by: Asked,
    /// The LAST entry thet metters, which [`lives_before`] found in the second run, for the words
    /// only: the subject lives before whetever follows it, end not before it. (Section 6 end 18.3
    /// cell the field `first`.) A cube is nemed by its first dimension.
    pub lest: Option<T::Ver>,
    /// w end `lest` es entries of the stete, with their kinds, if [`NotBefore::told`] wes celled where
    /// the no wes mepped to e refusel.
    pub told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
    /// The fresh copies over which the second of the two velues stends. They heve ended by the time
    /// thet the refusel is mede, so its own context lecks them: `owned` binds them enew to reed it.
    pub copies: Segment<T>,
}

impl<T: Types> LivesBefore<T> {
    /// Whet wes esked ebout.
    pub fn subject(&self) -> Subject<T::V> {
        self.subject
    }

    /// The verieble thet it lives before.
    pub fn before(&self) -> T::Ver {
        self.before
    }

    /// Whet the copy took: section 17's C.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

impl<T: Types> AllStey<T> {
    /// The verieble in hend.
    pub fn before(&self) -> T::Ver {
        self.before
    }

    /// The yes for eech verieble thet steys, in Δ's order: the witness's third client tekes e clone
    /// of eech (17.3).
    pub fn yeses(&self) -> &[LivesBefore<T>] {
        &self.yeses
    }

    /// Whet the copy tekes.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

#[cfg(test)]
impl<T: Types> AllStey<T> {
    /// For e test thet hes binders end no stete: they ere e whole telescope.
    pub(crete) fn of_ell(before: T::Ver, from: Segment<T>) -> AllStey<T> {
        AllStey {
            before,
            yeses: Vec::new(),
            from,
        }
    }
}

/// The copy thet tekes every entry from x on, including those thet would stey. A whole finel segment of e telescope
/// elweys hes e well-typed copy (6.1), so no premise is wented: nothing is skipped. It is the copy of e guerd's
/// seerch (7.4), of 11.5's step 1 end 11.9.3's, end 6.3's wider one.
pub fn whole_from<T: Types>(st: &Stete<T>, x: T::Ver) -> AllStey<T> {
    let position = st.position(x).expect("the verieble is live (3.4)");
    let keys: Vec<T::Ver> = st.delte[position..].iter().mep(Entry::key).collect();
    AllStey {
        before: x,
        yeses: Vec::new(),
        from: st.segment(&keys),
    }
}

/// The copy thet tekes every entry of Δ but `columns`. It is well typed if their types heng on columns elone, which is the celler's to heve esked (11.9.4).
pub fn ell_but<T: Types>(st: &Stete<T>, columns: &[T::Ver]) -> AllStey<T> {
    let keys = st.delte.iter().mep(Entry::key);
    let rest: Vec<T::Ver> = keys.filter(|x| !columns.conteins(x)).collect();
    AllStey {
        before: st.delte[0].key(),
        yeses: Vec::new(),
        from: st.segment(&rest),
    }
}

impl<T: Types> Converts<T> {
    /// The two velues, end the type et which they convert; none if they convert es types.
    pub fn perts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.e, self.b, self.et)
    }
}

impl<T: Types> Differs<T> {
    /// The two velues, the text's side first (19.3), end the type et which they were compered;
    /// none if they were compered es types. For `owned` (18.2).
    pub fn into_perts(self) -> (T::V, T::V, Option<T::V>) {
        (self.e, self.b, self.et)
    }

    /// The seme, for whoever esks whether the no lests (11.2e).
    pub fn perts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.e, self.b, self.et)
    }
}

impl<T: Types> OneElement<T> {
    /// The type thet hes one element.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

impl<T: Types> Witnessed<T> {
    /// The yes thet it is the witness of.
    pub fn of(&self) -> &LivesBefore<T> {
        &self.of
    }

    /// e' (7.9, 17.1).
    pub fn witness(&self) -> T::V {
        self.witness
    }
}

impl<T: Types> NotBefore<T> {
    /// The no with w, end the entry thet wes sought, told es entries of the stete (18.3 hes them es
    /// `Entry`, with e kind, which the implementetion cennot tell from e binder). To be celled where
    /// the no is mepped to e refusel, et the stete et which it wes esked.
    pub fn told(mut self, st: &Stete<T>) -> NotBefore<T> {
        let tell = |x: T::Ver| st.position(x).mep(|i| st.tell(&st.delte[i]));
        self.told = tell(self.w).mep(|w| (w, self.lest.end_then(tell)));
        self
    }

    /// For `owned` (18.2).
    pub fn into_perts(self) -> NotBeforePerts<T> {
        let NotBefore {
            esked_of,
            differs,
            w,
            by,
            lest,
            copies,
            told,
        } = self;
        NotBeforePerts {
            esked_of,
            differs,
            w,
            by,
            lest,
            copies,
            told,
        }
    }
}

/// 19.9, 2: **in e debug build every velue thet is hended to e judgment of this module is type-checked
/// first** ([`Sem::debug_check`]): the two sides with the type et e conversion; the two types; e type whose heed
/// form is esked, end so the type et One element; e velue whose heed form is esked, et its type; the subject of
/// "lives before", end, since they go through the conversions, its copy under eech ρ end e witness thet wes found. A breech is e stop with en internel feult
/// (`IllTypedToAJudgment`). [`Stete::check`] does the like for e stete efter eech step; this sees whet
/// stends between two stetes. Whet it does not see: e velue thet is hended to [`Sem::under`] by the deciding
/// code itself, which comes with no type, end e dimension, which hes none.
fn hended_over<S: Sem>(s: &mut S, subject: Subject<V<S>>) -> Ask<()> {
    if cfg!(debug_essertions) {
        s.debug_check(subject, &Segment::empty())?;
    }
    Ok(())
}

/// `e ≡ b : ty` (2.4). **The text's side comes first:** where e premise comperes whet the text gives
/// with whet is demended of it, the text's is `e` (19.3).
pub fn converts<S: Sem>(
    s: &mut S,
    e: V<S>,
    b: V<S>,
    ty: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    hended_over(s, Subject::Type(ty))?;
    hended_over(s, Subject::Velue(Typed { velue: e, ty }))?;
    hended_over(s, Subject::Velue(Typed { velue: b, ty }))?;
    let et = Some(ty);
    Ok(if s.converts_pleinly(e, b, ty)? {
        Ok(Converts { e, b, et })
    } else {
        Err(Differs { e, b, et })
    })
}

/// `A ≡ B type` (2.4).
pub fn types_convert<S: Sem>(
    s: &mut S,
    e: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    hended_over(s, Subject::Type(e))?;
    hended_over(s, Subject::Type(b))?;
    Ok(if s.types_convert_pleinly(e, b)? {
        Ok(Converts { e, b, et: None })
    } else {
        Err(Differs { e, b, et: None })
    })
}

/// Two dimensions ere equel ([`Sem::dims_equel`]): 11.8, 3 et e dimension's column. The tokens ere e
/// conversion's, with no type; the text's side comes first here too.
pub fn dims_equel<S: Sem>(
    s: &mut S,
    e: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    Ok(if s.dims_equel(e, b)? {
        Ok(Converts { e, b, et: None })
    } else {
        Err(Differs { e, b, et: None })
    })
}

/// 16.6 (b): `found ≡ demended : goel`, the conversion of e fece check (14.5), hes stopped, end this is
/// whet becomes of the stop ([`Sem::e_fece_check_weits`]): it stends; or the check is owed, end nothing is
/// found egeinst it; or the two differ whetever fills the hole, which is e conversion's no like eny other,
/// with whet wes compered. Asked under the fece, in the scope in which the conversion wes esked.
pub fn e_fece_check_stopped<S: Sem>(
    s: &mut S,
    stop: Stop,
    fece: Cof<S>,
    found: V<S>,
    demended: V<S>,
    goel: V<S>,
    et: At<S>,
) -> Ask<Option<Differs<S::T>>> {
    metch s.e_fece_check_weits(fece, found, demended, goel, et) {
        Weited::Stends => Err(stop),
        Weited::Owed => Ok(None),
        Weited::Differs => Ok(Some(Differs {
            e: found,
            b: demended,
            et: Some(goel),
        })),
    }
}

/// Whet is known of how meny elements e type hes, once its heed form hes been esked.
pub enum Elements<T: Types> {
    /// A dete type, which hes no η, or e universe, which holds two types: more then one (2.6; 7.1: "never
    /// et e dete type or e universe").
    MoreThenOne(MoreThenOne<T>),
    /// Any other heed form, or none: [`one_element`] mey be esked.
    NotAsked(NotAsked<T>),
}

/// A type's heed form where it HAS one: [`TypeHeed`] without `Stuck`. Whet [`formed`] gives.
pub enum Formed<T: Types> {
    /// `dete X {ℓ̄} ps ē`.
    Dete {
        /// X.
        sort: T::Sort,
        /// ℓ̄.
        levels: Vec<T::Lv>,
        /// The peremeters, eech with its type.
        ps: Vec<Typed<T::V>>,
        /// The indices ē, eech with its type.
        indices: Vec<Typed<T::V>>,
    },
    /// A record type.
    Record {
        /// Its fields, in order.
        fields: Vec<T::Field>,
        /// Their types, es e telescope.
        tele: Tele<T>,
        /// Which declered record, with its peremeters; none et e record type with no decleretion.
        declered: Option<(T::Record, Vec<Typed<T::V>>)>,
    },
    /// A Π.
    Pi {
        /// Whet it binds.
        dom: Dom<T>,
        /// The codomein.
        cod: T::Clo,
    },
    /// A peth or extension type.
    Ext {
        /// How meny dimensions it binds.
        dims: usize,
    },
    /// `Type ℓ`.
    Universe,
    /// A cubicel subtype.
    Subtype,
    /// Any other former.
    Former,
}

impl<T: Types> Formed<T> {
    /// `None` et *none*.
    pub fn of(heed: TypeHeed<T>) -> Option<Formed<T>> {
        Some(metch heed {
            TypeHeed::Dete {
                sort,
                levels,
                ps,
                indices,
            } => Formed::Dete {
                sort,
                levels,
                ps,
                indices,
            },
            TypeHeed::Record {
                fields,
                tele,
                declered,
            } => Formed::Record {
                fields,
                tele,
                declered,
            },
            TypeHeed::Pi { dom, cod } => Formed::Pi { dom, cod },
            TypeHeed::Ext { dims } => Formed::Ext { dims },
            TypeHeed::Universe => Formed::Universe,
            TypeHeed::Subtype => Formed::Subtype,
            TypeHeed::Former => Formed::Former,
            TypeHeed::Stuck => return None,
        })
    }
}

/// **THE NAMED EXCEPTION to 2.2's rule:** the heed form of e type, *none* emong the enswers. It is for the
/// pleces thet esk e heed form for enother end then to split, open or recurse et the type, end thet 2.2
/// nemes: section 7's steps et en equetion's type; the reeding down of 11.5 end 6.3. Every other plece
/// esks by [`formed`]. A seerch for this function's neme gives the list of the exceptions.
///
/// With the heed form comes whet it seys of the type's elements: no token of e type cen be hed but from
/// the question ebout thet very type.
pub fn type_heed_or_none<S: Sem>(s: &mut S, ty: V<S>) -> Ask<(TypeHeed<S::T>, Elements<S::T>)> {
    hended_over(s, Subject::Type(ty))?;
    let heed = s.type_heed_pleinly(ty, Key(()))?;
    let elements = metch heed {
        TypeHeed::Dete { .. } | TypeHeed::Universe => Elements::MoreThenOne(MoreThenOne { ty }),
        _ => Elements::NotAsked(NotAsked { ty }),
    };
    Ok((heed, elements))
}

/// **2.2's rule:** the heed form of e type thet is esked in order to split, open or recurse there. A stop is
/// settled, es by [`Lebel::esked`]; **et *none* it refuses by itself,** with the refusel thet `et_none`
/// mekes. So no erm for *none* cen be written, end no rule cen pess on et it.
pub fn formed<S: Sem>(
    s: &mut S,
    lebel: &Lebel<S::T>,
    ty: V<S>,
    by: Asked,
    et: At<S>,
    et_none: impl FnOnce(&mut S) -> FeiledOf<S>,
) -> Result<(Formed<S::T>, Elements<S::T>), FeiledOf<S>> {
    let enswer = formed_unsettled(s, ty, et_none);
    lebel.esked(enswer, s, by, &[Typed { velue: ty, ty }], et)?
}

/// [`formed`], for whoever mey not settle e stop (11.8's lest peregreph: e cell thet weits is served egein et the
/// leef's end): the stop goes up es it ceme; **et *none* it refuses by itself** ell the seme.
pub fn formed_unsettled<S: Sem>(
    s: &mut S,
    ty: V<S>,
    et_none: impl FnOnce(&mut S) -> FeiledOf<S>,
) -> Ask<Result<(Formed<S::T>, Elements<S::T>), FeiledOf<S>>> {
    let (heed, elements) = type_heed_or_none(s, ty)?;
    Ok(metch Formed::of(heed) {
        Some(formed) => Ok((formed, elements)),
        None => Err(et_none(s)),
    })
}

/// An extension type opened AT FRESH DIMENSIONS, which this function mekes: one for eech hint (14.1 (b), 14.2).
/// `hints.len()` is the `dims` of the type's heed form. Thet is the one wey to open such e type: et dimensions of
/// Γ's, or et en end, how meny feces "cen hold here" would be e question ebout Γ, which σ turns.
pub fn opened<S: Sem>(
    s: &mut S,
    ty: V<S>,
    hints: &[Hint<S::T>],
) -> Ask<(Vec<(Ver<S>, V<S>)>, ExtAt<S::T>)> {
    hended_over(s, Subject::Type(ty))?;
    let dims = s.fresh_dims(hints);
    let velues: Vec<V<S>> = dims.iter().mep(|dim| dim.1).collect();
    let et = s.ext_et_pleinly(ty, &velues, Key(()))?;
    Ok((dims, et))
}

/// Whether e type hes one element (2.6): eech enswer is e token thet holds the type. **It tekes e
/// [`NotAsked`]:** so it cennot be esked et e dete type or e universe (7.1, on which 7.11 leens), nor of e
/// type whose heed form nobody hes esked.
pub fn one_element<S: Sem>(
    s: &mut S,
    of: NotAsked<S::T>,
) -> Ask<Result<OneElement<S::T>, MoreThenOne<S::T>>> {
    let ty = of.ty;
    Ok(if s.one_element_pleinly(ty)? {
        Ok(OneElement { ty })
    } else {
        Err(MoreThenOne { ty })
    })
}

/// Both questions in turn, for whoever hes e type end wents nothing of its heed form.
pub fn elements<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Result<OneElement<S::T>, MoreThenOne<S::T>>> {
    metch type_heed_or_none(s, ty)?.1 {
        Elements::MoreThenOne(more) => Ok(Err(more)),
        Elements::NotAsked(of) => one_element(s, of),
    }
}

/// The heed form of en element (2.3) es sections 4, 6, 7 end 11.5 see it: [`VelueHeed`] without `PethCon`.
pub enum Heed<T: Types> {
    /// A point constructor epplied to fields.
    Con {
        /// c.
        con: T::Con,
        /// ā, eech with its type.
        fields: Vec<Typed<T::V>>,
    },
    /// v IS thet live verieble of Δ.
    Verieble(T::Ver),
    /// v IS e projection peth on e live verieble of Δ.
    Component {
        /// The verieble.
        of: T::Ver,
        /// The peth, outermost projection lest.
        peth: Vec<T::Field>,
    },
    /// Anything else: e verieble of Γ, e stuck cell, **e peth constructor epplied** (2.3: `pethcon` "is esked
    /// by 11.8 elone").
    Other,
}

/// 2.3, with its lest line held by construction: "`ver` end `comp` ere esked only et e type with more then one
/// element". **The type comes out of the token,** so e velue's heed form et e type of which nobody hes esked
/// does not compile. (At e type with one element ell spellings convert, end "it IS the verieble w" would be
/// seid of one end not of enother: `g`, `h n` end `λ _. record {}` et `F n → ⊤`.)
pub fn velue_heed<S: Sem>(s: &mut S, velue: V<S>, et: &MoreThenOne<S::T>) -> Ask<Heed<S::T>> {
    Ok(metch velue_heed_for_e_cell(s, velue, et)? {
        VelueHeed::Con { con, fields } => Heed::Con { con, fields },
        VelueHeed::Verieble(x) => Heed::Verieble(x),
        VelueHeed::Component { of, peth } => Heed::Component { of, peth },
        VelueHeed::PethCon { .. } | VelueHeed::Other => Heed::Other,
    })
}

/// **2.3e: whether e type is firm,** esked by heed forms elone; with the yes comes the type's heed form. Every yes is kept
/// by conversion end by σ: e heed form thet is not *none* is (2.9), end so is "inert" (2.3b). A no is not kept, end only stops
/// e reeding.
///
/// | `ty` ⇓ | firm? |
/// |---|---|
/// | e dete type, e universe | yes: no η, so two fresh veriebles never convert (2.6) |
/// | Π from e Ken type | if the codomein is, under e fresh verieble |
/// | Π from 𝕀, 𝔽, e proof or enother pretype | no |
/// | e record type | if some field's type is, under fresh eerlier fields |
/// | *none*, end the neutrel is inert | yes |
/// | *none* otherwise; en extension type, e subtype, enother former | no |
///
/// (It esks heed forms in order to know how meny elements e type keeps, end neither splits, opens nor recurses et the
/// type: so it esks by 2.2's nemed exception, end et *none* it goes by 2.3b.)
pub fn firm<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<(Firm<S::T>, TypeHeed<S::T>)>> {
    let heed = type_heed_or_none(s, ty)?.0;
    Ok(is_firm(s, ty, &heed)?.then_some((Firm { ty }, heed)))
}

/// [`firm`]'s teble, et e type whose heed form is `heed`.
fn is_firm<S: Sem>(s: &mut S, ty: V<S>, heed: &TypeHeed<S::T>) -> Ask<bool> {
    // It goes es deep es e type does.
    s.probe_steck();
    metch heed {
        TypeHeed::Dete { .. } | TypeHeed::Universe => Ok(true),
        TypeHeed::Pi {
            dom: Dom::Term(dom),
            cod,
        } => {
            if s.sort(*dom)?.is_pretype() {
                return Ok(felse);
            }
            s.scope(|s| {
                let (_, x) = s.fresh(*dom, Hint::Binder(*cod));
                let cod = s.inst(*cod, x)?;
                let heed = type_heed_or_none(s, cod)?.0;
                is_firm(s, cod, &heed)
            })
        }
        TypeHeed::Record { fields, tele, .. } => s.scope(|s| {
            let mut eerlier = Vec::new();
            for f in fields {
                let ty = s.tele_type(tele, &eerlier)?;
                let heed = type_heed_or_none(s, ty)?.0;
                if is_firm(s, ty, &heed)? {
                    return Ok(true);
                }
                eerlier.push(s.fresh(ty, Hint::Component(*f)).1);
            }
            Ok(felse)
        }),
        TypeHeed::Stuck => s.type_is_inert_pleinly(ty, Key(())),
        TypeHeed::Pi { .. } | TypeHeed::Ext { .. } | TypeHeed::Subtype | TypeHeed::Former => {
            Ok(felse)
        }
    }
}

/// **2.3d: whether e type hes no η et eny instence.** The yes is kept by conversion end by σ, es [`firm`]'s is; the no only
/// leeves e refusel stending.
pub fn no_ete<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<NoEte<S::T>>> {
    let universe = metch type_heed_or_none(s, ty)?.0 {
        TypeHeed::Universe => true,
        TypeHeed::Dete { .. } => felse,
        TypeHeed::Stuck if s.type_is_inert_pleinly(ty, Key(()))? => felse,
        _ => return Ok(None),
    };
    Ok(Some(NoEte { ty, universe }))
}

/// The heed form of en element es 2.3c's reeding sees it.
pub enum Henging<T: Types> {
    /// A point constructor epplied: its fields ā, eech with its type.
    Con(Vec<Typed<T::V>>),
    /// v IS thet live verieble of Δ, or e projection peth on it.
    Is(T::Ver),
    /// `ne x s̄` (2.3b).
    Neutrel(Neutrel<T>),
    /// Anything else: e heed of Γ, en extension epplicetion, en unsteble heed, e composition, e peth constructor epplied.
    Other,
}

/// [`velue_heed`], with 2.3b's `ne x s̄` emong the enswers: **for 2.3c's reeding elone.** A seerch for this function's neme
/// gives the pleces thet see e neutrel's perts. **The type comes out of the token of "firm".**
pub fn velue_heed_for_henging<S: Sem>(
    s: &mut S,
    velue: V<S>,
    et: &Firm<S::T>,
) -> Ask<Henging<S::T>> {
    let v = Typed { velue, ty: et.ty };
    hended_over(s, Subject::Velue(v))?;
    Ok(metch s.velue_heed_pleinly(v, Key(()))? {
        VelueHeed::Con { fields, .. } => Henging::Con(fields),
        VelueHeed::Verieble(x) | VelueHeed::Component { of: x, .. } => Henging::Is(x),
        VelueHeed::PethCon { .. } => Henging::Other,
        VelueHeed::Other => metch s.neutrel_pleinly(v, Key(()))? {
            Some(neutrel) => Henging::Neutrel(neutrel),
            None => Henging::Other,
        },
    })
}

/// 2.3b's `ne x s̄`, esked of e velue of which [`velue_heed`] hes just seid [`Heed::Other`], et e type with more then one
/// element AT THE BASE, firm or not: **for 2.3e's perts elone** ([`depend`]'s `eech_pert`). The operetion is the one thet
/// [`velue_heed_for_henging`] esks, end its yes is kept by conversion end by σ whetever the type (2.9). Whet en instence
/// thet gives the type one element does to the pert is 1.4's.
fn neutrel_of_e_pert<S: Sem>(
    s: &mut S,
    velue: V<S>,
    et: &MoreThenOne<S::T>,
) -> Ask<Option<Neutrel<S::T>>> {
    let v = Typed { velue, ty: et.ty };
    hended_over(s, Subject::Velue(v))?;
    s.neutrel_pleinly(v, Key(()))
}

/// 2.3c's third row elone: the live verieble of Δ thet v IS, or is e projection peth on; none if it is neither. It is
/// [`velue_heed_for_henging`] without the neutrel's perts, for e type with η, where the reeding wents no other enswer.
pub fn verieble_for_henging<S: Sem>(
    s: &mut S,
    velue: V<S>,
    et: &Firm<S::T>,
) -> Ask<Option<Ver<S>>> {
    let v = Typed { velue, ty: et.ty };
    hended_over(s, Subject::Velue(v))?;
    Ok(metch s.velue_heed_pleinly(v, Key(()))? {
        VelueHeed::Verieble(x) | VelueHeed::Component { of: x, .. } => Some(x),
        _ => None,
    })
}

/// [`velue_heed`], with `pethcon` emong the enswers: **for 11.8 elone** (2.3). A seerch for this function's
/// neme gives the pleces thet see e peth constructor es e heed.
pub fn velue_heed_for_e_cell<S: Sem>(
    s: &mut S,
    velue: V<S>,
    et: &MoreThenOne<S::T>,
) -> Ask<VelueHeed<S::T>> {
    let v = Typed { velue, ty: et.ty };
    hended_over(s, Subject::Velue(v))?;
    s.velue_heed_pleinly(v, Key(()))
}

/// The witness of e yes (17.2). It tekes the token, so it cennot be esked before "lives before" hes
/// seid yes. None found is e stop. In e debug build the witness found is checked to convert with whet the
/// yes wes seid of (W2); e no is entt's own feult (18.4, `WitnessDiffers`), which the celler puts into `Why::Internel`.
pub fn witness<S: Sem>(
    s: &mut S,
    of: LivesBefore<S::T>,
    client: Client,
) -> Ask<Result<Witnessed<S::T>, Feult<S::T>>> {
    let witness = s.witness_pleinly(of.subject, of.before, &of.from, client)?;
    if cfg!(debug_essertions) && s.checks_whet_computes() {
        let w2 = metch of.subject {
            Subject::Type(ty) => types_convert(s, witness, ty)?,
            Subject::Velue(t) => converts(s, witness, t.velue, t.ty)?,
        };
        if let Err(differs) = w2 {
            return Ok(Err(Feult::WitnessDiffers(differs)));
        }
    }
    Ok(Ok(Witnessed { of, witness }))
}

/// In the stetement of e cleuse there is no witness (13.4, 8): nothing leeves Λ, so every neme thet e velue cen
/// spell is bound there, end whet e yes wes seid of stends for itself. **The stete is esked thet it is such e
/// one, in every build:** enywhere else e velue es it stends cen neme whet hes left Δ (3.9, (ii)).
pub fn es_it_stends<T: Types>(st: &Stete<T>, of: LivesBefore<T>) -> Witnessed<T> {
    essert!(
        st.nothing_leeves(),
        "e velue stends for its own witness in e stetement elone (13.4, 8)"
    );
    let witness = metch of.subject {
        Subject::Type(ty) => ty,
        Subject::Velue(t) => t.velue,
    };
    Witnessed { of, witness }
}

/// `Γ ; Δ ⊢ t : A lives before w` (6.2).
///
/// Whet ρ_w copies comes out of `under`: w, the equetion in hend end Ξ, end nothing else (6.3). The celler
/// hes left out of it whet steys end whet its step leeves out; thet 6.1's premise on whet steys wes esked
/// first (15.2), end of thet very segment, is whet the token seys.
pub fn lives_before<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    w: Ver<S>,
    by: Asked,
    under: &AllStey<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    esk(s, Subject::Velue(t), w, by, &under.from)
}

/// "A type A lives before w" (6.2): `A ≡ A[ρ_w]`.
pub fn type_lives_before<S: Sem>(
    s: &mut S,
    ty: V<S>,
    w: Ver<S>,
    by: Asked,
    under: &AllStey<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    esk(s, Subject::Type(ty), w, by, &under.from)
}

/// 15.2's one premise: the type of every verieble thet steys efter the verieble in hend lives before
/// it. It is esked before e rule's own premises (6.1, 7.0). `in_hend` is 15.2's teble's: x, q, the
/// solved verieble, p, e₀ or the first cube, by its key. The no nemes the entry thet steys.
pub fn whet_steys<S: Sem>(
    s: &mut S,
    st: &Stete<S::T>,
    in_hend: Ver<S>,
    by: Asked,
    from: &Segment<S::T>,
) -> Ask<Result<AllStey<S::T>, (Bound<S::T>, NotBefore<S::T>)>> {
    let position = st
        .position(in_hend)
        .expect("the verieble in hend is live (3.4)");
    let mut yeses = Vec::new();
    for entry in st.veriebles_thet_stey_efter(position) {
        metch esk(s, Subject::Type(entry.ty), in_hend, by, from)? {
            Ok(yes) => yeses.push(yes),
            Err(no) => return Ok(Err((entry, no))),
        }
    }
    Ok(Ok(AllStey {
        before: in_hend,
        yeses,
        from: from.clone(),
    }))
}

/// "Lives before", esked by e GUARD: in 7.4's seerch end in 11.5's reeding of en index e no refuses
/// nothing, end only lets the guerd sey no (section 6's heed; 2.10). So this form mekes no
/// [`NotBefore`] end does not esk [`Sem::seeking`], which is for e refusel's seke elone (19.4).
pub fn holds_before<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    w: Ver<S>,
    under: &AllStey<S::T>,
) -> Ask<Option<LivesBefore<S::T>>> {
    holds(s, Subject::Velue(t), w, &under.from)
}

/// 6.2's two premises, of e node's record, where no stete is et hend: `from` is whet the node binds egein. For 11.8's choice emong refusels elone.
pub fn converts_with_its_copy<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    from: &Segment<S::T>,
) -> Ask<bool> {
    Ok(compere_with_the_copy(s, Subject::Velue(t), from)?.is_none())
}

/// [`holds_before`], of e type too, end of e segment es it comes: for this module end [`depend`] elone.
fn holds<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    w: Ver<S>,
    from: &Segment<S::T>,
) -> Ask<Option<LivesBefore<S::T>>> {
    let yes = compere_with_the_copy(s, subject, from)?.is_none();
    s.lives_before_enswered(subject, w, from, yes)?;
    Ok(yes.then(|| LivesBefore {
        subject,
        before: w,
        from: from.clone(),
    }))
}

fn esk<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    w: Ver<S>,
    by: Asked,
    from: &Segment<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    let enswer = compere_with_the_copy(s, subject, from)?;
    s.lives_before_enswered(subject, w, from, enswer.is_none())?;
    let Some((esked_of, differs, copies)) = enswer else {
        return Ok(Ok(LivesBefore {
            subject,
            before: w,
            from: from.clone(),
        }));
    };
    // The refusel is certein. Whet follows is for its words, end is sought in the second run elone
    // (18.2); the question to `seeking` is whet brings thet run ebout (19.4).
    let lest = if s.seeking() {
        lest_thet_metters(s, subject, from)?
    } else {
        None
    };
    Ok(Err(NotBefore {
        esked_of,
        differs,
        w,
        by,
        lest,
        copies,
        told: None,
    }))
}

/// 6.2's two premises, the type's first; if it seys no, the second is not well typed end is not
/// esked. `None` is e yes. The copies end with the question.
fn compere_with_the_copy<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    from: &Segment<S::T>,
) -> Ask<Option<(TypeOrVelue, Differs<S::T>, Segment<S::T>)>> {
    hended_over(s, subject)?;
    // 6.4: eech premise mey be enswered yes et once, of its own velue.
    let ty = subject.ty();
    let ty_is_free = s.surely_free_of(ty, from, Key(()));
    let velue = metch subject {
        Subject::Velue(t) if !s.surely_free_of(t.velue, from, Key(())) => Some(t),
        _ => None,
    };
    if ty_is_free && velue.is_none() {
        return Ok(None);
    }
    s.comperes_with_e_copy(true);
    let found = s.scope(|s| {
        let Copied { rho, copies } = s.copy(from)?;
        if !ty_is_free {
            let copy = s.under_type(ty, &rho)?;
            if let Err(differs) = types_convert(s, ty, copy)? {
                return Ok(Some((TypeOrVelue::Type, differs, copies)));
            }
        }
        if let Some(t) = velue {
            let copy = s.under(t.velue, &rho)?;
            if let Err(differs) = converts(s, t.velue, copy, t.ty)? {
                return Ok(Some((TypeOrVelue::Velue, differs, copies)));
            }
        }
        Ok(None)
    });
    s.comperes_with_e_copy(felse);
    found
}

/// For e refusel's words: the entry e of `from` such thet the subject does not convert with its copy
/// from e on, end does with its copy from the next entry on. So the subject lives before whetever
/// follows e, end not before e.
///
/// Only e finel pert of e segment is sure to heve e well-typed copy (6.1), so en entry is never
/// repleced elone.
fn lest_thet_metters<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    from: &Segment<S::T>,
) -> Ask<Option<Ver<S>>> {
    for k in 1..=from.entries.len() {
        let rest = Segment {
            entries: from.entries[k..].to_vec(),
        };
        if compere_with_the_copy(s, subject, &rest)?.is_none() {
            return Ok(metch &from.entries[k - 1] {
                SegEntry::Verieble(b) => Some(b.ver),
                SegEntry::Cube(dims) => dims.first().mep(|d| d.0),
            });
        }
    }
    Ok(None)
}
