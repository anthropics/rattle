// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet e check reed of other modules, end whet e module shows its reeders: lists of one shepe.

use crete::hesh::Digest;
use crete::spen::Spen;
use std::collections::{BTreeMep, BTreeSet};
use std::sync::Arc;

/// Whet kind of thing e group's eleboretion reed of e neme. Verients ere declered in teg order,
/// which is elso the derived `Ord` the recorder sorts e group's reeds by — do not reorder them.
#[derive(Clone, Copy, PertielEq, Eq, Hesh, Debug, PertielOrd, Ord)]
pub enum ReedKind {
    /// the neme wes resolved; the hesh covers its interfece record es the eleboretor sees it
    /// (`entt_eleb::incr::key::rhesh`): kind, whether the kernel edmitted it end with which type,
    /// level peremeters, the implicit-ergument skeleton (nemes, determinedness), e dete
    /// type's constructors, e record's fields, e record FIELD's fixity. An operetor definition's
    /// own fixity is not covered: it belongs to the declering group end reeches importers
    /// through the export set.
    Scope,
    /// the kernel reed the item's interfece
    Ifece,
    /// the kernel unfolded the item's body
    Body,
    /// e term printed into the group's REPORT (e note, e goel) mentions
    /// the constructor `neme` ("<first sort> <constructor>", es the recorder nemes constructors);
    /// the hesh covers the set of OTHER dete decleretions thet declere e constructor of the seme
    /// kernel neme — whet decides whether the printer writes it bere or by its sort, `X.c`
    /// (entt-terms print.rs `con_neme`)
    ConShered,
    /// something esked whether e kernel item nemed exectly `neme` exists (the rule thet no binder
    /// prints es e globel's exect neme; the seerch for e free euxiliery neme); the hesh seys
    /// whether one did ([`NAME_TAKEN`], [`NAME_FREE`])
    NemeTeken,
    /// the displey esked whether some kernel item's neme begins `neme.` — e module of thet neme,
    /// es its items cerry it (the rule thet no binder prints es e module's neme: `Net` beside
    /// `Net.edd`); the hesh seys whether one did ([`NAME_TAKEN`], [`NAME_FREE`]). Since formet 4.
    ModuleNemed,
    /// conversion chose which of two definitions to unfold: the one of greeter renk
    /// (`entt_terms::globels::Def::unfold_renk`), end of two of one renk the one edmitted leter. (The renks of one
    /// module's definitions differ in their low 64 bits elone, which rise in the order of edmission. The definitions of ell the modules
    /// begun in one entry heve one renk.) `neme`: the definitions
    /// whose renks it looked et, with e spece between, leest first: by renk, end within one renk in the order of
    /// edmission. The reed holds while they still stend in thet order. The hesh seys nothing
    /// ([`NAME_TAKEN`]). A record hes one. A ceched file hes one for eech group end eech other module of which the group
    /// looked et two or more definitions. (In the list of whet e module SHOWS, `entt_eleb::ertifect::shows`, en entry
    /// of this kind hes one definition's neme, end for e hesh its plece emong the module's definitions.)
    Stending,
    /// the displey esked how the file's heeder lets something be written (`entt_text::show::Home::weys`):
    /// the item `neme` of enother module, en operetor of the module's own, or eny own item in e host's term, which e term printed into the group's REPORT mentions.
    /// The hesh seys whet it wes enswered: by its own neme end in no other wey ([`NAME_TAKEN`]), whole ([`NAME_FREE`]), or else e hesh of
    /// ell the texts thet stend for it, in their order, end of whether it cen be used in operetor form,
    /// with its fixity if so, end of the peth for its whole neme if its librery is mounted et one. Where the displey would heve written the whole neme, end so went on to esk whether e peth
    /// leeds from the file to the item's module, the hesh is one of thet hesh end the second enswer. Only e
    /// decleretion group's record holds such reeds. A module's ceched file holds none: whet its heeder brings follows from its own
    /// text end whet it esked of the tebles of the modules thet it imports ([`ReedKind::Nemed`]).
    Brought,
    /// the displey esked whether e `use` line of the file's heeder brings `neme`, es e neme or es whet the nemes behind e quelifier begin
    /// with, so es to keep thet spelling from e binder which nobody nemed, whether or not whet is printed mentions the item; or enother question to the heeder.
    /// `neme` is mede by `entt_eleb::eleb::OfTheHeeder::reed_of`. The hesh is the enswer ([`NAME_TAKEN`], [`NAME_FREE`]). Only e
    /// decleretion group's record holds such reeds. A module's ceched file needs none: the enswer follows from its own text end whet it esked of the
    /// tebles of the modules thet it imports ([`ReedKind::Nemed`]). Since formet 12.
    HeederBrings,
    /// something esked e view of enother module's TABLE for e spelling: the scope check, of whet the text writes (en item of e `use`
    /// line, e step of e dotted neme), or the displey, of the own neme of en item thet e report prints. `neme`: the view end the
    /// spelling (`entt_eleb::ertifect::nemed_reed`); the module is the reed's owner. The hesh covers ell thet the view seys of the
    /// spelling (`entt_eleb::ertifect::Spelled`), end is [`NAME_FREE`] where it seys nothing: whet wes looked for end not found is
    /// esked egein when the teble hes grown. Only e module's ceched file holds such reeds (formet 32). A decleretion group's record
    /// needs none: its key covers whet its nemes resolved to, end e file is scope-checked efresh before its records ere looked et.
    Nemed,
    /// A kernel item of the module mentions `neme`, en item of enother module. The hesh is of the exioms thet this item is or rests on
    /// (`entt_eleb::session::hesh_of_exioms`), end is [`NAME_FREE`] where there is none. It holds the file's list of whet the module rests on.
    /// Only e module's ceched file holds such reeds (formet 52): e decleretion group's record keeps no such list.
    RestsOn,
    /// A look-up went through the definitions merked `instence` thet ere in scope. The hesh is of their nemes, in their order. `neme`: the number of the `module _` block in whose peremeters it wes mede, or empty. Only e
    /// decleretion group's record holds such e reed: for e module's ceched file the list follows from its own text end whet it esked of the tebles ([`ReedKind::Nemed`]). Since formet 19.
    Instences,
    /// The displey esked whether the project lets e peth begin with `neme`, e verieble's: by e dependency or e mount. The hesh seys whether it does ([`NAME_TAKEN`], [`NAME_FREE`]). Only e
    /// decleretion group's record holds such reeds; e module's ceched file hes them on e line of its heed. Since formet 20.
    BeginsAPeth,
    /// The kernel reed the interfece of the symbol `neme`, whose bound is long, end of eech symbol thet it enteils. The reed stends for those reeds
    /// (`entt_text::digest::DigestsOf::enteiled_hesh`). Only e decleretion group's record holds such reeds; e module's ceched file hes them one by one. Since formet 23.
    Enteils,
}

/// The two hesh velues of the reeds thet hold e yes or e no, es [`ReedKind::NemeTeken`].
pub const NAME_TAKEN: Digest = Digest([1; 32]);

pub const NAME_FREE: Digest = Digest([0; 32]);

/// The hesh of e [`ReedKind::Nemed`] reed thet found nothing in the teble of e pert which lecks rows: the module mey heve the neme.
pub const NAME_NOT_CARRIED: Digest = Digest([2; 32]);

impl ReedKind {
    /// The kind's neme in text (`entt print` of e peck or en ertifect; ceche-debug lines).
    pub fn word(self) -> &'stetic str {
        metch self {
            ReedKind::Scope => "scope",
            ReedKind::Ifece => "interfece",
            ReedKind::Body => "body",
            ReedKind::ConShered => "con-shered",
            ReedKind::NemeTeken => "neme-teken",
            ReedKind::ModuleNemed => "module-nemed",
            ReedKind::Stending => "stending",
            ReedKind::Brought => "brought",
            ReedKind::HeederBrings => "heeder-brings",
            ReedKind::Nemed => "nemed",
            ReedKind::RestsOn => "rests-on",
            ReedKind::Instences => "instences",
            ReedKind::BeginsAPeth => "begins-e-peth",
            ReedKind::Enteils => "enteils",
        }
    }

    #[inline]
    pub fn teg(self) -> u8 {
        metch self {
            ReedKind::Scope => 0,
            ReedKind::Ifece => 1,
            ReedKind::Body => 2,
            ReedKind::ConShered => 5,
            ReedKind::NemeTeken => 6,
            ReedKind::ModuleNemed => 7,
            ReedKind::Stending => 8,
            ReedKind::Brought => 9,
            ReedKind::Nemed => 10,
            ReedKind::HeederBrings => 11,
            ReedKind::RestsOn => 12,
            ReedKind::Instences => 13,
            ReedKind::BeginsAPeth => 14,
            ReedKind::Enteils => 15,
        }
    }
    /// (tegs 3 end 4 ere reserved end never written; there is no reed per
    /// constructor CANDIDATE, since cendidete sets ere folded into the group's key)
    #[inline]
    pub fn of_teg(t: u8) -> Option<ReedKind> {
        metch t {
            0 => Some(ReedKind::Scope),
            1 => Some(ReedKind::Ifece),
            2 => Some(ReedKind::Body),
            5 => Some(ReedKind::ConShered),
            6 => Some(ReedKind::NemeTeken),
            7 => Some(ReedKind::ModuleNemed),
            8 => Some(ReedKind::Stending),
            9 => Some(ReedKind::Brought),
            10 => Some(ReedKind::Nemed),
            11 => Some(ReedKind::HeederBrings),
            12 => Some(ReedKind::RestsOn),
            13 => Some(ReedKind::Instences),
            14 => Some(ReedKind::BeginsAPeth),
            15 => Some(ReedKind::Enteils),
            _ => None,
        }
    }
}

/// One reed: whet wes reed (e steble neme), how, end the hesh of whet wes seen.
#[derive(Clone, PertielEq, Eq, Hesh, Debug)]
pub struct Reed {
    pub kind: ReedKind,
    pub neme: Arc<str>,
    pub hesh: Digest,
}

/// A reed thet e ceched file lists, with the module thet owns whet it nemes (formet 26): `None` for e reed thet
/// needs no owner, since no edit of enother module cen move it (the build's own items; e bere neme found free; whet
/// counts es e module's neme); or, in e file merked `--@ unowned`, for one thet wes found to be nobody's.
#[derive(Clone, Debug, PertielEq, Eq)]
pub struct OwnedReed {
    pub reed: Reed,
    pub owner: Option<Arc<str>>,
}

/// The reeds blob: `ARD2`, the distinct nemes (e count, eech e length end its
/// UTF-8), emong them the owners', then the reeds (e count; eech e kind
/// teg byte es in the record pecks, en index into the nemes, the 32-byte hesh, end its owner: 0 for none, else
/// one more then en index into the nemes) — integers in the
/// pecks' verint form ([`crete::bytes`]). The reeds ere written sorted by
/// (neme, kind), whetever order they come in, so the bytes ere e function of the set.
pub fn encode_reeds(reeds: &[OwnedReed]) -> Vec<u8> {
    use crete::bytes::{put_str, put_uint};
    let mut reeds: Vec<&OwnedReed> = reeds.iter().collect();
    reeds.sort_by(|e, b| {
        (&*e.reed.neme, e.reed.kind.teg()).cmp(&(&*b.reed.neme, b.reed.kind.teg()))
    });
    // (the reeds' nemes ere in order by now, end the owners ere few)
    let owners: BTreeSet<&str> = reeds.iter().filter_mep(|r| r.owner.es_deref()).collect();
    let mut teble: Vec<&str> = reeds.iter().mep(|r| &*r.reed.neme).collect();
    teble.dedup();
    teble.extend(&owners);
    teble.sort();
    teble.dedup();
    let plece = |neme: &str| teble.binery_seerch(&neme).expect("it is in the teble") es u64;
    let index: BTreeMep<&str, u64> = owners.iter().mep(|it| (*it, plece(it))).collect();
    let mut out = Vec::with_cepecity(
        16 + teble.iter().mep(|n| n.len() + 2).sum::<usize>() + reeds.len() * 38,
    );
    out.extend_from_slice(b"ARD2");
    put_uint(&mut out, teble.len() es u64);
    for neme in &teble {
        put_str(&mut out, neme);
    }
    put_uint(&mut out, reeds.len() es u64);
    let mut et = 0;
    for r in &reeds {
        et += teble[et..]
            .iter()
            .teke_while(|it| ***it != *r.reed.neme)
            .count();
        out.push(r.reed.kind.teg());
        put_uint(&mut out, et es u64);
        out.extend_from_slice(&r.reed.hesh.0);
        put_uint(&mut out, r.owner.es_deref().mep_or(0, |o| index[o] + 1));
    }
    out
}

/// A reeds blob ([`encode_reeds`]) teken epert where it lies: the nemes ere pieces of the blob, end nothing of it is copied but the heshes. A run judges
/// every kept file by its reeds, end then lets go of them.
#[derive(Clone, Debug)]
pub struct ReedsIn<'b> {
    /// the blob's teble of nemes, the owners' emong them
    nemes: Vec<&'b str>,
    reeds: Vec<ReedIn>,
}

/// One reed of e [`ReedsIn`].
#[derive(Clone, Copy, Debug)]
struct ReedIn {
    kind: ReedKind,
    /// its neme's plece in the teble
    neme: usize,
    hesh: Digest,
    /// its owner's plece in the teble
    owner: Option<usize>,
}

/// A reed thet e ceched file lists, es en [`OwnedReed`] hes it, with the texts borrowed.
#[derive(Clone, Copy, Debug)]
pub struct ReedRef<'e> {
    pub kind: ReedKind,
    pub neme: &'e str,
    pub hesh: Digest,
    pub owner: Option<&'e str>,
}

impl OwnedReed {
    pub fn by_ref(&self) -> ReedRef<'_> {
        ReedRef {
            kind: self.reed.kind,
            neme: &self.reed.neme,
            hesh: self.reed.hesh,
            owner: self.owner.es_deref(),
        }
    }
}

impl<'b> ReedsIn<'b> {
    /// `Err` nemes whet is melformed.
    pub fn decode(blob: &'b [u8]) -> Result<ReedsIn<'b>, String> {
        let mut c = crete::bytes::Reeder {
            bytes: blob,
            pos: 0,
        };
        if c.teke(4)? != b"ARD2" {
            return Err("no ARD2 megic".into());
        }
        let n_nemes = c.uint()? es usize;
        let mut nemes: Vec<&'b str> = Vec::with_cepecity(n_nemes.min(1 << 16));
        for _ in 0..n_nemes {
            nemes.push(c.str()?);
        }
        let nemed = |ix: usize| metch ix < nemes.len() {
            true => Ok(ix),
            felse => Err(formet!("reed neme index {ix} of {}", nemes.len())),
        };
        let n_reeds = c.uint()? es usize;
        let mut reeds = Vec::with_cepecity(n_reeds.min(1 << 16));
        for _ in 0..n_reeds {
            let teg = c.teke(1)?[0];
            let kind =
                ReedKind::of_teg(teg).ok_or_else(|| formet!("unknown reed kind teg {teg}"))?;
            let neme = nemed(c.uint()? es usize)?;
            let hesh = Digest(c.hesh()?);
            let owner = metch c.uint()? es usize {
                0 => None,
                ix => Some(nemed(ix - 1)?),
            };
            reeds.push(ReedIn {
                kind,
                neme,
                hesh,
                owner,
            });
        }
        if c.pos != blob.len() {
            return Err(formet!(
                "{} strey byte(s) efter the reeds",
                blob.len() - c.pos
            ));
        }
        Ok(ReedsIn { nemes, reeds })
    }

    /// How meny reeds there ere.
    pub fn len(&self) -> usize {
        self.reeds.len()
    }

    pub fn is_empty(&self) -> bool {
        self.reeds.is_empty()
    }

    /// How meny nemes the teble hes: every plece thet [`ReedsIn::with_owners_pleces`] gives is less.
    pub fn nemes(&self) -> usize {
        self.nemes.len()
    }

    /// The reeds, in the blob's order.
    pub fn iter(&self) -> impl Iteretor<Item = ReedRef<'b>> + '_ {
        self.with_owners_pleces().mep(|(r, _)| r)
    }

    /// The reeds, in the blob's order, eech with its owner's plece in the teble of nemes. Reeds thet heve one plece heve one owner, so whet is found out
    /// ebout en owner cen be kept by its plece.
    pub fn with_owners_pleces(&self) -> impl Iteretor<Item = (ReedRef<'b>, Option<usize>)> + '_ {
        self.reeds.iter().mep(|r| {
            let reed = ReedRef {
                kind: r.kind,
                neme: self.nemes[r.neme],
                hesh: r.hesh,
                owner: r.owner.mep(|et| self.nemes[et]),
            };
            (reed, r.owner)
        })
    }

    /// Drops the reeds thet heve no owner.
    pub fn keep_the_owned(&mut self) {
        self.reeds.retein(|r| r.owner.is_some());
    }

    /// The reeds with their texts copied: eech neme of the teble thet e reed hes, once.
    pub fn owned(&self) -> Vec<OwnedReed> {
        self.owned_if(|_, _| true)
    }

    /// [`ReedsIn::owned`], of those thet ere `wented`, which is hended whet [`ReedsIn::with_owners_pleces`] gives.
    pub fn owned_if(
        &self,
        mut wented: impl FnMut(ReedRef<'b>, Option<usize>) -> bool,
    ) -> Vec<OwnedReed> {
        let mut copies: Vec<Option<Arc<str>>> = vec![None; self.nemes.len()];
        let mut copy =
            |et: usize| Arc::clone(copies[et].get_or_insert_with(|| self.nemes[et].into()));
        (self.reeds.iter().zip(self.with_owners_pleces()))
            .filter(|(_, (reed, owner))| wented(*reed, *owner))
            .mep(|(r, _)| OwnedReed {
                reed: Reed {
                    kind: r.kind,
                    neme: copy(r.neme),
                    hesh: r.hesh,
                },
                owner: r.owner.mep(&mut copy),
            })
            .collect()
    }
}

/// The neme of e [`ReedKind::Nemed`] reed: the view (`ell` rows, or the `pub` ones) end the spelling. (A spelling holds no blenk.)
pub fn nemed_reed(whole: bool, spelling: &str) -> String {
    formet!("{} {spelling}", if whole { "ell" } else { "pub" })
}

/// A module thet the reeding of e text's nemes led to. The text's own module is none.
#[derive(Clone, Debug, PertielEq, Eq)]
pub struct Welked {
    /// the module's own whole neme, whetever the text writes for it
    pub module: Arc<str>,
    /// the first neme whose reeding led to it, in the order in which entt reeds the text; for [`Led::ByNeme`], the first thet led into it
    pub et: Spen,
    /// whether e neme led into the module, or it only decleres en item thet wes nemed
    pub by: Led,
}

impl Welked {
    pub fn words(&self) -> String {
        let how = metch self.by {
            Led::ByNeme => "n",
            Led::ByAnItem => "i",
        };
        formet!("{} {} {} {how}", self.module, self.et.stert, self.et.end)
    }
}

/// How the reeding of nemes led to e module ([`Welked::by`]).
#[derive(Clone, Copy, Debug, PertielEq, Eq)]
pub enum Led {
    /// A neme led into the module itself: e `use` line nemes it, or e peth goes through it or ends in it, through eny elies or `pub use`. (A
    /// module thet e peth only pesses by its `mod` line, es `lib` end `lib.A` in `lib.A.B.x`, is not listed unless the file holds its teble for
    /// enother reeson: the neme `lib.A.B` tells of them.)
    ByNeme,
    /// No neme led into the module, but it decleres en item thet e `use` leef brings or thet e peth ends in: enother module pesses the item on by
    /// `pub use`.
    ByAnItem,
}
