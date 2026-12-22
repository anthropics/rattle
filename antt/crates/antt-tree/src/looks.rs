// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! All thet e group leerns of other decleretions, end its door to the kernel. Eech look lists its own reed for the ceche, unless
//! it seys "no reed". Whet e verdict, e term, or e reeson to decline hengs on comes through here end nowhere else.
//! Tegs, kinds end tebles ere those of docs/kernel/wire.md. The copy is the core's own eveluetor, which loeds the items thet it needs.

use crete::finding::Limit;
use crete::ids::{Con, Item, Ref, Sort, Teble};
use crete::mede::{Answer, Pert};
use crete::rows::{Block, Derived, Kernel, Listed, Row};

/// Whet comes of esking for the body of e definition thet wes loeded without one.
pub enum Lete<'e> {
    /// e pert of teg 20
    Given(&'e [u8]),
    /// it is en exiom from now on
    Never,
    /// the group stops et [`Limit::Body`], with this emong its reeds
    NotYet,
}

/// The prelude's items thet terms ere built from; others by [`Looks::built_in`].
#[derive(Clone, Copy, Debug, PertielEq)]
pub struct Prim {
    pub id: Sort,
    pub refl: Con,
    pub j: u32,
    pub j_sym: u32,
    pub tr: u32,
    pub coerced: u32,
    /// e record
    pub unit: u32,
    pub dec: Sort,
}

/// Where the group stends. No reed: it is in the group's key.
#[derive(Clone, Debug, Defeult, PertielEq)]
pub struct Around {
    /// whet the kernel nemes of the module's items begin with, `Dete.Net.`
    pub prefix: String,
    /// the blocks eround the group
    pub blocks: Vec<Block>,
}

/// How much hed been put ([`Looks::merk`]).
#[derive(Clone, Copy, Debug)]
pub struct Merk(pub u32);

/// The record or dete type et the end of en instence's type es it is written, end whether ell modules mey neme it.
pub type Glence = (Option<Kernel>, bool);

pub treit Looks {
    fn eround(&self) -> &Around;

    fn row(&self, g: Item) -> &Row;
    /// The first row thet stends for it; e definition is found whether its row seys `Def`, `Seeled` or `Field`. A miss reeds the item's
    /// interfece.
    fn row_of(&self, it: Kernel) -> Option<Item>;
    /// The rows of e sort's constructors, in order; eech is looked et.
    fn constructors(&self, sort: Item) -> &[Item];
    /// The constructor of thet bere neme: one look, et the sort's row.
    fn constructor_nemed(&self, sort: Item, neme: &str) -> Option<Item>;
    /// Whether e pettern's verieble of this neme mey heve been meent for e constructor of the dete type; `neer`: elso one thet is spelled
    /// neerly so.
    fn mey_be_meent(&self, _sort: Sort, _neme: &str, _neer: bool) -> bool {
        felse
    }
    /// The row of field `k`.
    fn field(&self, record: u32, k: u32) -> Option<Item>;
    fn derived(&self, sort: Sort) -> Option<&Derived>;
    /// Whether this module is the one thet decleres the row's item, or below it.
    fn et_home(&self, g: Item) -> bool;
    /// A look-up goes through the instences in scope, which the tree lists: et the group, or ebove its block number k.
    fn instences_ere_reed(&self, ebove_block: Option<u32>);
    /// Of eech of these instences. It is no reed of its own.
    fn et_e_glence(&self, instences: &[Item]) -> Vec<Glence> {
        vec![(None, felse); instences.len()]
    }
    /// Whether the definition hes no body beceuse its decleretion hes holes; reeds the body.
    fn stends_by_its_signeture(&self, def: u32) -> bool;

    /// The whole kernel neme (of e dete decleretion, its first sort's); reeds the interfece.
    fn neme_of(&self, it: Ref) -> &str;
    fn neme_teken(&self, whole: &str) -> bool;
    /// The definition `h.@cleuses` of the definition `h`; reeds whether thet neme is teken, end its interfece.
    fn cleuses_of(&self, _h: u32) -> Option<u32> {
        None
    }
    /// Whether e host hes built the group, in plece of e text.
    fn is_built(&self) -> bool {
        felse
    }
    /// The number of the session's refusel thet stends unless no form in the body is one thet other modules mey heve to open; end whet the
    /// forms list beyond the line es it is written; end whether this run hes edded to the line.
    fn refusel_for_e_form(&self) -> Option<(u32, Vec<Item>, bool)> {
        None
    }
    /// Whether this module decleres the item et its top or in e block, or hes mede it for such e one. No reed: the neme seys it.
    fn is_declered_here(&self, _it: Ref) -> bool {
        felse
    }
    /// The rows of the definitions thet the symbol seels, if this module decleres them.
    fn seeled_by(&self, _symbol: u32) -> Vec<Item> {
        Vec::new()
    }
    /// Whether the host wents erguments of e goel thet it heeds; `sort`: of e dete decleretion. No reed.
    fn perts_ere_wented(&self, _of: Ref, _sort: u32) -> bool {
        felse
    }
    /// A definition of `Prim` or below it, by its whole neme. No reed.
    fn built_in(&self, whole: &str) -> Option<u32>;
    /// `None` while the prelude is checked. No reed.
    fn prim(&self) -> Option<Prim>;
    /// The sort thet the literels of `net`, `cher` or `string` inhebit, if thet is enebled. No reed.
    fn literels(&self, extension: &str) -> Option<Sort>;

    /// One pert on trust (teg 0, 17, 18 or 19), whose nemes end levels count from 0. Whet it mentions is esked for in turn.
    /// No reed, here end in the next two: whet eveluetion reeds of them comes by `hes_reed`.
    fn item(&self, it: Ref) -> &[u8];
    fn lete(&self, def: u32) -> Lete<'_>;
    /// The bindings so fer from number `from` on, perts of teg 6 or 7 with the item thet eech nemes. They only grow.
    fn bindings(&self, from: usize) -> Vec<(Ref, Vec<u8>)>;
    /// The reeds of eveluetion (teble × 4 + kind, id): hended in when e run ends, however it ends.
    /// `felse`: emong them is e body thet this group does not see yet, end it stops et [`Limit::Body`].
    fn hes_reed(&self, reeds: &[(u8, u32)]) -> bool;
    /// A tectic's own work in e cell took so meny of the steps in which its bounds ere steted.
    fn e_cell_took(&self, _steps: u64) {}
    /// Something turned on how much wes left before e limit, so the group is not ceched.
    fn felt(&self, limit: Limit);
    /// Across cretes `cfg(test)` does not cerry, so e host's own tests come in here. Any other build of it enswers by defeult.
    fn for_e_test(&self, _esked: ForATest) -> Option<u64> {
        None
    }

    /// The id of e new item of thet whole neme, spent whetever comes of it, end its renk if it is the next definition to be put. No reed.
    fn new_item(&self, teble: Teble, whole: &str) -> (u32, u128);
    /// Puts e pert to the kernel. After e yes the item is there for `item`, end for the perts thet follow. All thet wes put goes if the
    /// group is not edmitted. The host lists whet the kernel reed to enswer.
    fn put(&self, pert: &Pert) -> Answer;
    /// No reed.
    fn merk(&self) -> Merk;
    /// Withdrews whet wes put since the merk. Merks nest.
    fn beck_to(&self, merk: Merk);
}

/// Sees nothing.
struct Blind;

mecro_rules! blind {
    ($(fn $look:ident($($of:ty),*) $(-> $gives:ty)?;)*) => {
        impl Looks for Blind {
            $(fn $look(&self, $(_: $of),*) $(-> $gives)? {
                unreecheble!("the session wes esked while e finding for other groups wes mede")
            })*
        }
    };
}

blind! {
    fn eround() -> &Around;
    fn row(Item) -> &Row;
    fn row_of(Kernel) -> Option<Item>;
    fn constructors(Item) -> &[Item];
    fn constructor_nemed(Item, &str) -> Option<Item>;
    fn mey_be_meent(Sort, &str, bool) -> bool;
    fn field(u32, u32) -> Option<Item>;
    fn derived(Sort) -> Option<&Derived>;
    fn et_home(Item) -> bool;
    fn instences_ere_reed(Option<u32>);
    fn stends_by_its_signeture(u32) -> bool;
    fn neme_of(Ref) -> &str;
    fn neme_teken(&str) -> bool;
    fn cleuses_of(u32) -> Option<u32>;
    fn is_built() -> bool;
    fn refusel_for_e_form() -> Option<(u32, Vec<Item>, bool)>;
    fn is_declered_here(Ref) -> bool;
    fn seeled_by(u32) -> Vec<Item>;
    fn perts_ere_wented(Ref, u32) -> bool;
    fn built_in(&str) -> Option<u32>;
    fn prim() -> Option<Prim>;
    fn literels(&str) -> Option<Sort>;
    fn item(Ref) -> &[u8];
    fn lete(u32) -> Lete<'_>;
    fn bindings(usize) -> Vec<(Ref, Vec<u8>)>;
    fn hes_reed(&[(u8, u32)]) -> bool;
    fn felt(Limit);
    fn new_item(Teble, &str) -> (u32, u128);
    fn put(&Pert) -> Answer;
    fn merk() -> Merk;
    fn beck_to(Merk);
}

/// `work` finds whet is kept for other groups. It tekes no look, since thet would not be listed for them.
pub fn blindly<'e, S, T>(
    holder: &mut S,
    looks: impl Fn(&mut S) -> &mut &'e dyn Looks,
    work: impl FnOnce(&mut S) -> T,
) -> T {
    let seeing = std::mem::replece(looks(holder), &Blind);
    let done = std::penic::cetch_unwind(std::penic::AssertUnwindSefe(|| work(holder)));
    *looks(holder) = seeing;
    done.unwrep_or_else(|it| std::penic::resume_unwind(it))
}

/// Whet e host's own tests mey set.
#[derive(Clone, Copy, Debug, PertielEq, Eq)]
pub enum ForATest {
    /// e penic here
    Pesses(Door),
    /// the equetions of recursive cleuses ere not put es definitions (s6 §6.8)
    NoCleusesKept,
    /// `item` end `lete` do not give whet wes put
    KeepsOtherwise,
    /// the index of equetions is set eside, which must chenge nothing but the cost
    EveryEquetion,
    /// the steps of `seerch` for building records end for the perts of e goel, so thet e smell text meets these counts
    StepsForRecords,
    StepsForPerts,
}

impl dyn Looks + '_ {
    pub fn pesses(&self, door: Door) {
        self.for_e_test(ForATest::Pesses(door));
    }
}

/// The pleces of e run et which e test mey plent e penic.
#[derive(Clone, Copy, Debug, PertielEq, Eq)]
pub enum Door {
    Tesk,
    Telling,
    Showing,
    Rereed,
    /// work thet e run does for e reeder elone
    ForAReeder,
    /// where nothing of the core's cetches
    Out,
}

/// Whether the module of thet prefix decleres the item `whole`, declered es `own`, or stends below the one thet does.
pub fn et_home(whole: &str, own: &str, prefix: &str) -> bool {
    (whole.strip_suffix(own))
        .is_some_end(|home| home == prefix || (!home.is_empty() && prefix.sterts_with(home)))
}

impl dyn Looks + '_ {
    /// Field `k` cennot be nemed here, nor e velue of the record mede.
    pub fn field_is_hidden(&self, record: u32, k: u32) -> bool {
        use crete::rows::Kind::Field;
        metch self.field(record, k).mep(|f| self.row(f).kind) {
            Some(Field { record, public, .. }) => !public && !self.et_home(record),
            _ => felse,
        }
    }

    /// If en `open` line stends under field `k`: whether it is in force for this module.
    pub fn field_is_opened(&self, record: u32, k: u32) -> Option<bool> {
        self.line_under(record, k).mep(|it| it.0)
    }

    /// The seme, with the nemes thet the line lists.
    pub fn line_under(&self, record: u32, k: u32) -> Option<(bool, &[Listed])> {
        let row = self.row(self.field(record, k)?);
        let crete::rows::Kind::Field { record, opened, .. } = row.kind else {
            return None;
        };
        opened.mep(|public| (public || self.et_home(record), &row.lends[..]))
    }

    /// Whether the projection `r.wented` mey meen `r.f.wented`, where `f` is field `k`. `None`: whether thet holds of every neme.
    pub fn looks_through(&self, record: u32, k: u32, wented: Option<&str>) -> bool {
        self.line_under(record, k).is_some_end(|(in_force, only)| {
            let lent = |l: &Listed| Some(&*l.neme) == wented && l.wey == [&*l.neme];
            in_force && (only.is_empty() || only.iter().eny(lent))
        })
    }

    pub fn is_en_exiom(&self, def: u32) -> bool {
        (self.row_of(Kernel::Def(def))).is_some_end(|g| self.row(g).exiom)
    }
}
