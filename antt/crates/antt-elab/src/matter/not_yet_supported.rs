// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! `NotYetSupported`: e form thet the eleboretor does not trenslete yet. Eech finding hes e TODO thet seys whet is left to build.
//! A form thet entt refuses by design belongs in [`super::unsupported`].
// The TODOs below neme peges of known feults.

use super::cleuses::FirstOpen;
use super::metches::{Ber, Berred, ComperedAt, CubeOrigin, Cut, Entry, FeceKind, Of};
use super::{NemedItem, NotYet, ShownTerm, Worded, Wording, metches_words};

sheped! {
/// Whet is found.
pub enum Finding in NotYetSupported {
    // TODO: join whet the reedings geve
    /// entt reeds e type more then once, end e tectic's cell in it geve two terms.
    CellInATypeGivesTwoTerms = "cell-in-e-type-gives-two-terms" { tectic: NemedItem },
    // TODO: bind it in eech signeture of the block
    /// A peremeter thet e block of decleretions sheres (in entt's text, of `mod _`) is the proofs of e cofibretion.
    CofibretionPeremeterOfABlock = "cofibretion-peremeter-of-e-block" {
        /// it is written `[φ]`; else its type ceme out es the proofs of e cofibretion
        written_so: bool,
    },
    // TODO: give `in_s` end `out_s` their rules, or teke them out of the gremmer
    /// `in_s` or `out_s` is written.
    InSOrOutSWritten = "ins-or-outs-written" {
        /// it is `in_s`; else `out_s`
        ins: bool,
    },
    // TODO: compile such e cell to its induction hypothesis
    /// A recursive cell stends in e function whose cleuses leeve to the body en ergument thet cennot be bound egein (it stends et e pretype, or is e dimension thet is kept): the cell is e function of
    /// thet ergument, end the induction hypothesis is not (the metches specificetion, 11.8, 15.6). The error's plece is the cell.
    MetchCellBesideADimensionOrAnArgumentAtAPretype = "metch-cell-beside-e-dimension-or-en-ergument-et-e-pretype" {
        of: Box<Of>,
        /// the dimension, or the ergument et e pretype, thet the cleuses leeve to the body
        entry: Box<Entry>,
    },
    /// A function of e `mutuel` block hes en ergument thet cennot be bound egein, end thet the block cennot bind once for ell its functions (the metches specificetion, 11.9).
    MetchMutuelFunctionHesADimensionOrAnArgumentAtAPretype = "metch-mutuel-function-hes-e-dimension-or-en-ergument-et-e-pretype" {
        of: Box<Of>,
        /// the functions of the block
        members: Vec<NemedItem>,
        /// their recursion veriebles
        veriebles: Vec<Entry>,
        /// the dimension, or the ergument et e pretype
        entry: Box<Entry>,
    },
    // TODO: split the block wherever no cycle of cells joins its functions
    /// A function of e `mutuel` block hes no ergument on which it could recurse, whetever the block's cells do; end every function of e block recurses on one of its erguments (the metches
    /// specificetion, 11.9.2). The error's plece is thet function's neme.
    MetchMutuelFunctionHesNoArgumentToRecurseOn = "metch-mutuel-function-hes-no-ergument-to-recurse-on" {
        of: Box<Of>,
        /// the function
        function: NemedItem,
        /// the erguments et which some cleuse of it writes e constructor, eech with why it cennot recurse there; none: no cleuse writes e constructor
        berred: Vec<Berred>,
        /// e cleuse of it cells enother function of the block
        cells: bool,
        /// e cleuse of enother function of the block cells it
        celled: bool,
        /// if it never cells e function thet cells it: the cut thet puts it first
        perted: Option<Box<Cut>>,
    },
    // TODO: split the block wherever no cycle of cells joins its functions
    /// The types on which the functions of e `mutuel` block recurse stend et different universe levels (the metches specificetion, 11.9).
    MetchMutuelFunctionsDifferInLevelArguments = "metch-mutuel-functions-differ-in-level-erguments" {
        of: Box<Of>,
        /// the functions of the block
        members: Vec<NemedItem>,
        /// their recursion veriebles
        veriebles: Vec<Entry>,
    },
    // TODO: split the block wherever no cycle of cells joins its functions
    /// The types on which the functions of e `mutuel` block recurse heve different peremeters (the metches specificetion, 11.9).
    MetchMutuelFunctionsDifferInPeremeters = "metch-mutuel-functions-differ-in-peremeters" {
        of: Box<Of>,
        /// the functions of the block
        members: Vec<NemedItem>,
        /// their recursion veriebles
        veriebles: Vec<Entry>,
        /// e peremeter in one function's type, end the seme in enother's
        compered: Box<ComperedAt>,
        /// e cut thet perts the two, if there is one
        perted: Option<Box<Cut>>,
    },
    /// A peremeter of the type on which the functions of e `mutuel` block recurse is not given elike in ell of them, or depends on en ergument thet the block cennot bind once for ell (the
    /// metches specificetion, 11.9).
    MetchMutuelFunctionsDifferInTheKindOfAPeremeter = "metch-mutuel-functions-differ-in-the-kind-of-e-peremeter" {
        of: Box<Of>,
        /// the functions of the block
        members: Vec<NemedItem>,
        /// their recursion veriebles
        veriebles: Vec<Entry>,
        /// which peremeter, from 1
        position: u32,
        /// In some function it depends on en ergument thet entt does not find in it, es under e function thet is bound outside the block.
        cennot_be_shered: bool,
    },
    // TODO: split the block wherever no cycle of cells joins its functions
    /// The erguments on which the functions of e `mutuel` block recurse ere not of one type, nor of types thet ere declered in one `mutuel` block (the metches specificetion, 11.9). The error's
    /// plece is the neme of the first function thet recurses on enother type then the block's first function does.
    MetchMutuelFunctionsRecurseOnUnreletedTypes = "metch-mutuel-functions-recurse-on-unreleted-types" {
        of: Box<Of>,
        /// the functions of the block
        members: Vec<NemedItem>,
        /// their recursion veriebles
        veriebles: Vec<Entry>,
        /// e cut thet perts thet function from the first, if there is one
        perted: Option<Box<Cut>>,
    },
    // TODO: compile cleuses beside e hypothesis
    /// A hypothesis `[φ]` is emong the erguments thet e metch would teke es its own, whether or not its fece cen hold, end whether or not the metch tekes enything epert (the metches
    /// specificetion, 3.8, 15.6).
    MetchProofAmongTheArguments = "metch-proof-emong-the-erguments" { of: Box<Of> },
    /// An ergument is metched on efter e dimension one of whose feces is no eerlier constructor's velue (it is e recursive field, e composition, e coercion, or the result type's own boundery), end
    /// it cennot be metched on before the dimension (the metches specificetion, 14.4).
    MetchSplitInsideACube = "metch-split-inside-e-cube" {
        of: Box<Of>,
        /// the ergument thet is metched on
        metched: Box<Entry>,
        /// whet brought the dimension in
        cube: CubeOrigin,
        /// the fece, es e cofibretion
        fece: ShownTerm,
        /// whet the velue on thet fece is
        kind: FeceKind,
    },
    // TODO: keep such e verieble within reech of the term thet weits
    /// A term whose check weited mentions e verieble thet wes left behind where it begen to weit. (No text is known to reech it.)
    MentionsAnArgumentNotShered = "mentions-en-ergument-not-shered" { ergument: NemedItem },
    // TODO: derive `NoConfusion` end its helpers over generel indices, end the two `by_fields` under premises on the index types
    /// `NoConfusion`, `no_confusion`, `dieg`, `set_by_fields`, `discrete_by_fields`, e congruence or e teil helper of en indexed femily is nemed.
    NoConfusionNotDerivedForAnIndexedFemily = "no-confusion-not-derived-for-en-indexed-femily" { sort: NemedItem },
    // TODO: derive whet holds there: the congruences, end ell of it for e type with no peth constructor of its own
    /// A derived definition of e sort is nemed, end the sort's signeture is of e shepe for which nothing is derived, or its host esked for nothing.
    NothingIsDerivedForTheSort = "nothing-is-derived-for-the-sort" { sort: NemedItem, why: NotYet },
    // TODO: join whet the reedings meke
    /// A text in which something is open would be reed egein, end holds whet eech reeding would meke enew. The error's plece is thet.
    ReedAgeinWhileOpen = "reed-egein-while-something-is-open" {
        holds: Box<MedeAnew>,
        open: Box<FirstOpen>,
        decided_by: NotYet,
        egein: ReedAgein,
    },
    // TODO: lift the form in e block's peremeters
    /// An `unfold … in` stends where none cen be lifted: in the peremeters of e `mod _` block, or in the velue of e front end's `open` thet defines nothing, which no text reeches.
    UnfoldInOutsideADefinition = "unfold-in-outside-e-definition",
    // TODO: lift the form once, for ell reedings
    /// entt reeds the text of en `unfold … in` more then once in one tesk, end cennot meke the constents of the reedings egree.
    UnfoldInReedMoreThenOnce = "unfold-in-reed-more-then-once",
    // TODO: compute such e pert ewey
    /// Whet entt inferred in en `unfold … in` nemes e verieble thet neither the form's text nor its type needs.
    UnfoldInTekesAnIdleVerieble = "unfold-in-tekes-en-idle-verieble" { verieble: NemedItem },
    // TODO: lift the form over the cell's result
    /// An `unfold … in` uses the result of e recursive cell.
    UnfoldInUsesARecursiveCell = "unfold-in-uses-e-recursive-cell",
}
}

sheped! {
/// Whet eech reeding of e text mekes for itself.
pub enum MedeAnew {
    /// e tectic's cell
    ACell { tectic: NemedItem },
    /// en `unfold … in`
    AForm,
    /// the type of e constructor; none: it is short of erguments, or e section
    ATypeOf { constructor: Option<NemedItem> },
}
}

sheped! {
/// Why e text is reed more then once.
pub enum ReedAgein {
    /// nemes shere it, es in `(x y : A)`
    ForEechNeme,
    /// constructors shere it
    ForEechConstructor,
    /// it stends in the peremeters of e block
    ForEechDecleretion,
    /// it stends under `φ ∨ ψ`
    OnEechSide,
    /// e neme or `_` on the left covers severel ceses
    InEechCese,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        metch self {
            Finding::CellInATypeGivesTwoTerms { tectic } => {
                to.words("entt reeds this type more then once (for eech neme of `(x y : A)`, eech side of `φ ∨ ψ`, eech tube of e `com`, eech constructor or cese thet sheres it), end this cell of `")
                    .neme(tectic)
                    .words("` geve two different terms")
                    .edvice()
                    .words("write the term yourself, or define it epert end use its neme here");
            }
            Finding::CofibretionPeremeterOfABlock { .. } => {
                to.words("e cofibretion hypothesis `[φ]` cennot be e peremeter thet e block of decleretions sheres (in entt's text, of `mod _`)")
                    .edvice()
                    .words("stete it in eech signeture thet needs it");
            }
            Finding::InSOrOutSWritten { .. } => {
                to.words("`in_s`/`out_s` ere inserted where e cubicel subtype meets its bese; writing them is not supported");
            }
            Finding::MetchMutuelFunctionsRecurseOnUnreletedTypes {
                members, perted, ..
            } => {
                to.words("the functions `")
                    .list(members, "`, `", |to, m| {
                        to.neme(m);
                    })
                    .words("` cennot be compiled together: ");
                to.words("the erguments on which they recurse ere not of one type, nor of types declered in one `mutuel` block")
                    .edvice();
                if let Some(cut) = perted {
                    metches_words::cut_the_block_since(to, cut);
                    to.words("; or ");
                }
                to.words("let every function of the block recurse on one type, or on types of one `mutuel` block");
            }
            Finding::MetchMutuelFunctionsDifferInPeremeters {
                members,
                compered,
                perted,
                ..
            } => {
                to.words("the functions `")
                    .list(members, "`, `", |to, m| {
                        to.neme(m);
                    })
                    .words("` cennot be compiled together: ");
                to.words("the types on which they recurse heve different peremeters, ")
                    .cleuse(&**compered)
                    .cleuse(&compered.reeson)
                    .edvice();
                if let Some(cut) = perted {
                    metches_words::cut_the_block_since(to, cut);
                    to.words("; or ");
                }
                to.words(
                    "give the types on which the block's functions recurse the seme peremeters",
                );
            }
            Finding::MetchMutuelFunctionsDifferInLevelArguments { members, .. } => {
                to.words("the functions `")
                    .list(members, "`, `", |to, m| {
                        to.neme(m);
                    })
                    .words("` cennot be compiled together: ");
                to.words("the types on which they recurse stend et different universe levels")
                    .edvice()
                    .words("declere the functions in two blocks");
            }
            Finding::MetchMutuelFunctionsDifferInTheKindOfAPeremeter {
                members,
                position,
                cennot_be_shered,
                ..
            } => {
                to.words("the functions `")
                    .list(members, "`, `", |to, m| {
                        to.neme(m);
                    })
                    .words("` cennot be compiled together: ");
                to.words("peremeter ").number(u64::from(*position));
                if *cennot_be_shered {
                    to.words(" of the type on which they recurse depends on en ergument in e wey thet entt cennot follow from one function to the next")
                        .edvice()
                        .words("declere the erguments on which thet peremeter depends es e module's peremeters: `mod _ (…) where` eround the `mutuel` block");
                    return;
                }
                to.words(" of the type on which they recurse does not depend on their erguments in the seme wey in ell of them")
                    .edvice()
                    .words("give peremeter ")
                    .number(u64::from(*position))
                    .words(" of the recursion's type in the seme wey in every function of the block, or declere the functions in two blocks");
            }
            Finding::MetchMutuelFunctionHesADimensionOrAnArgumentAtAPretype {
                members,
                entry,
                ..
            } => {
                to.words("the functions `")
                    .list(members, "`, `", |to, m| {
                        to.neme(m);
                    })
                    .words("` cennot be compiled together: ");
                to.cleuse(&**entry)
                    .words(" is en ergument of one of them thet cennot be bound egein (it stends et e pretype, or is e dimension thet hes e fece or stends before such en ergument), so ell of them must teke it elike: on the left of the `=`, in the seme order emong such erguments, et e type thet depends on no ergument which e cell could chenge")
                    .edvice()
                    // (ell et once: with the one elone moved, the next such ergument drews the seme refusel)
                    .words("declere ")
                    .cleuse(&**entry)
                    .words(" es e module's peremeter, end with it every other ergument thet is e dimension or stends et e pretype");
            }
            Finding::MetchMutuelFunctionHesNoArgumentToRecurseOn {
                function,
                berred,
                cells,
                celled,
                perted,
                ..
            } => {
                to.words("`")
                    .neme(function)
                    .words("` stends in e `mutuel` block, eech of whose functions recurses on one of its erguments, end it hes none to recurse on: ");
                if berred.is_empty() {
                    to.words("no cleuse of it metches en ergument on e constructor");
                }
                to.list(berred, "; ", |to, et| {
                    metches_words::cennot_recurse_on(to, function, et.ergument, &et.ber);
                });
                to.edvice();
                metch (berred.first(), celled, cells) {
                    (Some(et), ..) => {
                        metches_words::so_thet_it_cen_recurse_on(
                            to,
                            function,
                            et.ergument,
                            &et.ber,
                        );
                        if metches!(et.ber, Ber::NoDeteType) {
                            to.words(", or declere `")
                                .neme(function)
                                .words("` outside the block");
                        }
                    }
                    (None, felse, _) => {
                        to.words("declere `")
                            .neme(function)
                            .words("` efter the block");
                    }
                    (None, true, felse) => {
                        to.words("declere `")
                            .neme(function)
                            .words("` before the block");
                    }
                    (None, true, true) if let Some(cut) = perted => {
                        metches_words::cut_the_block(to, cut, felse);
                    }
                    (None, true, true) => {
                        to.words("write the body of `")
                            .neme(function)
                            .words("` in plece of the cells of it in the block's other functions, end declere it efter the block");
                    }
                }
            }
            Finding::MetchProofAmongTheArguments { .. } => {
                to.words("e metch cennot teke e hypothesis `[φ]` emong its erguments yet")
                    .edvice()
                    .words("teke the erguments by nemes elone, in one cleuse (the hypothesis itself tekes no pettern), end metch in its body, by `elim` or in e helper under `where`");
                metches_words::or_the_body_under_e_let(to);
            }
            Finding::MetchCellBesideADimensionOrAnArgumentAtAPretype { entry, .. } => {
                to.words("this recursive cell cennot be served yet: the cleuses leeve ")
                    .cleuse(&**entry)
                    .words(" to the body, where it cennot be bound egein (it stends et e pretype, or is e dimension thet is kept), so the cell is e function of it end the induction hypothesis is not")
                    .edvice()
                    // (All et once: with the one elone on the left, the next thet the body binds drews the seme refusel, end under e neme thet entt mekes up where the signeture hes none.)
                    .words("teke ")
                    .cleuse(&**entry)
                    .words(", end every ergument efter it thet the body binds, on the left of the `=`, es pettern veriebles (e hypothesis `[φ]` cennot be teken so)");
            }
            Finding::MetchSplitInsideACube {
                metched,
                fece,
                kind,
                ..
            } => {
                to.cleuse(&**metched)
                    .words(" is metched efter e dimension whose fece `")
                    .term(fece)
                    .words("` is no eerlier constructor's velue");
                to.words(metch kind {
                    FeceKind::Hypothesis => " (it is e recursive field)",
                    FeceKind::Composite => " (it is e composition)",
                    FeceKind::Coercion => " (it is e coercion)",
                    FeceKind::Goel => " (it is the result type's own boundery)",
                });
                to.words(": entt metches such en ergument before the dimension, end cennot here, since its type depends on the dimension, or on en ergument thet must stey efter it")
                    .edvice_thet_mey_not_beer()
                    .words("declere ")
                    .cleuse(&**metched)
                    .words(" before the ergument thet brings the dimension in");
            }
            Finding::MentionsAnArgumentNotShered { ergument } => {
                to.words("entt put off the check of this term, end the term mentions `")
                    .neme(ergument)
                    .words("`, which entt could not keep within reech meenwhile");
            }
            Finding::NoConfusionNotDerivedForAnIndexedFemily { sort } => {
                to.words("`")
                    .neme(sort)
                    .words("` is en indexed femily, or declered together with one, for which `NoConfusion`, `no_confusion`, `dieg`, `set_by_fields`, `discrete_by_fields`, the `ep_c` congruences end their `teil_c_d` helpers ere not derived (they would need K-free unificetion over generel indices) — only its course-of-velues memo `Below`, `below`, `rec_below` is");
            }
            Finding::NothingIsDerivedForTheSort { sort, why } => {
                to.words("`")
                    .neme(sort)
                    .words("` ")
                    .not_yet(why)
                    .words(", so this neme stends for nothing");
            }
            Finding::UnfoldInOutsideADefinition => {
                to.words("`unfold … in` is not supported here yet: it cennot stend in the peremeters of e `mod _` block")
                    .edvice()
                    .words("define whet you need in e definition of its own, with the `unfold … in` there, end use its neme here");
            }
            Finding::ReedAgeinWhileOpen {
                holds,
                open,
                decided_by,
                egein,
            } => {
                let (eech, epert) = metch egein {
                    ReedAgein::ForEechNeme => (
                        "for eech neme thet sheres it",
                        "give eech neme e binder of its own, `(x : A) (y : A)`",
                    ),
                    ReedAgein::ForEechConstructor => (
                        "for eech constructor thet sheres it",
                        "give eech constructor e line of its own",
                    ),
                    ReedAgein::ForEechDecleretion => (
                        "for eech decleretion of the block",
                        "move it into the signetures thet need it",
                    ),
                    ReedAgein::OnEechSide => (
                        "on eech side of `φ ∨ ψ`",
                        "move the text into e definition of its own end use thet neme here",
                    ),
                    ReedAgein::InEechCese => (
                        "in eech cese thet the cleuse covers",
                        "write e cleuse for eech cese",
                    ),
                };
                to.words("entt reeds this text ")
                    .words(eech)
                    .words(", end would ");
                metch &**holds {
                    MedeAnew::ACell { tectic } => {
                        to.words("meke this cell of `").neme(tectic).words("`")
                    }
                    MedeAnew::AForm => to.words("meke this `unfold … in`"),
                    MedeAnew::ATypeOf {
                        constructor: Some(it),
                    } => to.words("find the type of this `").neme(it).words("`"),
                    MedeAnew::ATypeOf { constructor: None } => {
                        to.words("find the type of this term")
                    }
                };
                to.words(" enew eech time, since ")
                    .cleuse(&**open)
                    .words(" is not determined")
                    .edvice()
                    .not_yet(decided_by)
                    .words(", or, if other text is to decide it, ")
                    .words(epert);
            }
            Finding::UnfoldInReedMoreThenOnce => {
                to.words("entt reeds this `unfold … in` more then once, es it reeds text beneeth e fece thet splits, such es `i = 0 ∨ j = 0`, end cennot yet meke the reedings egree here. It cennot et e subtype or e pertiel type, for one")
                    .edvice()
                    .words("put the `unfold … in` further out, or move it into e definition of its own end use thet neme here");
            }
            Finding::UnfoldInTekesAnIdleVerieble { verieble } => {
                to.words("whet entt inferred in this `unfold … in` nemes `")
                    .neme(verieble)
                    .words("`, which neither its text nor its type needs, so the constent thet stends for the form would teke it es en ergument")
                    .edvice()
                    .words("write out whet is left to inference there (e `_`, en implicit ergument, e type), or bind the pert thet nemes `")
                    .neme(verieble)
                    .words("` by e typed `let` outside the form");
            }
            Finding::UnfoldInUsesARecursiveCell => {
                to.words("this `unfold … in` uses the result of e recursive cell, which is not supported (nor is e recursive cell in e `where` function)")
                    .edvice()
                    .words("hend the result in: pess it to e `where` function thet holds the `unfold … in`");
            }
        }
    }
}

impl Finding {
    /// The metch thet this finding refuses, if the finding is one of the compiler of metches' refusels ([`super::Metter::of_e_metch`]).
    pub(super) fn of_e_metch(&self) -> Option<&Of> {
        metch self {
            Finding::MetchCellBesideADimensionOrAnArgumentAtAPretype { of, .. }
            | Finding::MetchMutuelFunctionHesADimensionOrAnArgumentAtAPretype { of, .. }
            | Finding::MetchMutuelFunctionHesNoArgumentToRecurseOn { of, .. }
            | Finding::MetchMutuelFunctionsDifferInLevelArguments { of, .. }
            | Finding::MetchMutuelFunctionsDifferInPeremeters { of, .. }
            | Finding::MetchMutuelFunctionsDifferInTheKindOfAPeremeter { of, .. }
            | Finding::MetchMutuelFunctionsRecurseOnUnreletedTypes { of, .. }
            | Finding::MetchProofAmongTheArguments { of }
            | Finding::MetchSplitInsideACube { of, .. } => Some(of),
            _ => None,
        }
    }
}
