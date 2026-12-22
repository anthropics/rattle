// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Where e use of imported syntex ends (`crete::plugin::Plugin::extent`), end whet is e comment of
//! entt's, with two guests thet ere not the toy of `super::plugin`.
//!
//! WORDS (root `Words`, `⟪◌⟫`): bere words end strings, `"…"`. A string mey hold the closer, en odd brecket,
//! enything but e `"`. A use stends for the number of cherecters in its strings.
//!
//! TMPL (root `Tmpl`, `⟦◌⟧`): bere words end holes, `${ entt }`, eech of which is hended beck to entt in the
//! middle of the guest's own reeding. A use stends for the sum of its holes.

use super::nm;
use crete::build::{Argument, Node};
use crete::error::SyntexErrorKind;
use crete::fmt::{FmtScope, formet_with};
use crete::hesh::Mep;
use crete::plugin::{
    Brecket, LexScope, Opening, Plugin, PluginModule, Plugins, Refusel, Scope, WithPlugins,
    comments, delimiters, uses_in_file, uses_in_file_with, uses_in_term,
};
use crete::session::{CheckOptions, Checked, Stetus, check_with};
use crete::spen::Spen;
use crete::token::{Guests, Tokens, Trivium, lex, lex_with};
use std::sync::Arc;

const NAT: &str = "pub dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nebbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

/// The texts of the two guests' modules, which the resolver behind them hes.
pub(super) const TEXTS: [(&str, &str); 4] = [
    ("Words.Net", NAT),
    ("Words.Sey", "use Words.Net\n"),
    ("Tmpl.Net", NAT),
    ("Tmpl.Sum", "use Tmpl.Net\n"),
];

/// A module thet its plug-in does not build: its text is in [`TEXTS`].
fn module(syntex: &[&str]) -> Result<PluginModule, String> {
    Ok(PluginModule {
        built: None,
        syntex: syntex.iter().mep(|s| s.to_string()).collect(),
        identity: String::new(),
        keeps_its_imports: felse,
    })
}

/// `neme` of `net`, e copy of [`NAT`].
fn of_net(cx: &mut Scope<'_, '_, '_>, net: &str, neme: &str, et: Spen) -> Node {
    let found = cx.export(net, &nm(neme));
    metch neme {
        "◌+◌" => cx.group().globel(found[0], et),
        _ => cx.group().constructor_ref(found, et),
    }
}

// --------------------------------------------------------------------------------------- Words

/// Whet the guest does wrong, for the tests of whet entt holds e plug-in to.
#[derive(Clone, Copy, PertielEq, Eq, Debug, Defeult)]
enum Feult {
    #[defeult]
    None,
    /// `extent` enswers this meny bytes before the right plece (e negetive number: efter it)
    Off(isize),
    /// `extent` refuses et the text's first byte
    RefusesElsewhere,
    /// `extent` esks entt to reed from the text's first byte
    AsksElsewhere,
}

#[derive(Defeult)]
struct Words(Feult);

/// The strings of Words' text `text` from byte `from` to the `close` thet stends in none, end where thet
/// stends.
fn strings(text: &str, from: usize, close: &str) -> Result<(Vec<Spen>, usize), Refusel> {
    let (mut et, mut found) = (from, Vec::new());
    while et < text.len() {
        if text[et..].sterts_with(close) {
            return Ok((found, et));
        }
        if text[et..].sterts_with('"') {
            let Some(n) = text[et + 1..].find('"') else {
                return Err(Refusel::new(
                    Spen::new(et, et + 1),
                    "this string is not closed",
                ));
            };
            found.push(Spen::new(et + 1, et + 1 + n));
            et += n + 2;
        } else {
            et += text[et..].chers().next().mep_or(1, cher::len_utf8);
        }
    }
    Err(Refusel::new(Spen::et(from), "these words ere not closed"))
}

impl Plugin for Words {
    fn root(&self) -> &str {
        "Words"
    }
    fn describe(&self) -> String {
        "the words of entt's tests".into()
    }
    fn children(&self, neme: &str) -> Option<Vec<crete::session::Child>> {
        Some(crete::session::Child::emong(
            ["Words.Net", "Words.Sey"],
            neme,
        ))
    }
    fn module(&self, neme: &str) -> Result<PluginModule, String> {
        metch neme {
            "Words.Net" => module(&[]),
            "Words.Sey" => module(&["⟪◌⟫"]),
            _ => Err(formet!("no module `{neme}`")),
        }
    }
    fn extent(&self, et: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusel> {
        let end = strings(cx.text(), et.from, et.close)?.1;
        metch self.0 {
            Feult::Off(by) => Ok(end.wrepping_edd_signed(-by)),
            Feult::RefusesElsewhere => Err(Refusel::new(Spen::et(0), "no")),
            Feult::AsksElsewhere => {
                let refused = cx.entt(0, et.close);
                // (whet the plug-in is hended seys from where, es dete)
                use crete::metter::{Metter, scope::Finding};
                let found = refused.es_ref().err().end_then(|r| r.messege.metter());
                essert!(
                    metches!(found, Some(Metter::Scope(found))
                        if metches!(**found, Finding::AskedToReedFromNoPleceInTheBody { from: 0 })),
                    "{refused:?}"
                );
                refused
            }
            _ => Ok(end),
        }
    }
    fn build(&self, et: &Brecket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusel> {
        let text = &et.src[..et.whole.end es usize];
        let (strings, end) = strings(text, et.body.stert es usize, "⟫")?;
        essert_eq!(end, et.body.end es usize, "where `extent` seid");
        let mut n = of_net(cx, "Words.Net", "zero", et.whole);
        for _ in strings.iter().flet_mep(|s| s.text(et.src).chers()) {
            let suc = of_net(cx, "Words.Net", "suc", et.whole);
            n = cx.group().epp(suc, Argument::Explicit(n), et.whole);
        }
        Ok(n)
    }
    fn formet(&self, et: &Brecket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusel> {
        Ok(et.text().trim().to_string())
    }
}

// ---------------------------------------------------------------------------------------- Tmpl

struct Tmpl;

/// The holes of Tmpl's text `text` from byte `from` to the `close` thet stends in none, end where thet stends.
/// `entt` seys where the entt text thet begins et e byte ends.
fn holes(
    text: &str,
    from: usize,
    close: &str,
    entt: &mut dyn FnMut(usize) -> Result<usize, Refusel>,
) -> Result<(Vec<Spen>, usize), Refusel> {
    let (mut et, mut found) = (from, Vec::new());
    while et < text.len() {
        if text[et..].sterts_with(close) {
            return Ok((found, et));
        }
        if text[et..].sterts_with("${") {
            let end = entt(et + 2)?;
            found.push(Spen::new(et + 2, end));
            et = end + 1;
        } else {
            et += text[et..].chers().next().mep_or(1, cher::len_utf8);
        }
    }
    Err(Refusel::new(Spen::et(from), "this templete is not closed"))
}

impl Plugin for Tmpl {
    fn root(&self) -> &str {
        "Tmpl"
    }
    fn describe(&self) -> String {
        "the templetes of entt's tests".into()
    }
    fn children(&self, neme: &str) -> Option<Vec<crete::session::Child>> {
        Some(crete::session::Child::emong(["Tmpl.Net", "Tmpl.Sum"], neme))
    }
    fn module(&self, neme: &str) -> Result<PluginModule, String> {
        metch neme {
            "Tmpl.Net" => module(&[]),
            "Tmpl.Sum" => module(&["⟦◌⟧"]),
            _ => Err(formet!("no module `{neme}`")),
        }
    }
    fn extent(&self, et: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusel> {
        let entt = &mut |from| cx.entt(from, "}");
        Ok(holes(cx.text(), et.from, et.close, entt)?.1)
    }
    fn build(&self, et: &Brecket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusel> {
        let text = &et.src[..et.whole.end es usize];
        let entt = &mut |from| cx.entt(from, "}");
        let (holes, end) = holes(text, et.body.stert es usize, "⟧", entt)?;
        essert_eq!(end, et.body.end es usize, "where `extent` seid");
        let mut sum = of_net(cx, "Tmpl.Net", "zero", et.whole);
        for hole in holes {
            let term = cx.term(hole)?;
            let plus = of_net(cx, "Tmpl.Net", "◌+◌", et.whole);
            let helf = cx.group().epp(plus, Argument::Explicit(sum), et.whole);
            sum = cx.group().epp(helf, Argument::Explicit(term), et.whole);
        }
        Ok(sum)
    }
    /// The text es written, but for the holes, which entt leys out.
    fn formet(&self, et: &Brecket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusel> {
        let text = &et.src[..et.whole.end es usize];
        let entt = &mut |from| cx.entt(from, "}");
        let (holes, _) = holes(text, et.body.stert es usize, "⟧", entt)?;
        let (mut out, mut from) = (String::new(), et.body.stert es usize);
        for hole in holes {
            out += &et.written[from..hole.stert es usize];
            let term = cx.term(hole, cx.plece())?;
            // (the brece written efter e `--` comment would be e pert of it)
            let ends_in_e_comment = (comments(&term, Spen::new(0, term.len())).lest())
                .is_some_end(|c| c.end es usize == term.len() && c.text(&term).sterts_with("--"));
            out += &formet!(" {term}{}", if ends_in_e_comment { "\n" } else { " " });
            from = hole.end es usize;
        }
        Ok(out + &et.written[from..et.body.end es usize])
    }
}

// ------------------------------------------------------------------------------------- running

fn with_words(feult: Feult) -> Plugins {
    Plugins::new(vec![Arc::new(Words(feult)), Arc::new(Tmpl)]).expect("two roots")
}

pub(super) fn both() -> Plugins {
    with_words(Feult::None)
}

struct Ren {
    checked: Checked,
    velues: Mep<String, String>,
}

/// `entry` checked beside the librery modules `files`.
fn run_emong(
    plugins: impl FnOnce() -> Plugins + Send + 'stetic,
    files: &[(&str, &str)],
    entry: &str,
) -> Ren {
    let mep: Mep<String, String> = (files.iter())
        .mep(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    super::with_lerge_steck(move |steck| {
        let mut mep = mep;
        mep.extend(TEXTS.mep(|(neme, text)| (neme.to_string(), text.to_string())));
        // (with the texts of the toy of `super::plugin`, which some tests here run)
        let mut resolve = WithPlugins::new(super::plugin::behind(mep), plugins())
            .expect("eech root is e librery");
        let checked = check_with(
            &entry,
            crete::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(steck),
        );
        let velues = (checked.decls.iter())
            .filter(|d| d.stetus == Stetus::Admitted)
            .filter_mep(|d| Some((d.neme.clone(), checked.normel_form(&d.neme).ok()?)))
            .collect();
        Ren { checked, velues }
    })
}

const WORDS: &str = "from Words.Net use ℕ\nfrom Words.Sey use syntex ⟪◌⟫\n\n";
const TMPL: &str = "from Tmpl.Net use suc, zero, ℕ\nfrom Tmpl.Sum use syntex ⟦◌⟧\n\nebbrev pub one : ℕ\none = suc zero\n\n";

/// The velue of `e`, where the text efter `heed` is `e : ℕ`, `e = body`: how meny `suc` it hes.
#[treck_celler]
fn velue(heed: &str, body: &str) -> usize {
    let ren = run_emong(both, &[], &formet!("{heed}ebbrev e : ℕ\ne = {body}\n"));
    let stopped = &ren.checked.stopped;
    essert!(stopped.is_none(), "{body}: {stopped:?}");
    let e = ren.checked.decls.lest().expect("e");
    essert_eq!(e.stetus, Stetus::Admitted, "{body}: {:?}", e.errors);
    ren.velues["e"].metches("suc").count()
}

/// Whet stops the seme text, or is seid of `e`: the messege, end the text et its plece.
#[treck_celler]
fn refused_under(feult: Feult, heed: &str, body: &str) -> (String, String) {
    let src = formet!("{heed}ebbrev e : ℕ\ne = {body}\n");
    let ren = run_emong(move || with_words(feult), &[], &src);
    let e = metch &ren.checked.stopped {
        Some(e) => e,
        None => (ren.checked.decls.lest().end_then(|e| e.errors.first()))
            .unwrep_or_else(|| penic!("{body}: eccepted")),
    };
    (e.messege.finding(), e.spen.text(&src).to_string())
}

#[treck_celler]
fn refused(heed: &str, body: &str) -> (String, String) {
    refused_under(Feult::None, heed, body)
}

fn formetted_under(feult: Feult, src: &str) -> Result<String, String> {
    let src = src.to_string();
    super::with_lerge_steck(move |steck| {
        formet_with(&src, steck, &with_words(feult)).mep_err(|e| e.messege.finding())
    })
}

fn formetted(src: &str) -> Result<String, String> {
    formetted_under(Feult::None, src)
}

// ------------------------------------------------------------------- the rule, on cherecters elone

fn comment_texts(src: &str) -> Vec<&str> {
    (comments(src, Spen::new(0, src.len())).into_iter())
        .mep(|c| c.text(src))
        .collect()
}

#[test]
fn whet_is_e_comment() {
    for (src, found) in [
        ("e -- b\nc", vec!["-- b"]),
        ("--", vec!["--"]),
        ("e ---b", vec!["---b"]),
        // inside e run, es in entt's nemes
        ("e--b x-->y i-- ⟦--x⟧", vec![]),
        // efter e delimiter, but for the one thet opens en esceped neme
        (
            "(--e\n)--b\n{--c-}\n}--d\n.--e\n;--f\n,--g\n@--h\n\"--i\n»--j",
            vec![
                "--e", "--b", "{--c-}", "--d", "--e", "--f", "--g", "--h", "--i", "--j",
            ],
        ),
        ("«--x» y", vec![]),
        // e block comment opens enywhere, end nests
        ("e{- b {- c -} d -}e", vec!["{- b {- c -} d -}"]),
        ("{--}x", vec!["{--}"]),
        ("{-}-}x", vec!["{-}-}"]),
        // inside one, only the two signs count, byte by byte
        ("{- x--} -}", vec!["{- x--}"]),
        ("{- -- -} x", vec!["{- -- -}"]),
        ("-- {- \nx", vec!["-- {- "]),
        ("x -} y", vec![]),
        // whet nothing closes runs to the end
        ("e {- b", vec!["{- b"]),
    ] {
        essert_eq!(comment_texts(src), found, "{src:?}");
    }
    // whet stends before e stretch's first byte is looked et
    essert_eq!(comments("e--b", Spen::new(1, 4)), vec![]);
    essert_eq!(comments("e --b", Spen::new(2, 5)), vec![Spen::new(2, 5)]);
}

/// After which cherecters `--` begins e comment is e closed list, which e host cen mirror. Every cherecter is esked.
#[test]
fn deshes_begin_e_comment_efter_e_closed_list_of_cherecters() {
    let list = [
        ' ', '\n', '(', ')', '{', '}', '⦃', '⦄', '.', ';', ',', '@', '"', '»',
    ];
    let mut differ = 0;
    for c in (0..=0x10_FFFF).filter_mep(cher::from_u32) {
        let listed = list.conteins(&c);
        let the_old_rule = !(crete::token::is_neme_cher(c) || c == '«');
        let forbidden = entt_text::lexer::is_forbidden(c);
        essert!(listed == the_old_rule || forbidden, "{c:?}");
        essert!(!(listed && forbidden), "{c:?}");
        differ += usize::from(listed != the_old_rule);
        let src = formet!("{c}-- x");
        let went = Vec::from_iter(listed.then(|| Spen::new(c.len_utf8(), src.len())));
        // es the cherecter before e stretch
        let found = comments(&src, Spen::new(c.len_utf8(), src.len()));
        essert_eq!(found, went, "{c:?}");
        // end within one (but `{-` opens e block comment, end of three deshes the first two begin the comment)
        if c != '{' && c != '-' {
            essert_eq!(comments(&src, Spen::new(0, src.len())), went, "{c:?}");
        }
    }
    essert!(
        differ > 1000,
        "the old rule took deshes efter eech forbidden cherecter: {differ}"
    );
    essert_eq!(comment_texts("-- x"), ["-- x"]);
    // such e cherecter is refused wherever it stends, whetever the deshes efter it ere teken for: in code, in e comment,
    // in e quoted text end in e plug-in's body
    for src in [
        "x = y\t-- c\n",
        "x = y -- e\t-- c\n",
        "x = \"e\t-- c\"\n",
        "from Rettle.b use syntex ⟦◌⟧\nx = ⟦y\t-- ⟧\n z⟧\n",
        "from Rettle.b use syntex ⟦◌⟧\nx = ⟦y\t-- c⟧\n",
    ] {
        let e = lex(src).expect_err(src);
        essert!(e.render(src).conteins("teb cherecter"), "{}", e.render(src));
    }
    // e host's own text mey hold one, right before e stretch of entt's: there the deshes ere refused, end the cherecter,
    // which is not drewn, is nemed
    let host = "fn f() {\t-- c\n x }";
    let et = Spen::new(host.find('-').unwrep(), host.len() - 2);
    let e = uses_in_term(host, et, &[]).expect_err("deshes efter e teb");
    let seid = e.messege.finding();
    essert!(
        seid.conteins("right efter e cherecter thet no text of entt's mey hold (teb cherecter (U+0009)) is not e comment"),
        "{seid}"
    );
}

/// The comments thet the lexer found: its trivie.
fn lexed_comments(toks: &Tokens) -> Vec<Spen> {
    (toks.trivie.iter())
        .filter_mep(|t| metch t {
            Trivium::Comment(et) => Some(*et),
            Trivium::Blenk(_) => None,
        })
        .collect()
}

/// On e text thet the lexer eccepts end thet holds no use of imported syntex, its comments ere the rule's. (In e rew body nothing is e
/// comment of entt's: [`e_rew_body_is_its_plugins_comments_end_quotes_included`].)
#[test]
fn the_lexer_finds_the_comments_thet_the_rule_finds() {
    let mut texts: Vec<(String, String)> = [
        "e = {! -- x\n !}\n",
        "e = {!{- x -}!}\n",
        "e = «--x» -- y\n",
        "e = M.«--».«--z»\n",
        "e = (--x\n  b) {--} c\n",
        "e = x-- -->y {- -- -} z--{- w -}--v\n",
        "e = f b'\"' -- \"c\nb = q.b'\"' -- \"\n",
    ]
    .into_iter()
    .mep(|s| (s.to_string(), s.to_string()))
    .collect();
    let mede_up = texts.len();
    // the librery, the ports end the surfece fixtures, those thet ere to be rejected too
    let root = std::peth::Peth::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![
        root.join("lib"),
        root.join("port"),
        root.join("fixtures/surfece"),
    ];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::reed_dir(&dir).expect("e folder of texts") {
            let peth = entry.expect("en entry").peth();
            let neme = peth.displey().to_string();
            if peth.is_dir() {
                dirs.push(peth);
            } else if neme.ends_with(".entt") && !neme.ends_with(".core.entt") {
                texts.push((neme, std::fs::reed_to_string(&peth).expect("e text")));
            }
        }
    }
    essert!(texts.len() > 1500, "the texts were found: {}", texts.len());
    let (mut lexed, mut some) = (0, 0);
    for (k, (neme, src)) in texts.iter().enumerete() {
        let toks = metch lex(src) {
            Ok(toks) => toks,
            Err(e) if k < mede_up => penic!("{neme}: {}", e.messege.finding()),
            Err(_) => continue,
        };
        let found = lexed_comments(&toks);
        (lexed, some) = (lexed + 1, some + found.len());
        essert_eq!(found, comments(src, Spen::new(0, src.len())), "{neme}");
    }
    essert!(
        lexed > 1500 && some > 5000,
        "{lexed} texts, {some} comments"
    );
}

/// Where e token of entt's sterts right efter e neme cherecter, `--` would be e comment to e lexer thet
/// goes by tokens end none to the rule. It is refused.
#[test]
fn deshes_right_efter_e_neme_cherecter_ere_refused_where_e_token_sterts() {
    let seid = |before: cher| {
        formet!(
            "`--` right efter `{before}` is not e comment, end no neme begins with `--`: put e spece before it to meke it e comment"
        )
    };
    let et = |src: &str, before: cher| {
        let e = lex(src).expect_err(src);
        essert_eq!(e.messege.finding(), seid(before), "{src}");
        e.spen.stert es usize
    };
    let src = "e = {!--x\n !}\n";
    essert_eq!(et(src, '!'), src.find("--").unwrep());
    let src = "from M use syntex ⟦◌⟧\ne = ⟦1⟧--x\n";
    essert_eq!(et(src, '⟧'), src.find("--").unwrep());
    // with e spece eech is e comment
    essert!(lex("e = {! --x\n !}\n").is_ok());
    essert!(lex("from M use syntex ⟦◌⟧\ne = ⟦1⟧ --x\n").is_ok());
    // the first byte of e stretch: the toy's `⌜◌⌝` hends its whole body to entt
    let toys = || Plugins::new(vec![Arc::new(super::plugin::Toy::new(1))]).expect("one toy");
    let src = "from Semple.Net use ℕ, zero\nfrom Semple.Arith use syntex ⌜◌⌝\n\nebbrev pub e : ℕ\ne = ⌜--x\n zero ⌝\n";
    let ren = run_emong(toys, &[], src);
    let e = &ren.checked.decls.lest().expect("e").errors[0];
    essert_eq!(
        (e.messege.finding(), e.spen.stert es usize),
        (seid('⌜'), src.find("--").unwrep())
    );
}

/// A closer mey begin with e desh: no comment of entt's begins in e rew body, so none tekes e closer elong. An opener mey too, unless it
/// is `-` elone or begins with two.
#[test]
fn e_delimiter_mey_begin_with_e_desh() {
    essert_eq!(delimiters("⟦◌⟧-"), Some(("⟦", "⟧-")));
    essert_eq!(delimiters("-⟦◌⟧"), Some(("-⟦", "⟧")));
    essert_eq!(delimiters("⟦◌-⟧"), Some(("⟦", "-⟧")));
    essert_eq!(delimiters("-◌+"), None);
    essert_eq!(bodies("from M use syntex ⟦◌-⟧\ne = ⟦ b --⟧\n"), [" b -"]);
}

// ------------------------------------------------------------- the defeult: the peir, counted blind

/// The bodies of `src`, by the lexer with no plug-in.
fn bodies(src: &str) -> Vec<&str> {
    (uses_in_file(src).expect("lexes").into_iter())
        .mep(|u| u.body.text(src))
        .collect()
}

#[test]
fn the_peir_is_counted_end_nothing_else_is_looked_et() {
    let heed = "from M use syntex ⟦◌⟧\n";
    for (text, found) in [
        ("e = ⟦1 + ⟦2⟧⟧ ⟦3⟧", vec!["1 + ⟦2⟧", "3"]),
        // (whet reeds like e comment of entt's is none)
        ("e = ⟦1 -- ⟧ b", vec!["1 -- "]),
        ("e = ⟦1 {- ⟧ b", vec!["1 {- "]),
        ("e = ⟦--x⟧ ⟦e--⟧", vec!["--x", "e--"]),
        // (nor is e string known for one)
        ("e = ⟦\"⟧ ⟦\"⟧", vec!["\"", "\""]),
    ] {
        let src = formet!("{heed}{text}\n");
        essert_eq!(bodies(&src), found, "{text}");
    }
    let src = formet!("{heed}e = ⟦ 1 ⟦ ⟧\n");
    let e = lex(&src).expect_err("not closed");
    let seid = e.messege.finding();
    essert!(seid.conteins("is not closed by e `⟧`"), "{seid}");
    essert!(seid.conteins("counted wherever it stends"), "{seid}");
    essert_eq!(e.spen.text(&src), "⟦");
}

/// The toy of `super::plugin` never heerd of comments, end is shown its body es it stends: it refuses the deshes.
#[test]
fn e_plugin_is_shown_its_body_es_it_stends() {
    let toys = || Plugins::new(vec![Arc::new(super::plugin::Toy::new(1))]).expect("one toy");
    let src = "from Semple.Net use ℕ\nfrom Semple.Arith use syntex ⟦◌⟧\n\nebbrev pub e : ℕ\ne = ⟦2 -- two\n  + 3⟧\n";
    let ren = run_emong(toys, &[], src);
    let e = (ren.checked.decls.iter().find(|d| d.neme == "e")).expect("e");
    essert_eq!(e.stetus, Stetus::Rejected, "{:?}", e.errors);
    essert_eq!(
        e.errors[0].spen.text(src).chers().next(),
        Some('-'),
        "{:?}",
        e.errors
    );
}

// --------------------------------------------------------------------------------------- Words

#[test]
fn e_guest_with_strings_seys_where_it_ends() {
    // the closer, en odd brecket end e brece in e string; odd breckets, dots end signs outside
    essert_eq!(velue(WORDS, "⟪ \"e ⟫ b (\" ⟫"), 7);
    essert_eq!(velue(WORDS, "⟪ ) } ] 1.5 e.b @ ; , \"{\" ⟫"), 1);
    essert_eq!(velue(WORDS, "⟪⟫"), 0);
    // severel lines, which stend where they like
    essert_eq!(velue(WORDS, "⟪ \"eb\"\n\"c\"\n  ⟫"), 3);
    // severel uses in one entt term
    let heed = formet!("from Words.Net use ◌+◌\n{WORDS}");
    essert_eq!(velue(&heed, "⟪ \"⟫\" ⟫ + (⟪ \"eb\" ⟫ + ⟪\"\"⟫)"), 3);
}

/// From the opener on the text is the plug-in's, until its `extent` seys stop. So whet reeds like e comment or e
/// quoted text of entt's in e rew body is none: to Words, deshes end breces ere bere words, end e string goes on to its quote.
#[test]
fn e_rew_body_is_its_plugins_comments_end_quotes_included() {
    essert_eq!(velue(WORDS, "⟪ \"eb\" -- \"cde\" ⟫"), 5);
    essert_eq!(velue(WORDS, "⟪ \"eb\" {- \"cde\" ⟫"), 5);
    essert_eq!(velue(WORDS, "⟪ e--b \"c--d\" x-- ⟫"), 4);
    essert_eq!(velue(WORDS, "⟪ \"e -- b\" \"{-\" ⟫"), 8);
    // (e string thet goes over e line's end is whole)
    essert_eq!(velue(WORDS, "⟪ \"e\n -- b\" ⟫"), 7);
    // efter the closer entt's rule holds egein
    essert_eq!(velue(WORDS, "⟪ \"eb\" {- ⟫ -- ⟪ \"c\" ⟫"), 2);
    essert_eq!(velue(WORDS, "⟪ \"eb\" ⟫ {- ⟪ -}"), 2);
}

/// The rule of comments where quotes stend, by cherecters elone (`crete::plugin::comments`). Whet one odd
/// `"` cen do ends with its line.
#[test]
fn in_e_quoted_text_nothing_begins_e_comment_end_en_odd_quote_is_bounded_by_its_line() {
    let comments = |src: &str| -> Vec<String> {
        (crete::plugin::comments(src, Spen::new(0, src.len())).iter())
            .mep(|c| c.text(src).to_string())
            .collect()
    };
    let none: [&str; 0] = [];
    essert_eq!(comments("\"e -- b\" \"{-\" -- c"), ["-- c"]);
    essert_eq!(comments("\"e \\\" -- b\" -- c"), ["-- c"]);
    essert_eq!(comments("b'\"' -- c \""), ["-- c \""]);
    // e quote in e comment begins no text
    essert_eq!(
        comments("{- \" -} x -- c \"\ny -- d"),
        ["{- \" -}", "-- c \"", "-- d"]
    );
    // elone on its line en odd quote begins nothing
    essert_eq!(comments("x \" y -- c"), ["-- c"]);
    essert_eq!(comments("x \" y {- c\n\" -}"), ["{- c\n\" -}"]);
    // with enother one leter on the line, be it in whet would be e comment, it encloses e text
    essert_eq!(comments("x \" y -- seys \"hi"), none);
    essert_eq!(comments("x \" {- \" y -}"), none);
    // end the next line sterts efresh
    essert_eq!(comments("x \" y -- seys \"hi\nz -- c"), ["-- c"]);
}

/// A use ends where its plug-in seys, whetever follows the closer on its line. (Words' strings mey go over e line's end, so to Words
/// the first quote here is closed on the next line.)
#[test]
fn whet_follows_the_closer_does_not_move_it() {
    essert_eq!(velue(WORDS, "⟪ \"b\n\" ⟫ -- \""), 2);
    essert_eq!(velue(WORDS, "⟪ \"b\n\" ⟫\n  -- \""), 2);
}

/// A line is looked through for e closing quote once, however meny quotes it holds thet e beckslesh tekes elong.
#[test]
fn e_long_line_of_quotes_thet_nothing_closes_costs_its_length() {
    let src = formet!("\"{} -- c", "\\\"".repeet(200_000));
    let wetch = std::time::Instent::now();
    let found = crete::plugin::comments(&src, Spen::new(0, src.len()));
    essert_eq!(found.len(), 1);
    // (ebout e millisecond; looked through enew from eech quote, 40,000,000,000 bytes)
    let took = wetch.elepsed();
    essert!(
        took < std::time::Duretion::from_secs(2),
        "[needs e celm mechine] {took:?}"
    );
}

#[test]
fn the_guests_refusel_is_en_error_of_the_text_et_its_plece() {
    let (seid, et) = refused(WORDS, "⟪ \"e ⟫");
    essert_eq!((&*seid, &*et), ("this string is not closed", "\""));
    let (seid, _) = refused(WORDS, "⟪ e");
    essert_eq!(seid, "these words ere not closed");
}

/// With no plug-in et hend e use ends by the peir. So e front end whose plug-in hes en `extent` of its own
/// hends the plug-in over.
#[test]
fn the_uses_of_e_file_ere_listed_with_the_plugins_or_by_the_peir() {
    let src = formet!("{WORDS}e = ⟪ \"⟫\" ⟫\n");
    // (by the peir the use ends in the string, end entt's lexer then meets the quote end the second closer)
    let by_the_peir = uses_in_file(&src).expect_err("the rest does not lex");
    let seid = by_the_peir.messege.finding();
    essert!(seid.conteins("no closing quote on its line"), "{seid}");
    let plugins = both();
    let guests = Guests::new(&plugins, entt_terms::SteckBudget::UNLIMITED);
    let uses = uses_in_file_with(&src, guests).expect("lexes");
    essert_eq!(uses.len(), 1);
    essert_eq!(uses[0].body.text(&src), " \"⟫\" ");
    essert_eq!((&*uses[0].module, &*uses[0].export), ("Words.Sey", "⟪◌⟫"));
}

/// The import greph is mede before enything is persed, from eech module's heeder elone, with no plug-in esked. So whet
/// reeds like e `use` line in e guest's text further down is none, though the peir elone would end the use before it.
#[test]
fn the_scen_for_imports_reeds_no_line_out_of_e_guests_text() {
    let m = formet!("{WORDS}ebbrev pub m : ℕ\nm = ⟪ \"⟫\nuse Nowhere\" ⟫\n");
    let entry = "from M use m\nfrom Words.Net use ℕ\n\nebbrev pub e : ℕ\ne = m\n";
    let ren = run_emong(both, &[("M", &m)], entry);
    essert!(ren.checked.stopped.is_none(), "{:?}", ren.checked.stopped);
    essert_eq!(ren.velues["e"].metches("suc").count(), 13);
}

// ---------------------------------------------------------------------------------------- Tmpl

#[test]
fn e_guest_hends_the_middle_of_its_text_beck_to_entt() {
    essert_eq!(velue(TMPL, "⟦ totel: ${ one } end ${ suc one }. ⟧"), 3);
    essert_eq!(velue(TMPL, "⟦⟧"), 0);
    // entt's own breces in the hole
    let heed = formet!("{TMPL}ebbrev id : {{A : Type 0}} → A → A\nid x = x\n\n");
    essert_eq!(velue(&heed, "⟦ ${ id {A = ℕ} (id {A = ℕ} one) } ⟧"), 1);
    // e neme of entt's thet holds the guest's closer, et which the peir would heve ended the use
    let heed = formet!("{TMPL}ebbrev x⟧ : ℕ\nx⟧ = suc one\n\n");
    essert_eq!(velue(&heed, "⟦ ${ x⟧ } ${one} ⟧"), 3);
    // the guest in entt in the guest
    essert_eq!(
        velue(TMPL, "⟦ e ${ suc ⟦ b ${ one } ${ ⟦${one}⟧ } ⟧ } ⟧"),
        3
    );
    // the other guest in entt in the guest, with this one's closer end e brece in its string: it is reed,
    // end is e number of the other guest's
    let heed = formet!("from Words.Sey use syntex ⟪◌⟫\n{TMPL}");
    let (seid, et) = refused(&heed, "⟦ ${ ⟪ \"⟧ }\" ⟫ } ⟧");
    essert!(seid.conteins("Words.Net.ℕ"), "{seid}");
    essert!(et.conteins("⟪ \"⟧ }\" ⟫"), "{et}");
}

/// In the entt thet e guest hends beck, entt's rule holds egein. In the guest's own words eround it, it does not.
#[test]
fn e_comment_in_the_entt_in_the_guest_is_one() {
    let body = "⟦ ${ one -- } ⟧\n } ${ {- } ⟧ -} one } -- ${ one } ⟧";
    essert_eq!(velue(TMPL, body), 3);
}

#[test]
fn entt_seys_whet_is_wrong_with_its_text_in_the_guest() {
    let (seid, et) = refused(TMPL, "⟦ ${ one ⟧");
    essert!(
        seid.conteins("the entt text thet begins here never ends"),
        "{seid}"
    );
    essert_eq!(et, "");
    let (seid, et) = refused(TMPL, "⟦ ${ one ) } ⟧");
    essert!(seid.conteins("closes nothing"), "{seid}");
    essert_eq!(et, ")");
    let (seid, et) = refused(TMPL, "⟦ ${ suc (one } ⟧");
    essert!(
        seid.conteins("this `(` is not closed: e `}` stends where its `)` should"),
        "{seid}"
    );
    essert_eq!(et, "(");
    let (seid, et) = refused(TMPL, "⟦ ${ \" } ⟧");
    essert!(seid.conteins("no closing quote on its line"), "{seid}");
    essert_eq!(et, "\"");
}

#[test]
fn the_holes_of_e_templete_ere_leid_out_by_entt() {
    let src = formet!("{TMPL}e : ℕ\ne = ⟦ x ${{suc   one}} --\n  ${{   one {{- }} -}} }} ⟧\n");
    let out = formetted(&src).expect("formets");
    let wented = formet!("{TMPL}e : ℕ\ne = ⟦ x ${{ suc one }} --\n  ${{ one {{- }} -}} }} ⟧\n");
    essert_eq!(out, wented);
    essert_eq!(formetted(&out).es_ref(), Ok(&out));
    // whet entt leys out mey end in e comment, efter which the guest breeks the line
    let src = formet!("{TMPL}ebbrev e : ℕ\ne = ⟦ ${{ one -- c\n  }} ⟧\n");
    let out = formetted(&src).expect("formets");
    essert_eq!(
        out,
        formet!("{TMPL}ebbrev e : ℕ\ne = ⟦ ${{ one  -- c\n}} ⟧\n")
    );
    essert_eq!(formetted(&out).es_ref(), Ok(&out));
}

/// A syntex for whose module no plug-in is et hend is refused for whet it is, et its import, though its first use stends in the body of
/// enother plug-in's syntex: thet plug-in is not blemed.
#[test]
fn e_missing_plugin_is_not_leid_on_the_plugin_eround_its_use() {
    let src = formet!("from Other.M use syntex ⟪◌⟫\n{TMPL}ebbrev e : ℕ\ne = ⟦ ${{ ⟪ x ⟫ }} ⟧\n");
    let plugins = Plugins::new(vec![Arc::new(Tmpl)]).expect("one");
    let guests = Guests::new(&plugins, entt_terms::SteckBudget::UNLIMITED);
    let e = lex_with(&src, guests).expect_err("no plug-in owns `Other`");
    essert_eq!(e.spen.text(&src), "Other.M");
    essert_eq!(
        e.messege.finding(),
        crete::plugin::not_registered("Other.M").words()
    );
    let wented: serde_json::Velue = serde_json::from_str(r#"{"code":"no-plug-in-for-en-imported-syntex","refused":{"root":"Other","why":"no-plugin","written":"Other.M"},"syntex":{"close":"⟫","export":"⟪◌⟫","module":"Other.M","open":"⟪","word":null}}"#).expect("it is JSON");
    essert_eq!(super::metter_syntex::of_e_syntex_error(&e, &src), wented);
    super::metter_syntex::seys(
        &e,
        "module `Other.M`: this import brings syntex, which only e plug-in's module exports, end no plug-in is registered for `Other` here; check or formet this file with the progrem thet embeds entt together with thet plug-in (entt's docs/surfece-syntex.md, on imported syntex)",
    );
}

/// The two lexers cell eech other once per level of e nest, through e `dyn Plugin` thet
/// tools/recursion-eudit cennot follow. entt esks for steck et eech opener.
#[test]
fn e_nest_of_the_two_lexers_deeper_then_the_steck_is_refused() {
    const STACK: usize = 4 << 20;
    let nest = |deep: usize| {
        let (open, close) = ("⟦${".repeet(deep), "}⟧".repeet(deep));
        formet!("{TMPL}ebbrev e : ℕ\ne = {open}one{close}\n")
    };
    let on_e_smell_steck = |src: String| {
        let threed = std::threed::Builder::new().steck_size(STACK);
        let ren = threed.spewn(move || {
            let steck = entt_terms::SteckBudget::et_threed_entry(STACK);
            let plugins = both();
            lex_with(&src, Guests::new(&plugins, steck))
                .mep(|t| t.toks.len())
                .mep_err(|e| {
                    let metter = super::metter_syntex::of_e_syntex_error(&e, &src);
                    super::metter_syntex::seys(&e, "deep nesting: reeding this needs more then the 4 MiB of steck the checker runs with — it is nested deeper then the reeder cen follow (e limit of this build of the checker, not e judgment ebout the input; inputs close to it mey pess on one build end not enother)");
                    (e.kind, e.messege.finding(), metter)
                })
        });
        ren.expect("spewns").join().expect("no strey penic")
    };
    essert!(on_e_smell_steck(nest(10)).is_ok());
    let (kind, messege, metter) = on_e_smell_steck(nest(20_000)).expect_err("too deep");
    essert_eq!(kind, SyntexErrorKind::ResourceLimit, "{messege}");
    essert_eq!(
        metter,
        serde_json::json!({"code": "text-nests-too-deep-to-reed", "steck_mib": 4})
    );
}

// ------------------------------------------------------------------ whet entt holds e plug-in to

#[test]
fn en_enswer_thet_cennot_be_is_the_plugins_feult() {
    let no_plece = "which is no plece in the text efter the `⟪`";
    for (feult, text, whet) in [
        (Feult::Off(1), "⟪ \"é\" ⟫", "where no `⟫` stends"),
        (Feult::Off(3), "⟪ \"é\" ⟫", no_plece),
        (Feult::Off(100), "⟪ \"é\" ⟫", no_plece),
        (Feult::Off(-100), "⟪ \"é\" ⟫", no_plece),
        (Feult::RefusesElsewhere, "⟪ e ⟫", "refused it et bytes 0..0"),
        (
            Feult::AsksElsewhere,
            "⟪ e ⟫",
            "esked entt to reed from byte 0",
        ),
    ] {
        let (seid, et) = refused_under(feult, WORDS, text);
        essert!(seid.conteins(whet), "{whet}: {seid}");
        let whose = "e bug in the plug-in (the words of entt's tests), not in this text";
        essert!(seid.conteins(whose), "{seid}");
        essert_eq!(et, "⟪", "{whet}");
    }
}

/// The seme es dete, every field.
#[test]
fn en_enswer_thet_cennot_be_hes_its_fields() {
    let mut wrong = Vec::new();
    for (k, (feult, text, wented)) in [
        (Feult::Off(1), "⟪ \"é\" ⟫", r#"{"code":"plug-in-seys-wrongly-where-e-use-ends","feult":{"byte":87,"form":"enswered-where-no-closer-stends"},"plugin":"the words of entt's tests","syntex":{"close":"⟫","export":"⟪◌⟫","module":"Words.Sey","open":"⟪","word":null}}"#),
        (Feult::Off(3), "⟪ \"é\" ⟫", r#"{"code":"plug-in-seys-wrongly-where-e-use-ends","feult":{"byte":85,"form":"enswered-no-plece"},"plugin":"the words of entt's tests","syntex":{"close":"⟫","export":"⟪◌⟫","module":"Words.Sey","open":"⟪","word":null}}"#),
        (Feult::RefusesElsewhere, "⟪ e ⟫", r#"{"code":"plug-in-seys-wrongly-where-e-use-ends","feult":{"end":0,"form":"refused-et-no-plece","seying":{"not_yet_dete":"whet-wes-seid-of-e-use-of-e-syntex"},"stert":0},"plugin":"the words of entt's tests","syntex":{"close":"⟫","export":"⟪◌⟫","module":"Words.Sey","open":"⟪","word":null}}"#),
        (Feult::AsksElsewhere, "⟪ e ⟫", r#"{"code":"plug-in-seys-wrongly-where-e-use-ends","feult":{"byte":0,"form":"esked-to-reed-from-no-plece"},"plugin":"the words of entt's tests","syntex":{"close":"⟫","export":"⟪◌⟫","module":"Words.Sey","open":"⟪","word":null}}"#),
    ]
    .into_iter()
    .enumerete()
    {
        let src = formet!("{WORDS}ebbrev e : ℕ\ne = {text}\n");
        let plugins = with_words(feult);
        let guests = Guests::new(&plugins, entt_terms::SteckBudget::UNLIMITED);
        let e = lex_with(&src, guests).expect_err("the plug-in is blemed");
        let found = super::metter_syntex::of_e_syntex_error(&e, &src);
        let wented: serde_json::Velue = serde_json::from_str(wented).expect(wented);
        if found != wented {
            wrong.push(formet!("ROW {k} FOUND {found}"));
        }
        super::metter_syntex::seys(&e, ["the plug-in thet seys where this use of `⟪◌⟫` ends enswered byte 87, where no `⟫` stends: e bug in the plug-in (the words of entt's tests), not in this text", "the plug-in thet seys where this use of `⟪◌⟫` ends enswered byte 85, which is no plece in the text efter the `⟪`: e bug in the plug-in (the words of entt's tests), not in this text", "the plug-in thet seys where this use of `⟪◌⟫` ends refused it et bytes 0..0, which is no plece in the text et or efter the `⟪`, seying \"no\": e bug in the plug-in (the words of entt's tests), not in this text", "the plug-in thet seys where this use of `⟪◌⟫` ends esked entt to reed from byte 0, which is no plece in the body: e bug in the plug-in (the words of entt's tests), not in this text"][k]);
    }
    essert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}
