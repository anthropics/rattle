











                _ => None,
                Item::Data(d) => ItemRef::Data(d),
                Item::Def(d) => ItemRef::Def(d),
                Item::Record(r) => ItemRef::Record(r),
                ItemRef::Def(d) if how == Written::WithNoBodies => Some((d, Vec::new())),
            .iter()
            .zip(written(modules, Written::OverTheBuiltIn))
            let body = encode_with(&lists, from, &items, &|x| s.data_sig(x).cloned());
            let from = Source::of(s.globals());
            let grant = TrustedAdmission::granted_by_the_user();
            let items = Vec::from_iter(s.items().iter().map(|it| match *it {
            let left_out = items.iter().filter_map(|it| match *it {
            let lists = NodeLists::leaving_out(std::sync::Arc::new(left_out.collect()));
            let mut s = Session::on_globals(&mut g);
            s.load_trusted(text, grant).expect("it is read");
            sealed(module, items.len(), &body.expect("it is written"), lines)
            self.put(&format!("{into}/{}.oantt", it[0]), bytes);
            }));
            });
        "--@ antt-checked {}\n--@ module {module}\n{lines}{holes}--@ shows 3\n{reads}--@ items {count}\n{directory}--@ digest -\n--@ body {}\n",
        all.extend(*bytes);
        all.extend(b"\n".iter().take(bytes.len() % 2));
        all.extend(format!("{name:<48}{:<10}`\n", bytes.len()).bytes());
        body.len()
        built_in::FORMAT,
        built_in::load(&mut g, &Pool::new(0)).expect("it is checked");
        for (it, bytes) in modules
        if_stated(directory, DIRECTORY),
        if_stated(reads, READS),
        let mut g = session(how, stack);
        self.at(into)
        SHOWS,
        sum.update(it);
        unless("holes", "--@ holes []\n"),
        unless("part", "--@ directory 2\n"),
        Vec::from_iter(modules.iter().map(|[module, text, lines]| {
        {
        }
        }))
    );
    );
    /// as in a part
    /// The folder `into`, with a file `M.oantt` for each module `M` ([`written`]).
    [head, digest.as_bytes(), rest].concat()
    ];
    all
    Alone,
    antt_terms::with_large_stack(move |stack| {
    bytes.windows(of.len()).rposition(|it| it == of.as_bytes())
    fn checked(&self, into: &str, modules: &[[&str; 3]]) -> String {
    for (name, bytes) in members {
    for it in [head, &before[..before.len() - SHOWS.len()], reads] {
    g
    if how == Written::OverTheBuiltIn {
    let (before, reads) = rest.split_at(rest.len() - reads);
    let (head, rest) = bytes.split_at(place("--@ digest ", bytes).expect("it has one"));
    let (holes, directory) = (
    let body = [items, &sections.concat()].concat();
    let digest = format!("--@ digest xxh64:{:016x}\n", sum.finish());
    let g = g.before(TrustedAdmission::granted_by_the_user(), judge);
    let g = Globals::on(stack).with_natives(natives.expect("they are there"));
    let head = format!(
    let if_stated = |line: &str, bytes| if line.is_empty() { &[][..] } else { bytes };
    let judge = Client::of(Box::new(antt_core::Far(antt_judge::Kernel::open())));
    let modules = Vec::from_iter(modules.iter().map(|it| it.map(String::from)));
    let mut all = b"!<arch>\n".to_vec();
    let mut g = Session::with_globals(g).into_globals();
    let mut sum = antt_text::checksum::Xxh64::new();
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    let reads = place("--@ reads complete", head).map_or(0, |_| READS.len());
    let reads = unless("reads", "--@ reads complete 1 4\n");
    let rest = &rest[place("\n--@ body ", rest).expect("it has one") + 1..];
    let sections = [
    let unless = |word, line: &'static str| if lines.contains(word) { "" } else { line };
    OverTheBuiltIn,
    resealed(&[head.as_bytes(), &body].concat())
    WithNoBodies,
    }
    }
    }
    }
    })
#[derive(Clone, Copy, PartialEq)]
#[expect(dead_code)]
#[path = "../../src/built_in.rs"]
#[path = "../common/mod.rs"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt-core as a program, on core texts and on checked files that are written here from core text. These tests use no elaborator; tests/with_elab holds the program to it.
/// A checked file for each module: its name, a core text over those before it, whose items are taken on trust, and more lines for its head.
/// A file of [`sealed`] with its digest made anew.
/// An `ar` archive of these members.
/// The file of `module` with these items. `lines` may say `holes`, `part` or `reads incomplete`.
/// What a body holds after its items. The program reads none of it, and the digest leaves out what the module shows.
const DIRECTORY: &[u8] = b"dd";
const READS: &[u8] = b"rrrr";
const SHOWS: &[u8] = b"sss";
enum Written {
fn archive(members: &[(&str, &[u8])]) -> Vec<u8> {
fn place(of: &str, bytes: &[u8]) -> Option<usize> {
fn resealed(bytes: &[u8]) -> Vec<u8> {
fn sealed(module: &str, count: usize, items: &[u8], lines: &str) -> Vec<u8> {
fn session(how: Written, stack: StackBudget) -> Globals {
fn written(modules: &[[&str; 3]], how: Written) -> Vec<Vec<u8>> {
impl Scratch {
mod built_in;
mod common;
mod forged;
mod honest;
mod literals;
mod mixed;
mod shown;
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::binary::{NodeLists, Source, encode_with};
use antt_text::door::client::Client;
use antt_text::{Item, Pool, Session};
use common::*;
}
}
}
}
}
}
}
}
