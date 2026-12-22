











            "an extension"
            &self,
            _: antt_terms::syntax::ConRef,
            antt_text::digest::hash_term(ts, &OnlyExtensions, t)
            bytes: bytes.into(),
            bytes: vec![3].into(),
            ext,
            ext: nat,
            h.finish(),
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
         data U : Type 0 where\n  tt : U\n\ng : \"{M}\" → U\ng = λ _. tt\n"
        "an-extension"
        "data \"{M}\" : Type 0 where\n  zero : \"{M}\"\n  suc : \"{M}\" → \"{M}\"\n\n\
        "for these tests"
        "the file's mentions lack M"
        "{mentions:?}"
        (antt_native::nat::OPS.iter()).map(|it| format!("\nnative nat operation {it}"));
        (ts.add(Tm::DataTy(u, none)), ts.add(Tm::App(f, a)))
        ) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        );
        .expect("written");
        .write(&common::HEADER, &|_| Vec::new(), &mut part)
        _ => panic!("{name} is a sort"),
        assert_eq!(
        fn con_key(
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
        fn sort_name(&self, _: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
        h.update(&m);
        let (f, a) = (ts.add(Tm::Def(function, none)), ts.add(Tm::Lit(three)));
        let (id, _) = ts.lit(Lit {
        let (three, _) = ts.lit(Lit {
        let mut h = Sha256::new();
        let mut m = Vec::new();
        let none = ts.level_args(&[]);
        let ts = g.terms();
        mentions.contains(&antt_terms::globals::ItemRef::Data(m.data)),
        read.mentions.last().expect("u").contains(&of_m),
        Some(DataName::Sort(s)) => s,
        stream::root(ts, &OnlyExtensions, t, &mut m);
        ts.add(Tm::Lit(id))
        }
        }
        }
        }
        }
        });
        });
    (antt_export::part::Part::of(&g, &whole, &|_| false).expect("it has its body"))
    ))
    );
    );
    .expect("admitted");
    // (a part names the sort too, and its header the extension)
    /// Names for a term that refers to nothing but an extension.
    antt_export::lister::list(&antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED)).len()
    assert!(
    assert!(
    assert!(!read.clean && read.admissions.iter().all(|&a| a == 1));
    assert!(!read.clean);
    assert!(!read.clean);
    assert!(!read.clean);
    assert_eq!(part.names, [M, "U", "g", "u"]);
    assert_eq!(read.admissions, expected);
    assert_eq!(read.admissions, expected);
    assert_eq!(read.admissions, vec![1; prelude()]);
    assert_eq!(read.names.last().map(String::as_str), Some("axiom"));
    assert_eq!(read.names.last().map(String::as_str), Some("u"));
    const M: &str = antt_native::nat::SORT;
    expected.extend([3, 3]);
    expected.push(2);
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    for t in [a, b, ts.add(Tm::App(a, b))] {
    g.add_assumed_definition("axiom", &[], ty).expect("a type");
    g.bind_native_literals(nat, m).expect("bound");
    impl antt_text::digest::RefNames for OnlyExtensions {
    let (a, b) = (lit(b"\x01\x02\x03"), lit(b""));
    let (ext, _) = registry.get("an-extension").expect("registered");
    let (m, u) = (sort(&g, M), sort(&g, "U"));
    let (nat, _) = registry.get("nat").expect("registered");
    let (ty, body) = {
    let (whole, mut part) = ([antt_terms::globals::ItemRef::Def(item)], Vec::new());
    let function = g.lookup("g").expect("admitted");
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED).with_natives(set);
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = s.into_globals();
    let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED).with_natives(set);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let item = g.add_definition("u", &[], ty, body).expect("checked");
    let lit = |bytes: &[u8]| {
    let mentions = &g.def(item).expect("admitted").mentions;
    let mut expected = vec![1; prelude() + 2];
    let mut expected = vec![1; prelude()];
    let mut g = s.into_globals();
    let mut g = s.into_globals();
    let mut s = antt_text::Session::with_globals(judged(globals));
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let of_m = read.names.iter().position(|n| n == M).expect("listed") as u32;
    let operations =
    let operations = String::from_iter(operations);
    let part = common::reader::read_a_part(&part, "a build", said);
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
    let registry = antt_terms::native::NativeRegistry::new(EXTENSIONS);
    let registry = antt_terms::native::NativeRegistry::new(EXTENSIONS);
    let said = &format!("a test\nnative nat\nnative nat type {M}{operations}");
    let set = registry.select("an-extension").expect("registered");
    let set = registry.select("nat").expect("registered");
    let sort = |g: &antt_terms::Globals, name: &str| match g.lookup_data(name) {
    let ts = g.terms();
    let ty = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    s.load(&format!(
    s.load(TEXT).expect("admitted");
    s.load_trusted(TEXT, grant).expect("in scope");
    struct OnlyExtensions;
    use antt_terms::globals::DataName;
    }
    }
    }
    }
    };
    };
    };
  suc : ℕ → ℕ
  zero : ℕ
";
#[derive(Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sessions that no core fixture makes: an assumed definition, items on trust, a native literal.
///
///
///
/// A definition admitted by its type alone: the session is not clean, the item's admission is 2, and
/// A native literal's record, which no fixture of the core format holds: the stream of a literal, and
/// A session with a native extension enabled is not clean, whatever it holds.
/// A whole file of a session in which an ADMITTED item holds a literal: `u = g 3`, with `3` a literal of
/// clean; every item is checked; and `u` mentions `M`'s declaration all the same.
/// How many items every session begins with: the kernel's prelude.
/// if the assumed body's message is not the kernel's.
/// Items taken on trust: the session is not clean and each one's admission is 3; the prelude's stay 1.
/// its body's message is the fixed string, which hashes to `antt_text::digest`'s digest.
/// mention that the document speaks of is no longer there.
/// of a term that holds two, hashes as the kernel's public hash of a term does.
/// the sort `M`, which `u`'s streams do not name. The reader takes the file; the session is not
/// This fails if the literal's record in an item's message is not the kernel's, or if the hidden
/// This fails if the literal's tag, or the order or framing of its two fields, is not the kernel's.
/// This fails if the session's byte or the admission's is a constant, if 2 and 3 are exchanged, or
const TEXT: &str = "\
data ℕ : Type 0 where
fn a_native_literal_is_written_as_the_kernel_hashes_it() {
fn a_session_with_an_extension_enabled_is_not_clean() {
fn an_admitted_item_with_a_literal_mentions_the_literals_sort() {
fn an_assumed_definition_is_said_to_be_one() {
fn items_on_trust_are_said_to_be() {
fn prelude() -> usize {
impl antt_terms::native::NativeExtension for AnExtension {
mod common;
static EXTENSIONS: &[antt_terms::native::ExtensionRef] = &[&AnExtension];
struct AnExtension;
two : ℕ
two = suc (suc zero)
use antt_elab::session::kernel::{core_session, judged};
use antt_export::stream;
use antt_terms::level::Level;
use antt_terms::syntax::{Lit, Tm};
use antt_text::hash::Sha256;
}
}
}
}
}
}
}
