// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sessions that no core fixture makes: an assumed definition, items on trust, a native literal.

mod common;

use antt_elab::session::kernel::{core_session, judged};
use antt_export::stream;
use antt_terms::level::Level;
use antt_terms::syntax::{Lit, Tm};
use antt_text::hash::Sha256;

const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

two : ℕ
two = suc (suc zero)
";

/// How many items every session begins with: the kernel's prelude.
fn prelude() -> usize {
    antt_export::lister::list(&antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED)).len()
}

/// A definition admitted by its type alone: the session is not clean, the item's admission is 2, and
/// its body's message is the fixed string, which hashes to `antt_text::digest`'s digest.
///
/// This fails if the session's byte or the admission's is a constant, if 2 and 3 are exchanged, or
/// if the assumed body's message is not the kernel's.
#[test]
fn an_assumed_definition_is_said_to_be_one() {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(TEXT).expect("admitted");
    let mut g = s.into_globals();
    let ty = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    g.add_assumed_definition("axiom", &[], ty).expect("a type");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    let mut expected = vec![1; prelude() + 2];
    expected.push(2);
    assert_eq!(read.admissions, expected);
    assert_eq!(read.names.last().map(String::as_str), Some("axiom"));
}

/// Items taken on trust: the session is not clean and each one's admission is 3; the prelude's stay 1.
#[test]
fn items_on_trust_are_said_to_be() {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    s.load_trusted(TEXT, grant).expect("in scope");
    let g = s.into_globals();
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    let mut expected = vec![1; prelude()];
    expected.extend([3, 3]);
    assert_eq!(read.admissions, expected);
}

#[derive(Debug)]
struct AnExtension;
impl antt_terms::native::NativeExtension for AnExtension {
    fn name(&self) -> &'static str {
        "an-extension"
    }
    fn summary(&self) -> &'static str {
        "for these tests"
    }
}
static EXTENSIONS: &[antt_terms::native::ExtensionRef] = &[&AnExtension];

/// A session with a native extension enabled is not clean, whatever it holds.
#[test]
fn a_session_with_an_extension_enabled_is_not_clean() {
    let registry = antt_terms::native::NativeRegistry::new(EXTENSIONS);
    let set = registry.select("an-extension").expect("registered");
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED).with_natives(set);
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    assert_eq!(read.admissions, vec![1; prelude()]);
}

/// A native literal's record, which no fixture of the core format holds: the stream of a literal, and
/// of a term that holds two, hashes as the kernel's public hash of a term does.
///
/// This fails if the literal's tag, or the order or framing of its two fields, is not the kernel's.
#[test]
fn a_native_literal_is_written_as_the_kernel_hashes_it() {
    /// Names for a term that refers to nothing but an extension.
    struct OnlyExtensions;
    impl antt_text::digest::RefNames for OnlyExtensions {
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
            unreachable!()
        }
        fn sort_name(&self, _: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
            unreachable!()
        }
        fn con_key(
