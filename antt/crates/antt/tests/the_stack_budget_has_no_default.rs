


    <antt_elab::session::CheckOptions as NoDefault<_>>::holds();
    <antt_elab::session::entry::testing::RecordingSession as NoDefault<_>>::holds();
    <antt_elab::token::Guests<'static> as NoDefault<_>>::holds();
    <antt_terms::Globals as NoDefault<_>>::holds();
    <antt_terms::StackBudget as NoDefault<_>>::holds();
    <antt_terms::store::Limits as NoDefault<_>>::holds();
    <antt_text::Session as NoDefault<_>>::holds();
    fn holds() {}
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `Default`. Under `StackBudget::UNLIMITED` input nested deep enough aborts the process, so whoever
//! The compiler enforces this: this file does not compile if one of the seven gets a `Default`.
//! The stack budget, the four types through which a session is opened, and two lesser types that hold a budget have no
//! wants that writes it.
/// `<T as NoDefault<_>>::holds` names one implementation if `T` has no `Default`, and is ambiguous if it has.
fn none_of_them_has_a_default() {
impl<T: Default> NoDefault<u8> for T {}
impl<T> NoDefault<()> for T {}
trait NoDefault<Which> {
}
}
