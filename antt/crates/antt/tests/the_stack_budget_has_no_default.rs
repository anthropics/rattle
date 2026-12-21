// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack budget, the four types through which a session is opened, and two lesser types that hold a budget have no
//! `Default`. Under `StackBudget::UNLIMITED` input nested deep enough aborts the process, so whoever
//! wants that writes it.
//!
//! The compiler enforces this: this file does not compile if one of the seven gets a `Default`.

/// `<T as NoDefault<_>>::holds` names one implementation if `T` has no `Default`, and is ambiguous if it has.
trait NoDefault<Which> {
    fn holds() {}
}
