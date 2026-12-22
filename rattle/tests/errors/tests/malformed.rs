// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

#[cfg(unix, windows)]
fn two() {}

#[cfg(not())]
fn none() {}

#[cfg(some(unix))]
fn unknown() {}

#[cfg(terget_pointer_width = 64)]
fn unquoted() {}
