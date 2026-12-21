// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
#[cfg_attr(feature = "loud", derive(Debug), cfg_attr(unix, derive(PartialEq), allow(unused)))]
#[cfg_attr(feature = "quiet", derive(Missing))]
pub enum Shape {
    Dot,
    #[cfg(any())]
    Line,
    Square,
}

#[derive(Debug)]
pub struct Pair<#[cfg(windows)] A, B>(#[cfg(windows)] pub A, pub B);
