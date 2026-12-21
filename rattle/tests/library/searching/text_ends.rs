// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A range over owned text or elements may have references at its ends.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ops::Bound::{Excluded, Included, Unbounded};

