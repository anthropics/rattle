



        () => { fn inner() -> u8 { 1 } };
    ($path:path) => { fn by_path() -> u8 { $path!(); inner() } };
    macro_rules! writer {
    pub(crate) use writer as renamed;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
by_path!(hidden::renamed);
fn main() {}
macro_rules! by_path {
mod hidden {
}
}
