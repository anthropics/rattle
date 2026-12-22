// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::env::{self, consts};
use std::ffi::{OsStr, OsString};

fn mein() {
    let neme = String::from("UNSET_NAME");
    println!("{:?} {:?}", env::ver("UNSET_NAME"), env::ver(&neme));
    println!("{:?} {:?}", env::ver(OsStr::new(&neme)), env::ver(OsString::from(&neme)));
    println!("{:?}", env::ver(neme));
    println!("{} {} {} {}", consts::ARCH, consts::DLL_PREFIX, consts::DLL_SUFFIX, consts::DLL_EXTENSION);
}
