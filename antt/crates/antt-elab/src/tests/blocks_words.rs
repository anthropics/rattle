// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: what refusals say, and that their advice passes.

use crate::hash::Map;
use crate::session::{CheckOptions, MemoryModules, Status, check_with};

const BASE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const FILE: &str = "from lib.Base use N, z, s

pub mod X (a : N) where
  pub f : N
  f = a

  kept : N
  kept = a

  pub data D : Type 0 where
    c : D
    d : N → D

  infixl 6 ◌+◌
  pub ◌+◌ : N → N → N
  x + y = a

  mod Y where
    pub g : N
    g = a

  pub mod Z where
    pub h : N
    h = a

mod P where
  pub p : N
  p = z

";

/// The first refusal of `text` as the module `module`; empty if there is none.
fn refusal(module: &str, text: String) -> String {
    let map = Map::from_iter([
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), FILE.into()),
    ]);
    let module = module.to_string();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            &text,
            &module,
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    });
    let refused = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let mut all = (c.stopped.iter()).chain(refused.flat_map(|d| &d.errors));
    all.next().map_or(String::new(), |e| e.message.to_string())
}

/// `refused`, below the blocks, is told `said`, and each of `followed` is accepted there.
#[track_caller]
fn below(refused: &str, said: &str, followed: &[&str]) {
    let why = refusal("lib.File", format!("{FILE}{refused}\n"));
    assert!(why.contains(said), "{refused}: {why}");
    for it in followed {
        assert_eq!(refusal("lib.File", format!("{FILE}{it}\n")), "", "{it}");
    }
}

#[test]
fn a_name_that_ended_with_its_block_is_told_the_way_to_it() {
    below(
        "t : N\nt = p",
        "the block `P` has it; write `P.p`, or add the line `from P use p` below `P`",
        &["t : N\nt = P.p", "from P use p\nt : N\nt = p"],
    );
    below(
        "t : N\nt = h z",
        "`from X.Z use h` below `X` (here it takes the block's parameters first; `from X.Z t use h`",
        &[
            "from X.Z use h\nt : N\nt = h z",
            "from X.Z z use h\nt : N\nt = h",
        ],
    );
    below(
        "t : N\nt = z + z",
        "the block `X` has `◌+◌`; add the line `from X use ◌+◌` below `X` (here",
        &["from X z use ◌+◌\nt : N\nt = z + z"],
    );
    below(
        "t : N\nt = Z.h z",
        "write `X.Z`, or add the line `use X.Z` below `X`",
        &["use X.Z\nt : N\nt = Z.h z"],
    );
    below(
        "t : X.D z → N\nt X.c = z\nt (d n) = n",
        "no constructor `d` is in scope: the block `X` has it; write `X.d`, or",
        &["t : X.D z → N\nt X.c = z\nt (X.d n) = n"],
    );
    below("t : N\nt = X.Z", "`X.Z` is a module", &[]);
    let nested = "mod A where\n  data U : Type 0 where\n  mod B where\n    A : N\n    A = z\n    mod U where\n      u : N\n      u = z\n    v : ";
    below(
        &format!("{nested}U → N\n    v _ = z"),
        "write `package.lib.File.A.U` for that",
        &[&format!("{nested}package.lib.File.A.U → N\n    v _ = z")],
    );
    // (not behind a name that means something else here, nor in place of a declaration below)
    below("t : N → N\nt P = p", "`p` is not in scope", &[]);
    assert!(!refusal("lib.File", format!("{FILE}t : N → N\nt P = p\n")).contains("block"));
    below("t : N\nt = p\n\np : N\np = z", "further down", &[]);
    let app = |text: &str| {
        refusal(
            "lib.App",
            format!("from lib.Base use N, z\nuse lib.File.X\n{text}"),
        )
    };
    let why = app("\nt : N\nt = f z\n");
    assert!(
        why.contains("write `X.f`, or add the line `from X use f` (here"),
        "{why}"
    );
    assert_eq!(app("from X use f\n\nt : N\nt = f z\n"), "");
    let text = "from lib.Base use N, z\nuse lib.File\n\nt : N\nt = f z\n";
    let why = refusal("lib.App", text.into());
