















            "from X.Z use h\nt : N\nt = h z",
            "from X.Z z use h\nt : N\nt = h",
            "lib.App",
            "mod Q {{l}} {{a b : N}} where\n  q : N\n  q = a\n\nmod Q {{l}} {it} where\n  r : N\n  r = b"
            &module,
            &mut MemoryModules(map),
            &text,
            CheckOptions::on(stack),
            format!("from lib.Base use N, z\nuse lib.File.X\n{text}"),
        "`from X.Z use h` below `X` (here it takes the block's parameters first; `from X.Z t use h`",
        "a block has one name",
        "from P z use p",
        "from X use kept",
        "from Z use h",
        "has no `pub` item",
        "has no parameter that is not given",
        "has parameters that `p` does not take",
        "hides is written `package.lib`",
        "it is being declared here",
        "mod Q where\n  from P use p\n  q : N\n  q = p\n\nt : N\nt = Q.p",
        "mod Q where\n  q : N\n  q = z\n\nt : N\nt = Q.r\n\nmod Q where\n  pub r : N\n  r = q";
        "mod Q where\n  q : Q.q\n  q = z",
        "mod Q.R where\n  q : N\n  q = z",
        "mod T where\n  record T : Type 0 where\n    a : N\n  f : N\n  f = z\n  g : N\n  g = T.f";
        "more than `q` takes",
        "move it below that block",
        "no constructor `d` is in scope: the block `X` has it; write `X.d`, or",
        "t : N\nt = h z",
        "t : N\nt = kept z",
        "t : N\nt = p",
        "t : N\nt = X.kept z",
        "t : N\nt = X.Y.g z",
        "t : N\nt = z + z",
        "t : N\nt = Z.h z",
        "t : N\nunfolding X.kept\nt = z",
        "t : X.D z → N\nt X.c = z\nt (d n) = n",
        "the block `P` has it; write `P.p`, or add the line `from P use p` below `P`",
        "the block `X` has `◌+◌`; add the line `from X use ◌+◌` below `X` (here",
        "the block `X` has it; write `X.Z`",
        "write `package.lib.File.A.U` for that",
        "write `X.Z`, or add the line `use X.Z` below `X`",
        "{why}"
        "{why}"
        &[
        &["from P use p"],
        &["from X z use ◌+◌\nt : N\nt = z + z"],
        &["from X.Z use h"],
        &["t : N\nt = P.p", "from P use p\nt : N\nt = p"],
        &["t : X.D z → N\nt X.c = z\nt (X.d n) = n"],
        &["use X.Z\nt : N\nt = Z.h z"],
        &[&format!("{nested}package.lib.File.A.U → N\n    v _ = z")],
        &[&format!("{Q}\nfrom Q use q")],
        &[&hidden("package.")],
        &[&passes.replace("pub ", "")],
        &[&shut.replace("  q :", "  pub q :")],
        &[],
        &[],
        &[],
        &[],
        &format!("from Q use q\n{Q}"),
        &format!("{mark}then write `X.kept`"),
        &format!("{nested}U → N\n    v _ = z"),
        &format!("{Q}\n  r : N\n  r = q q"),
        &hidden(""),
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), FILE.into()),
        )
        )
        )
        ],
        assert_eq!(refusal("lib.File", format!("{FILE}{it}\n")), "", "{it}");
        below(&text, "declares it further down, at line", &[]);
        below(refused, "it is private to its block, or its line", &[]);
        check_with(
        format!(
        format!("mod Q where\n  from {it}lib.Base use z as lib\n  from {it}lib.Base use s as t")
        let text = format!("mod Q where\n  q : N\n  q = {name}\n\n  later : N\n  later = z");
        passes,
        refusal(
        shut,
        why.contains("add the line `from lib.File.X use f`"),
        why.contains("write `X.f`, or add the line `from X use f` (here"),
        |it: &str| format!("o : N\no = z\n\nmod Q where\n  q : N\n  q = {it}\n\n  o : N\n  o = z");
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (not behind a name that means something else here, nor in place of a declaration below)
    ] {
    ]);
    all.next().map_or(String::new(), |e| e.message.to_string())
    assert!(
    assert!(
    assert!(!refusal("lib.File", all).contains("an `open` line"));
    assert!(!refusal("lib.File", format!("{FILE}t : N → N\nt P = p\n")).contains("block"));
    assert!(header.contains("move it below that block"), "{header}");
    assert!(why.contains(said), "{refused}: {why}");
    assert_eq!(app("from X use f\n\nt : N\nt = f z\n"), "");
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below(
    below("mod Q where\nq : N\nq = z", "this block is empty", &[Q]);
    below("mod Q {\n  q : N\n  q = z\n}", "a block has no braces", &[]);
    below("mod W = X z", "`use a.b t as N`", &["use X z as W"]);
    below("mod where\n  q : N\n  q = z", "with a name that is no", &[]);
    below("open P\nt : N\nt = p", "write `from X use f, g`", &[]);
    below("t : N → N\nt P = p", "`p` is not in scope", &[]);
    below("t : N\nt = g z", &on_the_way, &[]);
    below("t : N\nt = P::p", "`P.p`", &[]);
    below("t : N\nt = p\n\np : N\np = z", "further down", &[]);
    below("t : N\nt = X.Z", "`X.Z` is a module", &[]);
    below("use P as X", "is the name of a block here", &["use P as W"]);
    below(&after, "below `Q`'s part at line 37", &[]);
    below(&again("{a b}"), "braces of its own", &[&again("{a} {b}")]);
    below(&outer("o"), said, &[&outer("lib.File.o")]);
    below(above, "write `(r).n`", &[&above.replace("r.n", "(r).n")]);
    below(brought, "write `lib.Base.N` for that", &[&followed]);
    below(hides, "write `lib.File.T` for that", &[&followed]);
    below(item, "of the block write `f`", &[&item.replace("T.f", "f")]);
    below(later, "is opened again below, at line 36", &[]);
    below(parts, "declares it further down, at line", &[]);
    c : D
    const Q: &str = "mod Q where\n  pub q : N\n  q = z";
    d : N → D
    for it in followed {
    for name in ["later", "Q.later"] {
    for refused in [
    g = a
    h = a
    let above = "record R : Type 0 where\n  n : N\n\nr : R\nr = record { n = z }\n\nt : N\nt = r.n\n\nmod r where\n  u : N\n  u = z";
    let after = format!("{}\n\nu : N\nu = r", parts.replace("t = Q.r", "t = z"));
    let again = |it: &str| {
    let all = format!("{FILE}{refused}\n");
    let app = |text: &str| {
    let brought = "mod A where\n  mod N where\n    f : Type 0\n    f = Unit\n  g : N\n  g = z";
    let c = antt_terms::with_large_stack(move |stack| {
    let followed = brought.replace("g : N", "g : lib.Base.N");
    let followed = hides.replace("g : T", "g : lib.File.T");
    let header = refusal("lib.File", format!("from P use p\n{FILE}"));
    let hidden = |it: &str| {
    let hides = "data T : Type 0 where\n  e : T\n\nmod A where\n  mod T where\n    f : N\n    f = z\n  g : T\n  g = e";
    let item =
    let later = "mod Q (b : N) where\n  pub q : N\n  q = b\n\nuse Q z as W\n\nmod Q b where\n  r : N\n  r = b";
    let map = Map::from_iter([
    let mark = "does not show it here; mark its declaration or `use` line `pub`, ";
    let module = module.to_string();
    let mut all = (c.stopped.iter()).chain(refused.flat_map(|d| &d.errors));
    let nested = "mod A where\n  data U : Type 0 where\n  mod B where\n    A : N\n    A = z\n    mod U where\n      u : N\n      u = z\n    v : ";
    let on_the_way = format!("{mark}and each block on the way inside `X`, then write `X.Y.g`");
    let outer =
    let parts =
    let passes = "mod Q (b : N) where\n  pub from P use p\n  q : N\n  q = b";
    let refused = "use X nope as W\n\nt : N\nunfolding W.f\nt = z";
    let refused = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let said = "this block declares its own further down";
    let shut = "mod Q (b : N) where\n  q : N\n  q = b\n\nuse Q z as W";
    let text = "from lib.Base use N, z\nuse lib.File\n\nt : N\nt = f z\n";
    let why = app("\nt : N\nt = f z\n");
    let why = refusal("lib.App", text.into());
    let why = refusal("lib.File", format!("{FILE}{refused}\n"));
    pub g : N
    pub h : N
    }
    }
    }
    });
    };
    };
    };
  f = a
  infixl 6 ◌+◌
  kept : N
  kept = a
  mod Y where
  p = z
  pub data D : Type 0 where
  pub f : N
  pub mod Z where
  pub p : N
  pub ◌+◌ : N → N → N
  x + y = a
";
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks: what refusals say, and that their advice passes.
/// `refused`, below the blocks, is told `said`, and each of `followed` is accepted there.
/// The first refusal of `text` as the module `module`; empty if there is none.
const BASE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const FILE: &str = "from lib.Base use N, z, s
fn a_name_that_ended_with_its_block_is_told_the_way_to_it() {
fn below(refused: &str, said: &str, followed: &[&str]) {
fn lines_and_blocks_of_another_form_are_told_theirs() {
fn refusal(module: &str, text: String) -> String {
fn what_a_block_keeps_is_told_so() {
mod P where
pub mod X (a : N) where
use crate::hash::Map;
use crate::session::{CheckOptions, MemoryModules, Status, check_with};
}
}
}
}
}
