// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An abbreviation's twin and the cache. Which parameters a twin keeps is stored nowhere: a mention from inside the block lists the
//! question whether the twin's name is taken, a read of the abbreviation's body and one of the twin's interface. So when an edit changes the twin's body or
//! the parameters that it keeps, gives the abbreviation a twin or takes it away, or changes the block's own parameters, whoever mentions the
//! abbreviation has to be looked at again: in its file, in another, and two steps away.
//! Here one cache goes through a row of such edits, and after each the report with the cache is held to a report without.

mod common;

use std::path::Path;
use std::process::Command;

const TYPES: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data W : ℕ → Type 0 where
  mkW : (n : ℕ) → W n

pub data D : ℕ → Type 0 where
  mk : (n : ℕ) → D n

pub size : {n : ℕ} → W n → ℕ
size _ = zero

pub both : ℕ → ℕ → ℕ
both _ _ = zero

pub forget : {k : ℕ} → D k → ℕ
forget _ = zero

";

/// The module `A`: a block over `parameters`, and in it `up`, declared with `marks` and equal to `body`; `cite`, whose type mentions it; and `inside`, which is
/// well typed only if `up` computes to `suc n`.
fn a(parameters: &str, marks: &str, body: &str) -> String {
    format!(
        "{TYPES}mod _ {parameters} where\n  {marks} up : ℕ\n  up = {body}\n\n  \
         pub cite : D up\n  cite = mk up\n\n  pub inside : D up → D (suc n)\n  inside x = x\n"
    )
}

/// Readers in another module: of `up`, written at three arguments, and of the lemma `cite`, whose type holds the twin. The first two are well typed only if
/// `up` computes to `suc n`; `whatever-it-is` is as long as the block has three parameters.
const B: &str = "\
from p.A use ℕ, suc, W, D, up, cite

pub outside : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c) → D (suc a)
outside a b c x = x

pub by-the-lemma : (a : ℕ) (b : W a) (c : ℕ) → D (suc a)
by-the-lemma a b c = cite a b c

pub whatever-it-is : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c)
whatever-it-is a b c = cite a b c
";

/// Readers two steps away: they name nothing of `A`'s block.
const C: &str = "\
from p.A use ℕ, zero, suc, W, mkW, D, forget
from p.B use by-the-lemma, whatever-it-is

far : D (suc zero)
far = by-the-lemma zero (mkW zero) zero

far-whatever-it-is : ℕ
far-whatever-it-is = forget (whatever-it-is zero (mkW zero) zero)
";

/// Of each declaration of the three modules: its name, its status, the kernel's record of it, its steps, and the names of its auxiliary definitions.
fn rows(dir: &Path, with_the_cache: bool) -> Vec<[String; 5]> {
    let mut rows = Vec::new();
    for file in ["src/A.antt", "src/B.antt", "src/C.antt"] {
        let mut antt = Command::new(common::antt_program());
        antt.env("ANTT_CACHE_DIR", dir.join("cache")).arg("report");
        if !with_the_cache {
            antt.arg("--no-cache");
        }
        let out = antt.arg(dir.join(file)).output().expect("antt runs");
        let report: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("stdout is JSON");
        for d in report["declarations"].as_array().expect("declarations") {
            let auxiliary = d["auxiliary"].as_array().into_iter().flatten();
            let auxiliary: Vec<&str> = auxiliary
                .map(|a| a["name"].as_str().expect("a name"))
                .collect();
            rows.push([
                d["name"].as_str().expect("a name").to_string(),
