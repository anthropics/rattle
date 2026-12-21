// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a nest of records in which a field calls the field below twice, compared at parameters that the fields drop. Unfolded, the two functions of a level are compared at
//! each argument, which doubles with each level. Conversion must compare them once, as functions.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const HEAD: &str = "data N : Type 0 where
  z : N
  s : N → N

data G : Type 0 where
  leaf : N → G
  node : G → G → G

record Ty : Type 1 where
  D : Type 0
  code : D → G
  same : (x : D) → Path G (code x) (code x)
  Fam : D → Type 0
  tag : N

abbrev w : Ty → Ty
w T = record {
  D = T.D × T.D;
  code = λ p. node (T.code p.0) (T.code p.1);
  same = λ p i. node (T.same p.0 i) (T.same p.1 i);
  Fam = λ p. T.Fam p.0 × T.Fam p.1;
  tag = T.tag }

abbrev r0 : N → Ty
r0 a = record { D = N; code = λ x. leaf x; same = λ x _. leaf x; Fam = λ _. N; tag = a }

record Wide : Type 0 where
  v : N × N × N × N × N × N × N × N × N × N × N × N
  tag : N

abbrev wide0 : N → Wide
wide0 a = record { v = (z, z, z, z, z, z, z, z, z, z, z, z); tag = a }

abbrev pass0 : {A : Type 0} → Wide → A → A
pass0 b x = x
";

/// The steps of the claim that `left` and `right` of type `ty` are equal, over the nest to depth `n`, for which `#` stands, and `more` declarations.
fn steps(n: usize, more: &str, [ty, left, right]: [&str; 3], on: antt_terms::StackBudget) -> u64 {
    let mut text = HEAD.to_string();
    for (k, j) in (1..=n).zip(0..) {
        text += &format!("\nabbrev r{k} : N → Ty\nr{k} a = w (r{j} a)\n");
    }
    // (two chains so long that the refusal of `a` against `b` shows late)
    for (k, j) in (1..=60).zip(0..) {
        text += &format!(
            "\nabbrev wide{k} : N → Wide\nwide{k} a = record {{ v = (wide{j} a).v; tag = (wide{j} a).tag }}\n\n\
             abbrev pass{k} : {{A : Type 0}} → Wide → A → A\npass{k} b x = pass{j} b x\n"
        );
    }
    let claim = format!(
        "{more}\nclaim : (a b : N) (x : (r# b).D) → Path ({ty}) ({left}) ({right})\nclaim a b x = λ _. {right}\n"
    );
    text += &claim.replace('#', &n.to_string());
    let checked = check_file_with(&text, CheckOptions::on(on));
    let claim = (checked.decls.iter().find(|d| d.name == "claim")).expect("declared");
    assert_eq!(claim.status, Status::Admitted, "{left} at {n}");
    claim.steps.elaboration + claim.steps.kernel
