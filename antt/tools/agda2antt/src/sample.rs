// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! 'agda2antt sample': asks Agda for the values of closed terms, for a check that a converted
//! library computes what Agda computes (tools/agda2antt/README.md, "The name table and the
//! value sampler"). Agda's
//! side of that check must not depend on the converter: the terms are Agda text, the values come
//! from Agda's own normalizer (reflection's 'normalise', through the driver's Agda module), and
//! they are written as trees of constructors with their fully qualified names.

use crate::agda::{Agda, AgdaLib};
use crate::sexp;
use crate::syntax::{self, Literal, Term, Visibility};
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

type R<T> = Result<T, Box<dyn std::error::Error>>;

/// One term to evaluate, as a TERMS.json entry gives it.
pub struct Ask {
    pub id: String,
    /// modules the term's qualified names live in ('import M' each, nothing opened)
    pub imports: Vec<String>,
    /// the term as Agda text, names fully qualified
    pub agda: String,
}

/// What became of one term.
pub enum Outcome {
    /// its normal form, as a tree ('tree')
    Value(String),
    /// Agda refused the term, or its normal form is not a tree of constructors; also what each
    /// term not yet evaluated gets when the module that imports all the terms' modules does
    /// not load
    Error(String),
    /// Agda gave no answer within the time allowed, or ended while it evaluated the term or
    /// before the term was sent (asking for the term again may give its value)
    NotEvaluated(String),
}

/// The normal form 't' as prefix application with parentheses: constructors by their fully
/// qualified names with their VISIBLE arguments (hidden and instance arguments are not written:
/// two values that differ only there read alike), a natural number literal as a decimal
/// numeral. An error where the value holds anything else, saying what: a name that is not a
/// constructor (a definition that did not reduce, or a type), a λ, another literal, a
/// metavariable, a variable. A constructor applied to fewer arguments than it takes is written
/// as it stands.
pub fn tree(t: &Term, types: &HashMap<String, String>) -> Result<String, String> {
    fn go(t: &Term, nested: bool, types: &HashMap<String, String>) -> Result<String, String> {
        match t {
            Term::Lit(Literal::Nat(n)) => Ok(n.to_string()),
            Term::Con(c, args) => {
                let mut out = scope_name(&c.text, types.get(&*c.text).map(String::as_str));
                let mut applied = false;
                for a in args {
                    if a.info.visibility == Visibility::Visible {
                        out.push(' ');
                        out.push_str(&go(&a.value, true, types)?);
                        applied = true;
                    }
                }
                Ok(if applied && nested {
                    format!("({out})")
                } else {
                    out
                })
            }
            Term::Def(f, _) => Err(format!(
                "its normal form holds {}, which is not a constructor: a definition that did not reduce (a postulate, a primitive that is stuck) or a type",
                f.text
            )),
            other => Err(format!(
                "its normal form is not a tree of constructors: it holds {}",
                match other {
                    Term::Lam(..) | Term::PatLam(..) => "a λ (the term is a function)",
                    Term::Lit(_) => "a literal that is not a natural number",
                    Term::Meta(..) =>
                        "a metavariable that Agda had not solved when it evaluated the term",
                    Term::Pi(..) | Term::Sort(_) => "a type",
                    Term::Var(..) => "a variable (the term is not closed)",
                    _ => "something that is neither a constructor nor a numeral",
                }
            )),
        }
    }
    go(t, false, types)
}

/// A constructor's name as Agda's source spells it from outside its module: Agda's internal
/// name of a data type's constructor has the type's name before the constructor's ('M.D.c' for
/// 'M.c'), which goes where the type 'ty' ('M.D') is known and the name does begin with it (a
/// record's constructor, 'Agda.Builtin.Sigma._,_', does not, and stays as it is).
pub fn scope_name(constructor: &str, ty: Option<&str>) -> String {
    if let Some(ty) = ty
        && let Some(own) = constructor
            .strip_prefix(ty)
            .and_then(|r| r.strip_prefix('.'))
        && let Some((module, _)) = ty.rsplit_once('.')
    {
        return format!("{module}.{own}");
    }
    constructor.to_string()
}

/// The plain data types the first-order sample knows, by their Agda names, with the pool of
/// values each argument of that type ranges over.
const PLAIN: [(&str, &[i64]); 3] = [
    ("Agda.Builtin.Nat.Nat", &[0, 1, 2, 5]),
    ("Cubical.Data.Int.Base.ℤ", &[0, 1, 3, -1, -3]),
    ("Agda.Builtin.Bool.Bool", &[0, 1]),
];

/// At most this many argument tuples of one function are asked (the first ones, in the order
/// of the pools): a function of four integers would otherwise ask 625.
const TUPLES_PER_FUNCTION: usize = 125;

/// A value of a plain data type as a term, its constructors spelled by 'name' (which maps an
/// Agda constructor's qualified name to the spelling wanted: itself for Agda, the antt name for
/// antt; the argument is the constructor's INTERNAL name, with its type's name in it, as the
/// dumps have it). Numerals are written as successor chains.
fn plain_value(ty: &str, v: i64, name: &dyn Fn(&str) -> Option<String>) -> Option<String> {
    let nat = |n: i64| -> Option<String> {
        let (zero, suc) = (
            name("Agda.Builtin.Nat.Nat.zero")?,
            name("Agda.Builtin.Nat.Nat.suc")?,
        );
        let mut t = zero;
        for k in 0..n {
            t = if k == 0 {
                format!("{suc} {t}")
            } else {
                format!("{suc} ({t})")
            };
        }
        Some(t)
    };
    let wrap = |head: String, arg: String| {
        if arg.contains(' ') {
            format!("{head} ({arg})")
        } else {
            format!("{head} {arg}")
        }
    };
    match ty {
        "Agda.Builtin.Nat.Nat" => nat(v),
        "Agda.Builtin.Bool.Bool" => name(if v == 0 {
            "Agda.Builtin.Bool.Bool.false"
        } else {
            "Agda.Builtin.Bool.Bool.true"
        }),
        "Cubical.Data.Int.Base.ℤ" => Some(if v >= 0 {
            wrap(name("Cubical.Data.Int.Base.ℤ.pos")?, nat(v)?)
        } else {
            wrap(name("Cubical.Data.Int.Base.ℤ.negsuc")?, nat(-v - 1)?)
        }),
        _ => None,
    }
}

/// What emit-names.tsv says of an Agda name.
pub struct Emitted {
    pub module: String,
    pub identifier: String,
    pub tags: Vec<String>,
}

/// emit-names.tsv, by Agda name.
pub fn name_table(text: &str) -> HashMap<String, Emitted> {
    let rows = text.lines().map(|l| l.split('\t').collect::<Vec<_>>());
    (rows.filter(|cols| cols.len() == 7))
        .map(|cols| {
            let tags = cols[5].split(',').filter(|tag| *tag != "-");
            let emitted = Emitted {
                module: cols[1].to_string(),
                identifier: cols[2].to_string(),
                tags: tags.map(str::to_string).collect(),
            };
            (cols[0].to_string(), emitted)
        })
        .collect()
}

/// The first-order sample: for every function in the dumps whose type is a function from plain
/// data to plain data ('PLAIN'), all arguments visible, its applications to every tuple of the
/// pools, as TERMS.json entries that carry the Agda text ('names' knows each name's file), the antt text, and
/// under "paths" the function's tags. The last two come from the name table ('table', by Agda name). Left out: a function that
/// Agda's source cannot name from outside (one of an anonymous module or a where block, whose
/// name holds '._.'; a pattern-matching λ, whose name holds '..'; a with-function, 'with-N'; a
/// function a rewrite made, whose name's last part holds '-rewrite', which also leaves out a
/// user's own function so named), and one whose antt name is missing (said on stderr).
pub fn first_order_terms(
    lib: &crate::emit::Library,
    names: &crate::names::Names,
    table: &HashMap<String, Emitted>,
) -> Vec<serde_json::Value> {
    let plain = |t: &Term| -> Option<&'static str> {
        let Term::Def(q, args) = t else { return None };
        if !args.is_empty() {
            return None;
        }
        PLAIN.iter().map(|(n, _)| *n).find(|n| q.is(n))
    };
    // an Agda constructor's or type's qualified name, as antt spells it
    // (a name that reads like a known file's and is of another file is nobody's namesake here)
    let by_text: std::collections::HashMap<&str, &syntax::QName> = lib
        .order
        .iter()
        .filter(|q| q.is(&q.text))
        .map(|q| (&*q.text, q))
        .collect();
    let antt_name = |agda: &str| -> Option<String> {
        let n = table.get(&*by_text.get(agda)?.text)?;
        let module = crate::emit::alias_of(&n.module);
        Some(format!("{module}.{}", n.identifier))
    };
    // … and as Agda's source spells it from outside (a constructor without its type's name)
    let agda_name = |agda: &str| -> Option<String> {
        let ty = match &lib.entries.get(*by_text.get(agda)?)?.defn {
            syntax::Defn::DataCons { data, .. } => Some(&*data.text),
            _ => None,
        };
        Some(scope_name(agda, ty))
    };
    let mut out = Vec::new();
    let mut index = 0;
    for q in &lib.order {
        let e = &lib.entries[q];
        // (not nameable from Agda's source: a name of an anonymous module or a where block, a
        // pattern-matching λ, a with-function, a function that a rewrite made)
        let last = q.text.rsplit('.').next().unwrap_or_default();
        if !matches!(e.defn, syntax::Defn::Function(_))
            || q.text.contains("._.")
            || q.text.contains("..")
            || last.starts_with("with-")
            || last.contains("-rewrite")
        {
            continue;
        }
        let mut domain = Vec::new();
        let mut t: &Term = &e.ty;
        let codomain = loop {
            match t {
                Term::Pi(a, _, b) if a.info.visibility == Visibility::Visible => {
                    let Some(d) = plain(&a.value) else { break None };
                    domain.push(d);
                    t = b;
                }
                other => break plain(other),
            }
        };
        let (Some(codomain), false) = (codomain, domain.is_empty()) else {
            continue;
        };
        let (Some(fun_antt), Some(type_antt)) = (antt_name(&q.text), antt_name(codomain)) else {
            eprintln!(
                "agda2antt: sample: {} is left out: it or its result type has no antt name",
                q.text
            );
            continue;
        };
        let Some(module) = names.get(q).map(|n| n.module.clone()) else {
            continue;
        };
        // the modules the terms' names live in, for both sides
        let mut agda_imports: BTreeSet<String> = BTreeSet::from([module]);
        for d in domain.iter().chain([&codomain]) {
            if let Some((m, _)) = d.rsplit_once('.') {
                agda_imports.insert(m.to_string());
            }
        }
        agda_imports.insert("Agda.Builtin.Nat".to_string());
        let antt_imports: BTreeSet<&String> = (domain.iter().copied())
            .chain([codomain, &q.text, "Agda.Builtin.Nat.Nat"])
            .filter_map(|agda| Some(&table.get(agda)?.module))
            .collect();
        // every tuple of the pools, the last argument running fastest
        let pools: Vec<&[i64]> = domain
            .iter()
            .map(|d| PLAIN.iter().find(|(n, _)| n == d).unwrap().1)
            .collect();
        let total: usize = pools.iter().map(|p| p.len()).product();
        for k in 0..total.min(TUPLES_PER_FUNCTION) {
            let mut rest = k;
            let mut tuple = vec![0i64; pools.len()];
            for (slot, pool) in tuple.iter_mut().zip(&pools).rev() {
                *slot = pool[rest % pool.len()];
                rest /= pool.len();
            }
            let apply = |head: &str, name: &dyn Fn(&str) -> Option<String>| -> Option<String> {
                let mut text = head.to_string();
                for (d, v) in domain.iter().zip(&tuple) {
                    let a = plain_value(d, *v, name)?;
                    text.push_str(&if a.contains(' ') {
                        format!(" ({a})")
                    } else {
                        format!(" {a}")
                    });
                }
                Some(text)
            };
            let (Some(agda), Some(antt)) =
                (apply(&q.text, &agda_name), apply(&fun_antt, &antt_name))
            else {
                eprintln!(
                    "agda2antt: sample: the rest of {} is left out: a constructor of one of its argument types is not in the dumps",
                    q.text
                );
                break;
            };
            let at = tuple
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            out.push(serde_json::json!({
                "id": format!("s{index:03}_{k}"),
                "group": "functions",
                "fun": &*q.text,
                "agda_imports": agda_imports,
                "agda": agda,
                "antt_imports": antt_imports,
                "antt_type": type_antt,
                "antt": antt,
                "paths": table[&*q.text].tags,
                "note": format!("{} at ({at}{})", q.text, if tuple.len() == 1 { "," } else { "" }),
            }));
        }
        index += 1;
    }
    out
}

/// Reads a TERMS.json: a list of objects with "id", "agda_imports" and "agda" (other keys are
/// the reader's own business).
pub fn read_terms(path: &Path) -> R<(Vec<Ask>, Vec<u8>)> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let v: serde_json::Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: not JSON: {e}", path.display()))?;
    let list = v
        .as_array()
        .ok_or_else(|| format!("{}: a list of terms is expected", path.display()))?;
    let mut asks = Vec::new();
    let mut seen = BTreeSet::new();
    for (k, item) in list.iter().enumerate() {
        let text = |key: &str| -> R<String> {
            item[key]
                .as_str()
                .map(str::to_string)
                .ok_or_else(|| format!("{}: entry {k} has no \"{key}\"", path.display()).into())
        };
        let id = text("id")?;
        if !seen.insert(id.clone()) || id == "_meta" {
            return Err(
                format!("{}: the id {id} is used twice or is _meta", path.display()).into(),
            );
        }
        let imports = item["agda_imports"]
            .as_array()
            .map(|ms| {
                ms.iter()
                    .filter_map(|m| m.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        asks.push(Ask {
            id,
            imports,
            agda: text("agda")?,
        });
    }
    Ok((asks, bytes))
}

/// Copies each library's directory (the one that holds its .agda-lib file) under 'work', and
/// returns the libraries read from the copies: Agda writes interface files beside the sources it
/// checks, and the sampler must not write into a directory it was only given to read. (Agda
/// trusts a copied interface file by the hash of the source stored in it, not by times.)
pub fn copied_libraries(libraries: &[AgdaLib], work: &Path) -> R<Vec<AgdaLib>> {
    fn copy_dir(from: &Path, to: &Path) -> std::io::Result<()> {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            let (src, dst) = (entry.path(), to.join(entry.file_name()));
            if entry.file_type()?.is_dir() {
                copy_dir(&src, &dst)?;
            } else {
                fs::copy(&src, &dst)?;
            }
        }
        Ok(())
    }
    // (every library is looked at before any is copied: making a copy begins by removing what
    // stands in its place)
    for lib in libraries {
        let dir = lib.file.parent().unwrap_or(Path::new("."));
        // (a copy of an earlier run given as the library: making the copy begins by removing it)
        if let (Ok(d), Ok(c)) = (
            dir.canonicalize(),
            work.join("libraries-copied").canonicalize(),
        ) && d.starts_with(&c)
        {
            return Err(format!(
                "--library {} is itself a copy that 'sample' made under --work {}: give the library it was copied from",
                lib.file.display(),
                work.display()
            )
            .into());
        }
        // (the copy would copy itself)
        if let (Ok(d), Ok(w)) = (dir.canonicalize(), work.canonicalize())
            && w.starts_with(&d)
        {
            return Err(format!(
                "--work {} lies inside the library's directory {}: give a work directory outside it",
                work.display(),
                dir.display()
            )
            .into());
        }
    }
    let mut out = Vec::new();
    for (k, lib) in libraries.iter().enumerate() {
        let dir = lib.file.parent().unwrap_or(Path::new("."));
        // (the library's name is whatever its file says: only its plain characters go into a path)
        let plain: String = lib
            .name
            .chars()
            .map(|c| {
                if c.is_alphanumeric() || "-_".contains(c) {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let to = work.join("libraries-copied").join(format!("{k}-{plain}"));
        let _ = fs::remove_dir_all(&to);
        copy_dir(dir, &to)
            .map_err(|e| format!("copying {} to {}: {e}", dir.display(), to.display()))?;
        let file = to.join(lib.file.file_name().unwrap_or_default());
        out.push(AgdaLib::read(&file)?);
    }
    Ok(out)
}

/// The first 16 hexadecimal digits of a SHA-256.
pub fn short_hash(parts: impl IntoIterator<Item = Vec<u8>>) -> String {
    let mut h = Sha256::new();
    for p in parts {
