// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! 'agda2antt residue': run 'antt report' over every generated module and write the
//! repairer's worklist — residue/<Module>.tsv (one row per declaration antt did not admit)
//! and residue/SUMMARY.md (counts per module) — into the directory given (the work directory:
//! the residue is not committed).
//!
//! 'agda2antt prune': rewrite every generated module keeping only the declaration blocks antt
//! admitted (each block opens with the emitter's marker line), trimming the lists of names from a module M
//! to the names that survive in M and leaving out a module with nothing left in it,
//! so that every committed module is admitted in full, declares something or passes it on, and the tree still
//! loads; what was dropped is exactly the residue.

use crate::antt_library::Import;
use crate::names::{HOLE, last};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

type R<T> = Result<T, Box<dyn std::error::Error>>;

fn modules_under(src: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) -> R<()> {
    let mut entries: Vec<_> = std::fs::read_dir(dir)?.flatten().collect();
    entries.sort_by_key(|e| e.path());
    for e in entries {
        let p = e.path();
        if p.is_dir() {
            modules_under(src, &p, out)?;
        } else if p.extension().is_some_and(|x| x == "antt") {
            // (a file that holds 'mod' lines alone declares nothing: it is the tree's, tree.rs)
            if crate::tree::only_mod_lines(&std::fs::read_to_string(&p)?) {
                continue;
            }
            let rel = p.strip_prefix(src)?.with_extension("");
            let name = rel
                .iter()
                .map(|s| s.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            out.push((name, p));
        }
    }
    Ok(())
}

/// The detail of the table's row for a declaration in which the translator left a '?', None for any
/// other: the translator's reasons 'why', and after them antt's first error if antt rejected the
/// declaration. (To antt one with a hole for a type has holes. It can be "rejected" all the same, for what
/// the hole takes away: a pattern at an argument whose type is the hole, say. By itself such a message would have the reader mend what
/// the translator left out.)
fn hole_row(status: &str, why: Option<&Vec<String>>, first_error: &str) -> Option<String> {
    let reasons = why.map(|w| w.join("; "));
    match status {
        "has-holes" => Some(reasons.unwrap_or_default()),
        "rejected" => reasons.map(|r| format!("{r} (antt: {first_error})")),
        _ => None,
    }
}

/// 'root' is the tree holding antt-project.json; 'antt' the checker binary; 'hole_notes' the
/// emitter's own reasons per (module, declaration), from emit-summary.txt when available.
pub fn run(root: &Path, antt: &Path, summary_txt: Option<&Path>, residue: &Path) -> R<bool> {
    let src = root.join("src");
    let mut modules = Vec::new();
    modules_under(&src, &src, &mut modules)?;
    let residue = residue.to_path_buf();
    std::fs::create_dir_all(&residue)?;
    // the emitter's hole reasons: lines "  hole in Module.local: reason" (the antt module and
    // local name, the same key antt's report gives) under "Module: …" headers
    let mut reasons: std::collections::HashMap<String, Vec<String>> =
        std::collections::HashMap::new();
    if let Some(p) = summary_txt
        && let Ok(text) = std::fs::read_to_string(p)
    {
        for line in text.lines() {
            if let Some(rest) = line.trim_start().strip_prefix("hole in ")
                && let Some((q, why)) = rest.split_once(": ")
            {
                reasons
                    .entry(q.to_string())
                    .or_default()
                    .push(why.to_string());
            }
        }
    }
    let mut md = String::from(
        "# Residue of the generated cubical library\n\nWritten by 'agda2antt residue' from antt's own report on each module. admitted = checked by the kernel; rejected = antt refused the declaration itself; holes = the translator left a '?'; blocked = rejected only because something it uses was not admitted. Each module's rows are in residue/<Module>.tsv.\n\n| module | declarations | admitted | rejected | holes | blocked |\n|---|---|---|---|---|---|\n",
    );
    let (mut t_decl, mut t_adm, mut t_rej, mut t_hole, mut t_blk) = (0, 0, 0, 0, 0);
    let mut all_clean = true;
    for (module, path) in &modules {
        let out = Command::new(antt).arg("report").arg(path).output()?;
        let text = String::from_utf8_lossy(&out.stdout);
        let v: serde_json::Value = match serde_json::from_str(&text) {
            Ok(v) => v,
            Err(e) => {
                let _ = writeln!(md, "| {module} | (no report: {e}) | | | | |");
                all_clean = false;
                continue;
            }
        };
        let module_text = std::fs::read_to_string(path).unwrap_or_default();
        let signature_of = |name: &str| -> String {
            module_text
                .lines()
                .find(|l| {
                    let l = crate::emit::without_marks(l);
                    l.starts_with(&format!("{name} :")) || l.starts_with(&format!("{name} {{"))
                })
                .unwrap_or("")
                .to_string()
        };
        let mut tsv = String::from("declaration\tstatus\tdetail\tgenerated signature\n");
        let (mut n, mut adm, mut rej, mut hole, mut blk) = (0, 0, 0, 0, 0);
        for d in v["declarations"].as_array().into_iter().flatten() {
            n += 1;
            let name = d["name"].as_str().unwrap_or("?");
            let status = d["status"].as_str().unwrap_or("?");
            let blocked: Vec<&str> = d["depends_on_unadmitted"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|x| x.as_str())
                .collect();
            let first_error = d["errors"]
                .as_array()
                .and_then(|a| a.first())
                .map(|e| {
                    format!(
                        "{}: {}",
                        e["kind"].as_str().unwrap_or(""),
                        e["message"].as_str().unwrap_or("")
                    )
                })
                .unwrap_or_default();
            let one_line = |s: &str| s.replace(['\n', '\t'], " ");
            let why = reasons.get(&format!("{module}.{name}"));
            match status {
                "admitted" => adm += 1,
                _ if let Some(detail) = hole_row(status, why, &first_error) => {
                    hole += 1;
                    let _ = writeln!(
                        tsv,
                        "{name}\thole\t{}\t{}",
                        one_line(&detail),
                        signature_of(name)
                    );
                }
                "skipped" => {
                    blk += 1;
                    let _ = writeln!(
                        tsv,
                        "{name}\tblocked-by:{}\t\t{}",
                        blocked.join(","),
                        signature_of(name)
                    );
                }
                _ => {
                    rej += 1;
                    let _ = writeln!(
                        tsv,
                        "{name}\t{status}\t{}\t{}",
                        one_line(&first_error),
                        signature_of(name)
                    );
                }
            }
        }
        if adm != n {
            all_clean = false;
            std::fs::write(residue.join(format!("{module}.tsv")), tsv)?;
        } else {
            let _ = std::fs::remove_file(residue.join(format!("{module}.tsv")));
        }
        let _ = writeln!(md, "| {module} | {n} | {adm} | {rej} | {hole} | {blk} |");
        t_decl += n;
        t_adm += adm;
        t_rej += rej;
        t_hole += hole;
        t_blk += blk;
    }
    let _ = writeln!(
        md,
        "| **total** | {t_decl} | {t_adm} | {t_rej} | {t_hole} | {t_blk} |"
    );
    std::fs::write(residue.join("SUMMARY.md"), md)?;
    eprintln!(
        "agda2antt: residue: {t_decl} declarations, {t_adm} admitted, {t_rej} rejected, {t_hole} holes, {t_blk} blocked -> {}",
        residue.display()
    );
    Ok(all_clean)
}

/// The admitted declaration names of a module, from 'antt report' (None if the report is not
/// readable — the module did not load).
fn admitted_names(
    antt: &Path,
    path: &Path,
) -> R<Option<(std::collections::HashSet<String>, usize)>> {
    let out = Command::new(antt).arg("report").arg(path).output()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let v: serde_json::Value = match serde_json::from_str(&text) {
        Ok(v) => v,
        Err(_) => return Ok(None),
    };
    if !v["stopped"].is_null() {
        return Ok(None);
    }
    let mut names = std::collections::HashSet::new();
    let mut total = 0;
    for d in v["declarations"].as_array().into_iter().flatten() {
        total += 1;
        if d["status"].as_str() == Some("admitted")
            && let Some(n) = d["name"].as_str()
        {
            names.insert(n.to_string());
        }
    }
    Ok(Some((names, total)))
}

/// A generated module split at the emitter's marker lines: (header, [(name, block)]).
fn blocks(text: &str) -> (String, Vec<(String, String)>) {
    let marker = crate::emit::MARKER;
    let mut header = String::new();
    let mut out: Vec<(String, String)> = Vec::new();
    for line in text.split_inclusive('\n') {
        if let Some(name) = line.strip_prefix(marker) {
            out.push((name.trim().to_string(), String::new()));
        } else if let Some(last) = out.last_mut() {
            last.1.push_str(line);
        } else {
            header.push_str(line);
        }
    }
    (header, out)
}

/// The names a block exports: its declaration's name and, for a data declaration, its
/// constructors — read off the text the emitter writes (decl.rs data_decl / trunc.rs: the head
/// 'pub data D … where' on one line, then one constructor per line as two spaces, the name, ' : ').
/// A miss can only make pruning louder, never lose work silently: on a dropped block it leaves a
/// stale import name (the importer stops loading → error); on a kept block it lets a live spelling
/// be trimmed, which un-admits the importer in the next round (→ the late-drop error).
fn exported(name: &str, block: &str) -> Vec<String> {
    let mut out = vec![name.to_string()];
    let mut in_data = false;
    for line in block.lines() {
        if line.starts_with("pub data ") {
            in_data = true;
            continue;
        }
        if in_data {
            if let Some(rest) = line.strip_prefix("  ")
                && let Some((c, _)) = rest.split_once(" : ")
                && !c.contains(' ')
            {
                out.push(c.to_string());
                continue;
            }
            in_data = false;
        }
    }
    out
}

/// What a line of a header passes on, if it is marked 'pub'.
pub fn passed_on(line: &str) -> Option<Import<'_>> {
    let line = line.strip_prefix("unfoldable ").unwrap_or(line);
    Import::read(line.strip_prefix("pub ")?)
}

/// Keep only admitted declaration blocks in every generated module under root/src and trim the
/// header accordingly (a name is removed from a list of M's names iff it was exported by
/// a block DROPPED from M and by no block KEPT in M — constructors overload by spelling — so a
/// mis-parsed export can only leave a stale name, which antt reports loudly, never delete work);
/// a generated module left with no declaration at all is removed from the tree, with every
/// 'use' of it in the generated modules, and the 'mod' lines are written anew (tree.rs); repeat until a round changes nothing, then verify that
/// every module — hand-written ones included — loads, declares something or passes it on, and is admitted in
/// full. antt admits a declaration only when everything it uses is admitted, so every drop
/// belongs in round 0: a module that stops loading, or a declaration that stops being admitted,
/// in a later round means the rewriting lost something (or antt admitted a user of a record or
/// data type whose companion definitions it refused), and is an error (the tree is then
/// left half-pruned; regen.sh regenerates it from scratch). Returns the number of generated
/// blocks kept and dropped and of modules removed.
pub fn prune(root: &Path, antt: &Path) -> R<(usize, usize, usize)> {
    prune_with(root, |path| admitted_names(antt, path))
}

type Admitted = Option<(std::collections::HashSet<String>, usize)>;

/// 'prune' over any oracle for "which declarations of this module file are admitted, and how
/// many it declares" (None: the module does not load) — antt's report in production, a fake in
/// the tests below.
fn prune_with(root: &Path, report: impl Fn(&Path) -> R<Admitted>) -> R<(usize, usize, usize)> {
    use std::collections::{HashMap, HashSet};
    let src = root.join("src");
    let library = crate::antt_library::AnttLibrary::at(&src)?;
    let mut dropped_total = 0;
    let mut removed_total = 0;
    // the emitter's header, first line: "-- <Module>: generated by tools/agda2antt from …"
    let is_generated = |module: &str, text: &str| {
        text.lines()
            .next()
            .is_some_and(|l| l.starts_with(&format!("-- {module}: generated by tools/agda2antt")))
    };
    for round in 0..4 {
        let mut modules = Vec::new();
        modules_under(&src, &src, &mut modules)?;
        // what antt admits now, per module (and how many declarations it saw)
        let mut admitted: HashMap<String, (HashSet<String>, usize)> = HashMap::new();
        let mut unloadable = Vec::new();
        for (module, path) in &modules {
            match report(path)? {
                Some(r) => {
                    admitted.insert(module.clone(), r);
                }
                None => unloadable.push(module.clone()),
            }
        }
        if !unloadable.is_empty() {
            return Err(format!(
                "prune (round {round}): modules that do not load — {} (run 'antt check' on them in this half-pruned tree; a hand-written module importing a name antt does not admit or a generated module pruning left out, or a trimmed import a module still needs, shows up here; regenerate from scratch with port/cubical/regen.sh once repaired)",
                unloadable.join(", ")
            )
            .into());
        }
        // drop blocks; collect each generated module's DROPPED exports
        let mut dropped_exports: HashMap<String, HashSet<String>> = HashMap::new();
        let mut changed = false;
        // per generated module: its file, header text, and the blocks kept
        type Kept = (PathBuf, String, Vec<(String, String)>);
        let mut texts: HashMap<String, Kept> = HashMap::new();
        let mut late_drops: Vec<String> = Vec::new();
        for (module, path) in &modules {
            let text = std::fs::read_to_string(path)?;
            if !is_generated(module, &text) {
                continue; // hand-written: kept whole (and verified at the end)
            }
            let (header, bs) = blocks(&text);
            if bs.is_empty()
                && let Some((_, total)) = admitted.get(module)
                && *total > 0
            {
                return Err(format!(
                    "prune: {module} is marked generated and declares {total} thing(s) but has no '-- @generated' block markers — emitted by an older agda2antt? regenerate with port/cubical/regen.sh"
                )
                .into());
            }
            let adm = admitted
                .get(module)
                .map(|(a, _)| a.clone())
                .unwrap_or_default();
            let mut keep = Vec::new();
            let mut gone = HashSet::new();
            for (name, block) in bs {
                if adm.contains(&name) {
                    keep.push((name, block));
                } else {
                    if round > 0 {
                        late_drops.push(format!("{module}.{name}"));
                    }
                    gone.extend(exported(&name, &block));
                    changed = true;
                    dropped_total += 1;
                }
            }
            // a name is trimmed from importers only if NO surviving block of this module still
            // exports that spelling (constructors overload by spelling: two truncated HITs in one
            // module both export 'hub' and 'spoke')
            for (name, block) in &keep {
                for e in exported(name, block) {
                    gone.remove(&e);
                }
            }
            dropped_exports.insert(module.clone(), gone);
            texts.insert(module.clone(), (path.clone(), header, keep));
        }
        // every drop happens in round 0: a declaration admitted there and not admitted after
        // pruning was admitted on the strength of something antt did not admit (antt enters a
        // record or data type whose companion definitions it refused, so its users check) or
        // lost a name to the import trimming — either way it would leave the tree without a row
        // in the residue, so stop and let someone look rather than commit the loss silently
        if !late_drops.is_empty() {
            return Err(format!(
                "prune (round {round}): declarations admitted before pruning are not admitted after it — {} (run 'antt check' on their modules in this half-pruned tree to see why; regenerate from scratch with port/cubical/regen.sh once understood)",
                late_drops.join(", ")
            )
            .into());
        }
        // a generated module none of whose declarations survives is left out of the tree
        // (its dropped declarations, if it had any, are rows in the residue): an empty module
        // says nothing, and the port gate rightly refuses one
        let mut removed: HashSet<String> = texts
            .iter()
            .filter(|(_, (_, _, keep))| keep.is_empty())
            .map(|(module, _)| module.clone())
            .collect();
        // What a module passes on from below: a line goes with what it names, and a module stays for a line that stays.
        // What went below is also gone under the path by which other files name it.
        let mut lost_lines: HashSet<String> = HashSet::new();
        for (module, (_, header, _)) in &texts {
            for line in header.lines() {
                let Some(passed) = passed_on(line) else {
                    continue;
                };
                let Some(from) = library.module_at(passed.path()) else {
                    continue;
                };
                let mut gone = dropped_exports.get(from).cloned().unwrap_or_default();
                let mut found_in = module.clone();
                match &passed {
                    Import::Names(_, names) => gone.retain(|g| names == &[g]),
                    Import::Module(..) => found_in = format!("{module}.{}", last(from)),
                    Import::All(_) => {}
                }
                let emptied = texts.get(from).is_none_or(|(_, _, keep)| keep.is_empty());
                if emptied || (matches!(passed, Import::Names(..)) && !gone.is_empty()) {
                    lost_lines.insert(line.to_string());
                    removed.extend((found_in != *module).then(|| found_in.clone()));
                } else {
                    removed.remove(module);
                }
                dropped_exports.entry(found_in).or_default().extend(gone);
            }
        }
        for (module, (path, ..)) in texts.iter().filter(|(m, _)| removed.contains(*m)) {
            std::fs::remove_file(path)?;
            // and the directories that held only it, up to src/
            let mut dir = path.parent();
            while let Some(d) = dir
                && d != src
                && std::fs::read_dir(d)?.next().is_none()
            {
                std::fs::remove_dir(d)?;
                dir = d.parent();
            }
            eprintln!("agda2antt: prune: {module} has no admitted declaration — module left out");
            changed = true;
            removed_total += 1;
