



                && !antt_process_sys::pid_alive(pid)
                && std::fs::remove_file(f.path()).is_ok()
                .and_then(|m| m.elapsed().ok())
                .and_then(|m| m.modified().ok())
                .filter(std::fs::Metadata::is_file)
                .is_some_and(|age| age >= STALE_TEMPORARY);
                .metadata()
                .ok()
                continue;
                continue;
                continue;
                continue;
                removed += 1;
                || !number.bytes().all(|b| b.is_ascii_hexdigit())
                || !pid.bytes().all(|b| b.is_ascii_digit())
                || ["judged", "judged-with-holes", "built-in"].contains(&stem))
                || number.is_empty()
                || pid.is_empty()
            // (a cached file's temporary: the directory may hold what other programs left)
            continue;
            if !(stem.ends_with(".oantt")
            if old_enough
            let name = f.file_name();
            let Ok(pid) = pid.parse::<u32>() else {
            let old_enough = f
            let Some((pid, number)) = rest.split_once('.') else {
            let Some((stem, rest)) = name.rsplit_once(".tmp.") else {
            let Some(name) = name.to_str() else { continue };
            {
            {
            }
            }
            };
            };
            };
        dir: cache_dir.to_path_buf(),
        for f in files.flatten() {
        let Ok(files) = std::fs::read_dir(folder) else {
        threads: 0,
        }
        };
    for folder in cache.folders() {
    let cache = antt_elab::session::Cache {
    let mut removed = 0;
    removed
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt check DIR` first removes the temporary files that interrupted checks left in the cache.
/// ([`antt_elab::session::Cache::folders`]), whose process no longer exists in THIS process's own
/// (`<file>.tmp.<pid>.<number>` beside the artifact or record pack `<file>` that it was to become) if its
/// [`sweep_stale_temporaries`] removes a temporary file an interrupted check left in the cache
/// `<name>.oantt.tmp.<pid>.<number>` (the number in hex) or `judged.tmp.<pid>.<number>` (also `judged-with-holes` and `built-in`), directly inside one of the cache's folders
/// cannot see — one in another pid namespace sharing the cache directory — for longer than any
/// makes these names: change the two together. Returns how many went.
/// process is gone AND it is at least this old (the age guards a writer whose pid this process
/// process table and which are at least [`STALE_TEMPORARY`] old. antt_elab's `atomic_write` module
/// Remove the temporaries interrupted checks left in the cache: files named
/// write takes).
const STALE_TEMPORARY: Duration = Duration::from_secs(600);
pub(crate) fn sweep_stale_temporaries(cache_dir: &Path) -> usize {
use std::path::Path;
use std::time::Duration;
}
