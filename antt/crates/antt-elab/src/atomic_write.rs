



                        "{tried} temporary file names in a row beside {} are taken, the last of them {}: delete the files named *.oantt.tmp.* in {}",
                        Err(e)
                        let _ = std::fs::remove_file(&tmp);
                        path.display(),
                        path.parent().unwrap_or(path).display()
                        tmp.display(),
                    ),
                    Err(e) => {
                    format!(
                    Ok(()) => Ok(tmp),
                    std::io::ErrorKind::AlreadyExists,
                    }
                ));
                drop(file);
                let written = file.write_all(bytes);
                return Err(std::io::Error::new(
                return match written {
                };
            .create_new(true)
            .open(&tmp);
            .write(true)
            Err(_) => {
            Err(_) if tried < TEMPORARY_NAMES_TRIED => number = number.wrapping_add(1),
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return Err(e),
            Ok(mut file) => {
            }
            }
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
        let _ = std::fs::remove_file(&tmp);
        let made = std::fs::OpenOptions::new()
        let mut tmp = path.as_os_str().to_os_string();
        let tmp = std::path::PathBuf::from(tmp);
        match made {
        return Ok(());
        tmp.push(format!(".tmp.{}.{number:x}", std::process::id()));
        tried += 1;
        }
    #[cfg(antt_second_reading)]
    bytes: &[u8],
    first: u128,
    if crate::second_reading::the_cache_is_shut() {
    if renamed.is_err() {
    let mut number = first;
    let mut tried = 0;
    let now = std::time::SystemTime::now()
    let renamed = std::fs::rename(&tmp, path);
    let tmp = write_temporary_beside(path, bytes, now)?;
    loop {
    path: &std::path::Path,
    renamed
    use std::io::Write;
    }
    }
    }
) -> std::io::Result<std::path::PathBuf> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Writing a cache file whole or not at all: [`write_atomic`].
/// ([`write_temporary_beside`]), renamed into place, so a concurrent reader never sees a torn file
/// [`TEMPORARY_NAMES_TRIED`] tries in all. `create_new` makes the operating system refuse a name
/// `<path>.tmp.<process id>.<number in hex>`: the number is `first` (the
/// and no two writers ever write one temporary. A write or rename that fails (a full disk, a
/// caller's clock, in nanoseconds) or, while that name is taken, the next,
/// died mid-write is swept when a later `antt check DIR` starts.
/// directory that cannot be written) takes its temporary away again; one left by a process that
/// fails removes the file.
/// How many names [`write_temporary_beside`] tries before it gives the write up.
/// in crates/antt's `sweep` module parses this shape: change the two together. A write that
/// Make a NEW file beside `path` holding `bytes` and return its name,
/// that exists, so no two writers ever write one temporary, even with equal process ids (two
/// threads of one process; two containers over one cache directory). `sweep_stale_temporaries`
/// Write `bytes` to `path` whole or not at all: a temporary beside it that this call alone made
pub(crate) const TEMPORARY_NAMES_TRIED: u32 = 16;
pub(crate) fn write_atomic(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
pub(crate) fn write_temporary_beside(
}
}
