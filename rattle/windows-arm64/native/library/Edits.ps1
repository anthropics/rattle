# What changes in upstream's library, beside the files that ours replace. Os and
# Std are the folders of the copy. Each edit fails if its text isn't there once.

# This file may have either kind of line end, and the copy has line feeds.
function Edit-Text([string]$Path, [string]$Old, [string]$New) {
    Update-CompilerText $Path $Old.ReplaceLineEndings("`n") $New.ReplaceLineEndings("`n")
}

function Edit-Library([string]$Os, [string]$Std) {
    Edit-Text "$Os/lib.rt" "pub mod thread_local;`n" "pub mod thread_local;`npub mod windows;`n"
    Edit-Text "$Std/os.rt" "pub mod unix;`n" "pub mod unix;`npub mod windows;`n"
    Edit-Streams $Std
    Edit-Files $Std
    Edit-Paths $Std
    Edit-Environment $Std
}

# Reading and writing. An `Errno` holds Windows's number, and none of those means that
# a call was interrupted: 4, which does on Linux, is "too many open files".
function Edit-Streams([string]$Std) {
    Edit-Text "$Std/io.rt" "use crate::os::linux;`n" "use crate::os::windows::errno_of;`nuse os::windows::file as native;`n"
    Edit-Text "$Std/io.rt" 'const BAD_DESCRIPTOR: u16 = 9;' 'const BAD_DESCRIPTOR: u16 = 6;'
    Edit-Text "$Std/io.rt" 'decode(linux::read(file, buffer))' 'native::read(file, buffer).map_err(errno_of)'
    Edit-Text "$Std/io.rt" 'decode(linux::write(file, bytes))' 'native::write(file, bytes).map_err(errno_of)'

    Edit-Text "$Std/io/filling.rt" "use crate::intrinsics;`n" "use crate::intrinsics;`nuse crate::io::Errno;`nuse crate::os::windows::errno_of;`nuse os::windows::file as native;`n"
    Edit-Text "$Std/io/filling.rt" "/// Returns Linux's answer. The caller" '/// The caller'
    Edit-Text "$Std/io/filling.rt" 'file: u32) -> isize' 'file: u32) -> Result<usize, Errno>'
    Edit-Text "$Std/io/filling.rt" 'let answer = intrinsics::read(file, start, room);' 'let answer = native::read_to(file, start as *mut u8, room).map_err(errno_of);'
    Edit-Text "$Std/io/filling.rt" @'
        if answer < 0 {
            intrinsics::store(place, Vec::from_parts(buffer, len, capacity));
            return answer;
        }
        intrinsics::store(place, Vec::from_parts(buffer, len + answer as usize, capacity));
'@ @'
        let count = match answer {
            Ok(count) => count,
            Err(_) => 0,
        };
        intrinsics::store(place, Vec::from_parts(buffer, len + count, capacity));
'@

    Edit-Text "$Std/io/to_end.rt" "const INTERRUPTED: u16 = 4;`n" ''
    Edit-Text "$Std/io/to_end.rt" 'Ok(_) | Err(Errno(INTERRUPTED)) => {}' 'Ok(_) => {}'
    Edit-Text "$Std/io/to_end.rt" 'io::decode(filling::read(bytes, file))' 'filling::read(bytes, file)'

    Edit-Text "$Std/io/session.rt" 'use crate::io::{self, Errno, decode};' 'use crate::io::{self, Errno};'
    Edit-Text "$Std/io/session.rt" @'
        let len = bytes.len();
        let start = io::start_for(bytes.as_ptr(), len);
        decode(unsafe { intrinsics::write(1, start, len) })
'@ '        io::write(1, bytes)'
    Edit-Text "$Std/io/session.rt" @'
        let len = buffer.len();
        let start = io::start_for(buffer.as_mut_ptr(), len);
        decode(unsafe { intrinsics::read(0, start, len) })
'@ '        io::read(0, buffer)'

    Edit-Text "$Std/io/shared_stream.rt" "const INTERRUPTED: u16 = 4;`n" ''
    Edit-Text "$Std/io/shared_stream.rt" "            Err(Some(Errno(INTERRUPTED))) => {}`n" ''
    Edit-Text "$Std/io/shared_stream.rt" @'
const DEVICE_FAILED: u16 = 5;
const WOULD_BLOCK: u16 = 11;
const NO_SPACE: u16 = 28;
const BROKEN_PIPE: u16 = 32;
'@ @'
const DEVICE_FAILED: u16 = 1117;
const NO_SPACE: u16 = 112;
/// The first if the other end is gone, and the second if it is closing.
const BROKEN_PIPE: u16 = 109;
const CLOSING_PIPE: u16 = 232;
'@
    Edit-Text "$Std/io/shared_stream.rt" @'
            Some(Errno(DEVICE_FAILED)) => failed_print_text!(EIO),
            Some(Errno(WOULD_BLOCK)) => failed_print_text!(EAGAIN),
            Some(Errno(NO_SPACE)) => failed_print_text!(ENOSPC),
            Some(Errno(BROKEN_PIPE)) => failed_print_text!(EPIPE),
'@ @'
            Some(Errno(DEVICE_FAILED)) => failed_print_text!(Device),
            Some(Errno(NO_SPACE)) => failed_print_text!(Space),
            Some(Errno(BROKEN_PIPE | CLOSING_PIPE)) => failed_print_text!(Pipe),
'@

    Edit-Text "$Std/io/error.rt" "const INTERRUPTED: i32 = 4;`n" ''
    Edit-Text "$Std/io/error.rt" 'Cause::Code(code) => *code == INTERRUPTED,' 'Cause::Code(_) => false,'
    # Each number has the text of its kind.
    Edit-Text "$Std/io/error.rt" "use crate::third_party::llvm_libc::error_texts::{UNKNOWN_ERROR, error_text};`n" ''
    Edit-Text "$Std/io/error.rt" @'
            Cause::Code(code) => match error_text(*code) {
                Some(text) => write!(f, "{text} (os error {code})"),
                None => write!(f, "{UNKNOWN_ERROR} {code} (os error {code})"),
            },
'@ '            Cause::Code(code) => write!(f, "{} (os error {code})", kind_of(*code).text()),'
    Edit-Text "$Std/io/error.rt" 'let (kind, text) = (kind_of(*code), error_text(*code));' 'let kind = kind_of(*code);'
    Edit-Text "$Std/io/error.rt" "                let message = SystemMessage { code: *code, text };`n" ''
    Edit-Text "$Std/io/error.rt" @'
/// What Linux's number for an error means, shown as a string.
#[derive(Clone, Copy)]
struct SystemMessage<'a> {
    code: i32,
    text: Option<&'a str>,
}

impl Debug for SystemMessage<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.text {
            Some(text) => Debug::fmt(&text, f),
            None => write!(f, "\"{UNKNOWN_ERROR} {}\"", self.code),
        }
    }
}
'@ ''
    Edit-Text "$Std/io/error.rt" '.field("message", &message).finish()' '.field("message", &kind.text()).finish()'

    # One call for each buffer, and none after the first that is cut short. A pipe may have
    # nothing more, and another read would wait for it.
    Edit-Text "$Std/io/vectored.rt" "use crate::io::{Errno, decode};`n" "use crate::io::{Errno, decode};`nuse crate::os::windows::errno_of;`nuse os::windows::file as native;`n"
    Edit-Text "$Std/io/vectored.rt" 'decode(unsafe { intrinsics::readv(file, buffers.as_mut_ptr(), count) })' 'read_each(file, buffers.split_at_mut(count).0, None)'
    Edit-Text "$Std/io/vectored.rt" 'decode(unsafe { intrinsics::writev(file, buffers.as_ptr(), count) })' 'write_each(file, buffers.split_at(count).0, None)'
    Edit-Text "$Std/io/vectored.rt" 'decode(unsafe { intrinsics::preadv(file, buffers.as_mut_ptr(), count, offset) })' 'read_each(file, buffers.split_at_mut(count).0, Some(offset as u64))'
    Edit-Text "$Std/io/vectored.rt" 'decode(unsafe { intrinsics::pwritev(file, buffers.as_ptr(), count, offset) })' 'write_each(file, buffers.split_at(count).0, Some(offset as u64))'
    Edit-Text "$Std/io/vectored.rt" 'pub(crate) fn usable(' @'
fn read_each(file: u32, buffers: &mut [IoSliceMut<'_>], offset: Option<u64>) -> result::Result<usize, Errno> {
    let mut total: usize = 0;
    for buffer in buffers {
        let size = buffer.len();
        if size == 0 { continue; }
        if total > 0 && !native::is_on_disk(file) { break; }
        let outcome = match offset {
            Some(offset) => native::read_at(file, buffer, offset.saturating_add(total as u64)),
            None => native::read(file, buffer),
        };
        match outcome {
            Ok(count) => {
                total += count;
                if count < size { break; }
            }
            Err(code) if total == 0 => return Err(errno_of(code)),
            Err(_) => break,
        }
    }
    Ok(total)
}

fn write_each(file: u32, buffers: &[IoSlice<'_>], offset: Option<u64>) -> result::Result<usize, Errno> {
    let mut total: usize = 0;
    for buffer in buffers {
        let size = buffer.len();
        if size == 0 { continue; }
        let outcome = match offset {
            Some(offset) => native::write_at(file, buffer, offset.saturating_add(total as u64)),
            None => native::write(file, buffer),
        };
        match outcome {
            Ok(count) => {
                total += count;
                if count < size { break; }
            }
            Err(code) if total == 0 => return Err(errno_of(code)),
            Err(_) => break,
        }
    }
    Ok(total)
}

/// How many of the buffers one call uses.
pub(crate) fn usable(
'@

    Edit-Text "$Std/io/seek.rt" "use crate::io::adapters::widen;`n" ''
    Edit-Text "$Std/io/seek.rt" "use crate::os::fd::checked;`nuse crate::os::linux;`n" "use crate::os::windows::error_of;`nuse os::windows::file as native;`n"
    Edit-Text "$Std/io/seek.rt" @'
    let Ok(offset) = isize::try_from(offset) else {
        return Err(ErrorKind::InvalidInput.into())
    };
    Ok(widen(checked(linux::lseek(file, offset.cast_unsigned(), origin))?))
'@ '    native::seek(file, offset, origin).map_err(error_of)'
}

function Edit-Files([string]$Std) {
    Edit-Text "$Std/fs/file/access.rt" '{SEEK_CUR, SEEK_END, SEEK_SET, to_position}' '{SEEK_CUR, SEEK_END, SEEK_SET}'
    Edit-Text "$Std/fs/file/access.rt" 'match to_position(self.call_seek(offset as usize, origin)) {' 'match self.call_seek(offset as usize, origin) {'
    Edit-Text "$Std/fs/file/access.rt" 'return Ok(position as u64)' 'return Ok(position)'

    # What only Unix has.
    Edit-Text "$Std/fs.rt" "mod extended;`n" ''
    Edit-Text "$Std/fs.rt" "mod path;`n" ''
    Edit-Text "$Std/fs.rt" "pub(crate) mod ownership;`n" ''
    Edit-Text "$Std/fs/logged.rt" "pub use crate::fs::directory::Names;`n" ''
    Edit-Text "$Std/os/linux.rt" "pub mod fs;`n" ''

    Edit-Text "$Std/os/fd/owned.rt" "use crate::os::linux;`n" "use crate::os::windows::error_of;`nuse os::windows::file as native;`n"
    Edit-Text "$Std/os/fd/owned.rt" "const F_DUPFD_CLOEXEC: u32 = 1030;`n" ''
    Edit-Text "$Std/os/fd/owned.rt" "/// A copy doesn't take the place of a standard stream that is closed.`nconst FIRST_COPY: u32 = 3;`n" ''
    Edit-Text "$Std/os/fd/owned.rt" 'OwnedFd::from_answer(linux::fcntl_dupfd_cloexec(descriptor, F_DUPFD_CLOEXEC, FIRST_COPY))' 'Ok(OwnedFd { descriptor: native::duplicate(descriptor).map_err(error_of)? })'
    Edit-Text "$Std/os/fd/owned.rt" 'unsafe { linux::close(self.descriptor) };' 'let _ = native::close(self.descriptor);'
}

# Drives, shares and backslashes. path/prefix.rt says what a path may start with.
function Edit-Paths([string]$Std) {
    Edit-Text "$Std/path.rt" "mod key;`n" "mod joining;`nmod key;`nmod prefix;`n"
    Edit-Text "$Std/path.rt" "pub use queries::absolute;`n" "pub use prefix::Prefix;`npub use queries::absolute;`n"
    Edit-Text "$Std/path.rt" "MAIN_SEPARATOR: char = '/'" "MAIN_SEPARATOR: char = '\\'"
    Edit-Text "$Std/path.rt" 'MAIN_SEPARATOR_STR: &str = "/"' 'MAIN_SEPARATOR_STR: &str = "\\"'
    Edit-Text "$Std/path.rt" '    character == MAIN_SEPARATOR' "    character == MAIN_SEPARATOR || character == '/'"
    Edit-Text "$Std/path.rt" '        !self.has_root()' '        !self.is_absolute()'
    Edit-Text "$Std/path.rt" "    {`n        self.has_root()" "    {`n        self.has_root() && self.components().prefix().is_some()"
    Edit-Text "$Std/path.rt" "!self.bytes.is_empty() && self.bytes[0] == b'/'" 'self.components().is_rooted()'
    Edit-Text "$Std/path.rt" 'if let Component::RootDir = rest.next_back()? {' 'if let Component::RootDir | Component::Prefix(_) = rest.next_back()? {'
    Edit-Text "$Std/path.rt" '(self.iter(), base.as_ref().iter())' '(self.components(), base.as_ref().components())'
    Edit-Text "$Std/path.rt" '(self.iter(), child.as_ref().iter())' '(self.components(), child.as_ref().components())'
    Edit-Text "$Std/path.rt" 'fn is_same(expected: RefOsStr<''_>, found: Option<RefOsStr<''_>>)' 'fn is_same(expected: Component<''_>, found: Option<Component<''_>>)'
    Edit-Text "$Std/path.rt" 'other.bytes == expected.bytes' 'other == expected'

    Edit-Text "$Std/path/buffer.rt" "use crate::path::key::{are_equal, hash, order};`n" "use crate::path::joining;`nuse crate::path::key::{are_equal, hash, order};`n"
    Edit-Text "$Std/path/buffer.rt" @'
        let added = path.as_ref();
        if added.is_absolute() {
            self.bytes.clear();
        } else if needs_separator(self.bytes.as_slice()) {
            self.bytes.push(b'/');
        }
        Vec::extend_from_bytes(&mut self.bytes, added.bytes());
'@ '        joining::push(&mut self.bytes, path.as_ref());'
    Edit-Text "$Std/path/buffer.rt" @'
fn needs_separator(path: &[u8]) -> bool
    ensures { result ≡ not (eqb (length path.now) 0 || specs.parts.is_separator path.now (length path.now - 1)) }
{
    !path.is_empty() && path[path.len() - 1] != b'/'
}
'@ ''
    Edit-Text "$Std/path/buffer.rt" "assert!(find_byte(b'/', extension).is_none());" "assert!(find_byte(b'/', extension).is_none() && find_byte(b'\\', extension).is_none());"

    Edit-Text "$Std/path/queries.rt" "use crate::env;`n" ''
    Edit-Text "$Std/path/queries.rt" "use crate::io::{self, Error, message};`n" "use crate::io::{self, Error, message};`nuse crate::os::windows::wide;`n"
    Edit-Text "$Std/path/queries.rt" 'with its `..` and links unresolved.' 'with its links unresolved. Windows takes out the `..`.'
    Edit-Text "$Std/path/queries.rt" @'

    let whole = if path.is_absolute() { path.to_path_buf() } else { env::current_dir()?.as_path().join(path) };

    // POSIX lets exactly two separators at the start mean something else.
    let is_doubled = path.bytes().starts_with("//".as_bytes()) && !path.bytes().starts_with("///".as_bytes());
    let mut tidy = PathBuf::from(if is_doubled { "//" } else { "/" });
    let mut parts = whole.as_path().components();
    parts.next();
    while let Some(part) = parts.next() {
        tidy.push(part);
    }
    if path.bytes().ends_with("/".as_bytes()) {
        tidy.push("");
    }
    Ok(tidy)
'@ '    Ok(PathBuf::from(wide::absolute(path.bytes())?))'

    Edit-Text "$Std/fs/arguments.rt" "copied(&[b'/'])" "copied(&[b'\\'])"
}

# The environment, exit codes and random keys.
function Edit-Environment([string]$Std) {
    Edit-Text "$Std/env.rt" 'since Linux on x86-64 is the only host' 'since Windows on ARM64 is the only host'
    foreach ($it in @(
        @('ARCH: &str = "x86_64"', 'ARCH: &str = "aarch64"'), @('FAMILY: &str = "unix"', 'FAMILY: &str = "windows"'),
        @('OS: &str = "linux"', 'OS: &str = "windows"'), @('DLL_EXTENSION: &str = "so"', 'DLL_EXTENSION: &str = "dll"'),
        @('DLL_PREFIX: &str = "lib"', 'DLL_PREFIX: &str = ""'), @('DLL_SUFFIX: &str = ".so"', 'DLL_SUFFIX: &str = ".dll"'),
        @('EXE_EXTENSION: &str = ""', 'EXE_EXTENSION: &str = "exe"'), @('EXE_SUFFIX: &str = ""', 'EXE_SUFFIX: &str = ".exe"')
    )) { Edit-Text "$Std/env.rt" $it[0] $it[1] }
    # Windows itself ignores the case of other letters too.
    Edit-Text "$Std/env.rt" 'if byte != name[0] {' 'if !byte.eq_ignore_ascii_case(&name[0]) {'

    Edit-Text "$Std/env/strings.rt" "use crate::fs;`nuse crate::os::linux;`n" "use crate::fs::working::answer;`nuse os::windows::process;`n"
    Edit-Text "$Std/env/strings.rt" "use crate::string::String;`n" "use crate::string::String;`nuse crate::vec::Vec;`n"
    Edit-Text "$Std/env/strings.rt" @'
    match var_os("TMPDIR") {
        Some(path) => PathBuf::from(path),
        None => PathBuf::from("/tmp"),
    }
'@ @'
    match answer(process::temporary_folder) {
        Ok(path) => path,
        Err(_) => PathBuf::from("C:\\Windows\\Temp"),
    }
'@
    Edit-Text "$Std/env/strings.rt" '/// `HOME`, or else what `/etc/passwd` has for the user.' '/// `USERPROFILE`, which Windows sets for every user.'
    Edit-Text "$Std/env/strings.rt" @'
    if let Some(path) = var_os("HOME") && !path.is_empty() {
        return Some(PathBuf::from(path));
    }
    let user = u32::try_from(linux::getuid()).ok()?;
    let accounts = fs::read("/etc/passwd").ok()?;
    for line in accounts.as_slice().split(|byte| *byte == b'\n') {
        if let Some(path) = listed_home(line, user) {
            return Some(PathBuf::from(owned(path)));
        }
    }
    None
}

/// A line of `/etc/passwd` is `name:password:user:group:comment:home:shell`.
#[partial]
fn listed_home(line: &[u8], user: u32) -> Option<&[u8]> {
    let mut fields = line.split(|byte| *byte == b':');
    let (_name, _password, number) = (fields.next()?, fields.next()?, fields.next()?);
    let (_group, _comment, home) = (fields.next()?, fields.next()?, fields.next()?);
    if core::str::from_utf8(number).ok()?.parse::<u32>().ok()? == user { Some(home) } else { None }
}
'@ @'
    let path = var_os("USERPROFILE")?;
    if path.is_empty() { None } else { Some(PathBuf::from(path)) }
}
'@
    Edit-Text "$Std/env/strings.rt" "/// Splits a list such as ``PATH``'s at its colons." "/// Splits a list such as ``PATH``'s at its semicolons, except those between quotes. The quotes go."
    Edit-Text "$Std/env/strings.rt" @'
        let mut path = self.rest.take()?;
        if let Some((first, later)) = split_at_first(path, b':') {
            path = first;
            self.rest = Some(later);
        }
        Some(PathBuf::from(owned(path)))
'@ @'
        let list = self.rest.take()?;
        let (mut path, mut is_quoted, mut index) = (Vec::new(), false, 0usize);
        while index < list.len() {
            let byte = list[index];
            index += 1;
            if byte == b'"' {
                is_quoted = !is_quoted;
            } else if byte == b';' && !is_quoted {
                self.rest = Some(list.split_at(index).1);
                break;
            } else {
                path.push(byte);
            }
        }
        Some(PathBuf::from(OsString::from_vec(path)))
'@
    Edit-Text "$Std/env/strings.rt" '/// Fails if a path has a colon.' '/// A path with a semicolon gets quotes. Fails if a path has a quote.'
    Edit-Text "$Std/env/strings.rt" @'
        if text.as_bytes().contains(&b':') {
            return Err(JoinPathsError(()));
        }
        list.push(separator);
        list.push(text);
        separator = ":";
'@ @'
        if text.as_bytes().contains(&b'"') {
            return Err(JoinPathsError(()));
        }
        let quote = if text.as_bytes().contains(&b';') { "\"" } else { "" };
        list.push(separator);
        list.push(quote);
        list.push(text);
        list.push(quote);
        separator = ";";
'@
    Edit-Text "$Std/env/strings.rt" 'path segment contains separator `:`' 'path segment contains `\"`'

    Edit-Text "$Std/process.rt" "use crate::os::linux;`n" "use crate::os::windows::process_id;`nuse os::windows::calls;`n"
    Edit-Text "$Std/process.rt" "/// Linux keeps only the low 8 bits of the code.`n" "/// Windows keeps the whole code.`n"
    Edit-Text "$Std/process.rt" 'linux::exit_group((code.cast_unsigned() % 256) as u8)' 'calls::terminate(code.cast_unsigned())'
    Edit-Text "$Std/process.rt" '(linux::getpid().cast_unsigned() % 0x8000_0000) as u32' 'process_id()'
    Edit-Text "$Std/process.rt" '"unix_exit_status"' '"windows_exit_status"'

    Edit-Text "$Std/collections/hash_map/random_state.rt" "use crate::os::linux;`n" "use os::windows::process;`n"
    Edit-Text "$Std/collections/hash_map/random_state.rt" 'asks Linux for the keys' 'asks Windows for the keys'
    Edit-Text "$Std/collections/hash_map/random_state.rt" "const INTERRUPTED: isize = -4;`n" ''
    Edit-Text "$Std/collections/hash_map/random_state.rt" @'
    loop {
        let mut bytes = [0; 8];
        match linux::getrandom(&mut bytes, 0) {
            8 => return u64::from_le_bytes(bytes),
            INTERRUPTED => {}
            _ => abort(),
        }
    }
'@ @'
    let mut bytes = [0; 8];
    if process::random(&mut bytes).is_err() { abort(); }
    u64::from_le_bytes(bytes)
'@
    # Windows's "not enough memory", which is why a thread doesn't start.
    Edit-Text "$Std/thread/builder.rt" 'const TRY_AGAIN: i32 = 11;' 'const NOT_ENOUGH_MEMORY: i32 = 8;'
    Edit-Text "$Std/thread/builder.rt" 'from_raw_os_error(TRY_AGAIN)' 'from_raw_os_error(NOT_ENOUGH_MEMORY)'
    Edit-Text "$Std/thread/builder.rt" "doesn't pass on Linux's number" "doesn't pass on Windows's number"
}
