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
    Edit-Text "$Std/fs/system.rt" "use crate::fs::status::STATUS_BYTES;`nuse crate::fs::{AsPath, Metadata};`n" "use crate::fs::AsPath;`n"
    Edit-Text "$Std/fs/system.rt" "use crate::os::linux;`n" "use os::windows::file as native;`n"
    Edit-Text "$Std/fs/system.rt" @'
    let mut status = [0; STATUS_BYTES];
    if linux::fstat(file, &mut status) == 0 {
        let left = Metadata::of(&status).len().saturating_sub(position);
'@ @'
    if let Ok(status) = native::status(file) {
        let left = status.size.saturating_sub(position);
'@

    Edit-Text "$Std/fs/file/access.rt" '{SEEK_CUR, SEEK_END, SEEK_SET, to_position}' '{SEEK_CUR, SEEK_END, SEEK_SET}'
    Edit-Text "$Std/fs/file/access.rt" 'match to_position(self.call_seek(offset as usize, origin)) {' 'match self.call_seek(offset as usize, origin) {'
    Edit-Text "$Std/fs/file/access.rt" 'return Ok(position as u64)' 'return Ok(position)'

    Edit-Text "$Std/fs/links.rt" "use crate::fs::extended::{self, AT_SYMLINK_NOFOLLOW};`n" "use os::windows::file::OPEN_LINK;`n"
    Edit-Text "$Std/fs/links.rt" "use crate::fs::status::STATUS_BYTES;`n" "use crate::fs::metadata::status_at;`n"
    Edit-Text "$Std/fs/links.rt" @'
    let path = to_string(path)?;
    if let Some(answer) = extended::status(AT_FDCWD, path.as_slice(), AT_SYMLINK_NOFOLLOW) {
        return extended::described(answer);
    }
    let mut status = [0; STATUS_BYTES];
    to_unit(linux::lstat(path.as_slice(), &mut status))?;
    Ok(Metadata::of(&status))
'@ '    status_at(path.as_ref().bytes(), OPEN_LINK)'

    Edit-Text "$Std/fs/directory.rt" @'
use crate::fs::extended::{self, AT_SYMLINK_NOFOLLOW};
use crate::fs::file::{self, READING};
use crate::fs::path::Terminated;
use crate::fs::status::STATUS_BYTES;
use crate::fs::system::{start_of, to_string, to_unit};
use crate::fs::{AsPath, FileType, Metadata};
'@ @'
use crate::fs::file::{AT_FDCWD, READING};
use crate::fs::system::{start_of, to_string};
use crate::fs::{AsPath, FileType, Metadata, symlink_metadata};
'@
    Edit-Text "$Std/fs/directory.rt" 'use crate::{intrinsics, mem};' 'use crate::intrinsics;'
    Edit-Text "$Std/fs/directory.rt" @'
    let file = file::open(Terminated::of(path.as_ref().bytes()), READING + O_DIRECTORY, 0)?;
    let directory = file.descriptor();
    mem::forget(file);
    Ok(ReadDir::new(directory, path.as_ref()))
'@ @'
    let name = to_string(path.as_ref())?;
    let directory = checked(linux::openat(AT_FDCWD, name.as_slice(), READING + O_DIRECTORY, 0))?;
    Ok(ReadDir::new((directory & 0xffff_ffff) as u32, path.as_ref()))
'@
    Edit-Text "$Std/fs/directory.rt" @'
        let name = to_string(&self.name)?;
        if let Some(answer) = extended::status(self.directory.descriptor, name.as_slice(), AT_SYMLINK_NOFOLLOW) {
            return extended::described(answer);
        }
        let mut status = [0; STATUS_BYTES];
        to_unit(linux::newfstatat(self.directory.descriptor, name.as_slice(), &mut status, AT_SYMLINK_NOFOLLOW))?;
        Ok(Metadata::of(&status))
'@ '        symlink_metadata(self.path())'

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
