





                    .map_err(|_| invalid(format!("bad Content-Length {value:?}")))?,
                    .parse()
                    .trim()
                value
            );
            .ok_or_else(|| invalid(format!("malformed header line {l:?}")))?;
            .split_once(':')
            break; // end of headers
            length = Some(
            return Ok(None);
        if input.read_line(&mut line)? == 0 {
        if l.is_empty() {
        if name.trim().eq_ignore_ascii_case("content-length") {
        let (name, value) = l
        let l = line.trim_end_matches(['\r', '\n']);
        line.clear();
        return Err(invalid(format!("Content-Length {n} exceeds {MAX_MESSAGE}")));
        }
        }
        }
    if n > MAX_MESSAGE {
    input.read_exact(&mut body)?;
    io::Error::new(io::ErrorKind::InvalidData, msg)
    let bytes = serde_json::to_vec(body).map_err(io::Error::other)?;
    let mut body = vec![0u8; n];
    let mut length: Option<usize> = None;
    let mut line = String::new();
    let n = length.ok_or_else(|| invalid("message without Content-Length".into()))?;
    loop {
    Ok(Some(body))
    output.flush()
    output.write_all(&bytes)?;
    write!(output, "Content-Length: {}\r\n\r\n", bytes.len())?;
    }
    }
// Modified by Anthropic, 2026-12-15
//! The base protocol's framing: `Content-Length: N\r\n\r\n` then N bytes of UTF-8 JSON.
/// `Content-Length` are skipped (`Content-Type` is the only other one the specification defines).
/// is an error, not an allocation.
/// Larger than any document an editor sends whole (sync is full-text); a header claiming more
/// The next message's body, or `None` at end of input. Header fields other than
const MAX_MESSAGE: usize = 256 << 20;
fn invalid(msg: String) -> io::Error {
pub fn read_message(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
pub fn write_message(output: &mut impl Write, body: &serde_json::Value) -> io::Result<()> {
use std::io::{self, BufRead, Write};
}
}
}
