//! Splits one LLVM module into several, which clang can compile side by side and in
//! much less memory each.
//!
//! Every function and global is defined in one part. The others that use it get a
//! declaration, or a copy that LLVM may only read and inline: of each constant, and
//! of each function that is small.

use super::Result;
use std::collections::{BTreeMap, BTreeSet};

/// In bytes of LLVM IR.
const SMALL_FUNCTION: usize = 1500;

struct Definition<'a> {
    text: &'a str,
    home: usize,
}

/// The names `@f1` and `@g1` in a text.
fn names(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices('@').filter_map(|(at, _)| {
        let rest = &text[at..];
        let digits = rest[1..].strip_prefix(['f', 'g'])?;
        let count = digits.bytes().take_while(u8::is_ascii_digit).count();
        // `@frexp` and `@g1x` are other names.
        let next = digits.as_bytes().get(count);
        let is_whole = next.is_none_or(|it| !it.is_ascii_alphanumeric() && !b"_.$".contains(it));
        (count > 0 && is_whole).then(|| &rest[..count + 2])
    })
}

/// The length of the type at the front.
fn type_length(text: &str) -> Result<usize> {
    let mut depth = 0usize;
    for (at, it) in text.bytes().enumerate() {
        match it {
            b'[' | b'{' | b'<' | b'(' => depth += 1,
            b']' | b'}' | b'>' | b')' => {
                depth = depth.checked_sub(1).ok_or("unbalanced type")?;
                if depth == 0 {
                    return Ok(at + 1);
                }
            }
            b' ' if depth == 0 => return Ok(at),
            _ => {}
        }
    }
    Err("global without a value".into())
}

/// `define internal T @f1(i64 %a0) {` as `declare T @f1(i64)`.
fn declaration(name: &str, text: &str) -> Result<String> {
    if name.starts_with("@g") {
        let (_, rest) = text.split_once(" = internal ").ok_or("unexpected global")?;
        let (storage, value) = rest.split_once(' ').ok_or("unexpected global")?;
        let ty = &value[..type_length(value)?];
        return Ok(format!("{name} = external {storage} {ty}\n"));
    }
    let header = text.lines().next().unwrap_or_default();
    let header = header
        .strip_prefix("define internal ")
        .and_then(|it| it.strip_suffix(" {"))
        .ok_or("unexpected function header")?;
    let mut out = String::from("declare ");
    let mut rest = header;
    // Parameters are named `%a0`, and types `%s0`.
    while let Some(at) = rest.find(" %a") {
        out += &rest[..at];
        rest = rest[at + 3..].trim_start_matches(|it: char| it.is_ascii_digit());
    }
    Ok(out + rest + "\n")
}

pub(super) fn split(ir: &str, parts: usize) -> Result<Vec<String>> {
    let mut shared = String::new();
    let mut order = Vec::new();
    let mut all = BTreeMap::new();
    let mut entry = None;
    let mut rest = ir;
    while !rest.is_empty() {
        let is_function = rest.starts_with("define ");
        let length = if is_function {
            rest.find("\n}\n").ok_or("unfinished function")? + 3
        } else {
            rest.find('\n').map_or(rest.len(), |it| it + 1)
        };
        let (text, more) = rest.split_at(length);
        rest = more;
        let is_internal = text.starts_with("define internal ") || text.contains(" = internal ");
        if is_internal {
            let name = names(text).next().ok_or("unnamed definition")?;
            order.push(name);
            let earlier = all.insert(name, Definition { text, home: 0 });
            require!(earlier.is_none(), "repeated definition {name}");
        } else if is_function {
            require!(entry.replace(text).is_none(), "repeated entry");
        } else {
            shared += text;
        }
    }

    // Neighbours stay together, since they often call each other.
    let total: usize = all.values().map(|it| it.text.len()).sum();
    let mut before = 0;
    for name in &order {
        let it = all.get_mut(name).ok_or("lost definition")?;
        it.home = before * parts / total.max(1);
        before += it.text.len();
    }

    let mut out = Vec::new();
    for part in 0..parts {
        let mut text = shared.clone();
        let mut waiting = Vec::new();
        let mut done = BTreeSet::new();
        if part == 0 {
            let entry = entry.ok_or("no entry")?;
            text += entry;
            waiting.extend(names(entry));
        }
        for name in order.iter().filter(|it| all[*it].home == part) {
            let own = all[name].text;
            done.insert(*name);
            text += &own.replacen("internal ", "", 1);
            waiting.extend(names(own));
        }
        while let Some(name) = waiting.pop() {
            if !done.insert(name) {
                continue;
            }
            let it = all.get(name).ok_or_else(|| format!("no definition of {name}"))?;
            let is_copied = if name.starts_with("@g") {
                it.text.contains(" = internal constant ")
            } else {
                it.text.len() <= SMALL_FUNCTION
            };
            if is_copied {
                text += &it.text.replacen("internal ", "available_externally ", 1);
                waiting.extend(names(it.text));
            } else {
                text += &declaration(name, it.text)?;
            }
        }
        out.push(text);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LONG: &str = "  %x = add i64 1, 1\n";

    fn module() -> String {
        format!(
            "target triple = \"t\"\n%s0 = type {{ i64 }}\n@g1 = internal constant [2 x i8] [i8 1, i8 2]\n\
             @g2 = internal global {{ i64, ptr }} {{ i64 0, ptr @f3 }}\n\
             \ndefine internal i64 @f1(%s0 %a0, ptr %a1) {{\n{}  call i64 @f2(ptr @g1)\n  ret i64 0\n}}\n\
             \ndefine internal i64 @f2(ptr %a0) {{\n  %v = load ptr, ptr @g2\n  ret i64 0\n}}\n\
             \ndefine internal {{}} @f3() {{\n{}  call i64 @f1(%s0 zeroinitializer, ptr @g2)\n  ret {{}} {{}}\n}}\n\
             define i32 @entry() {{\n  call i64 @f1(%s0 zeroinitializer, ptr null)\n  ret i32 0\n}}\n",
            LONG.repeat(100),
            LONG.repeat(100),
        )
    }

    #[test]
    fn defines_everything_once() {
        let parts = split(&module(), 3).unwrap();
        for name in ["@f1(", "@f2(", "@f3("] {
            let count = |start: &str| {
                let lines = parts.iter().flat_map(|it| it.lines());
                lines.filter(|it| it.starts_with(start) && it.contains(name) && it.ends_with('{')).count()
            };
            assert_eq!(count("define ") - count("define available_externally "), 1, "{name}");
        }
        assert_eq!(parts.iter().filter(|it| it.contains("@entry")).count(), 1);
        assert!(parts.iter().all(|it| !it.contains("internal ")));
    }

    #[test]
    fn declares_with_the_same_types() {
        let text = module();
        let of = |name: &str| {
            let at = text.find(&format!(" {name}(")).unwrap();
            let start = text[..at].rfind('\n').unwrap() + 1;
            declaration(name, &text[start..]).unwrap()
        };
        assert_eq!(of("@f1"), "declare i64 @f1(%s0, ptr)\n");
        assert_eq!(of("@f3"), "declare {} @f3()\n");
        let global = "@g2 = internal global { i64, ptr } { i64 0, ptr @f3 }\n";
        assert_eq!(declaration("@g2", global).unwrap(), "@g2 = external global { i64, ptr }\n");
    }

    #[test]
    fn finds_whole_names_only() {
        let found: Vec<_> = names("@f12(ptr @g3, @frexp @f @g4x @f5_a @f6").collect();
        assert_eq!(found, ["@f12", "@g3", "@f6"]);
    }
}
