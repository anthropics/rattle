//! Turns the MIR of a whole program into LLVM IR for Windows on ARM64.
//!
//! `mir-native CRATE OUTPUT_FOLDER MODULES FILE..` reads the units that `rattle-build` wrote for
//! `CRATE` and all that it depends on. It writes `data.ll`, which has the tables and the statics,
//! and up to `MODULES` files that share the functions, so that clang can work on them at once.
use std::collections::BTreeSet;
use std::fmt::Write;
use std::process::ExitCode;
use std::{env, fs};

mod body;
mod mir;
mod program;
mod types;

use mir::{Id, Result, Units};
use program::{Program, Symbol};

/// As `ItemId::root` and `ItemId::child` in `compiler/base`, which hash the path with FNV-1a.
fn path_id(names: &[&str]) -> Id {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for name in names {
        for byte in name.bytes().chain([0xff]) {
            hash = (hash ^ byte as u64).wrapping_mul(0x100_0000_01b3);
        }
    }
    hash
}

const HEAD: &str = "target triple = \"aarch64-w64-windows-gnu\"\n\
    declare void @rattle_abort(i32) noreturn cold\n\
    declare void @rattle_unsupported(ptr) noreturn cold\n\
    declare ptr @rattle_map_pages(i64)\n\
    declare void @rattle_unmap_pages(ptr, i64)\n\
    declare ptr @rattle_remap_pages(ptr, i64, i64)\n\
    declare zeroext i1 @rattle_spawn(ptr, ptr, i64)\n\
    declare void @rattle_wait(ptr, i32, i32, i64)\n\
    declare void @rattle_wake(ptr, i32)\n\
    declare i32 @memcmp(ptr, ptr, i64)\n\
    attributes #0 = { nounwind uwtable }\n\
    !0 = !{}\n";

/// Every intrinsic and system call that the text names has to be declared, and its use says how.
fn declare_called(text: &str, out: &mut String) {
    let mut seen = BTreeSet::new();
    for line in text.lines() {
        let Some(call) = line.find("call ") else { continue };
        let rest = &line[call + 5..];
        let Some(at) = rest.find(['@', '%']) else { continue };
        let name = &rest[at..];
        let is_import = line.ends_with("; import");
        if !is_import && !name.starts_with("@llvm.") && !name.starts_with("@rattle_sys_") {
            continue;
        }
        let Some(open) = name.find('(') else { continue };
        let name = &name[..open];
        if !seen.insert(name.to_string()) {
            continue;
        }
        let result = rest[..at].trim();
        // An operand is its type and one word. A type can hold spaces, but no intrinsic here has one.
        let operands = &rest[at + open + 1..rest.rfind(')').unwrap_or(rest.len())];
        let mut types = Vec::new();
        let mut depth = 0;
        for part in operands.split(|it| {
            depth += matches!(it, '(') as i32 - matches!(it, ')') as i32;
            it == ',' && depth == 0
        }) {
            let ty = part.trim().split(' ').next().unwrap_or("");
            // These have to be constants.
            let is_flag = ty == "i1" && name.starts_with("@llvm.")
                || name == "@llvm.aarch64.hint";
            types.push(if is_flag { format!("{ty} immarg") } else { ty.to_string() });
        }
        let from = if is_import { "dllimport " } else { "" };
        writeln!(out, "declare {from}{result} {name}({})", types.join(", ")).unwrap();
    }
}

fn run() -> Result<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [name, folder, modules, files @ ..] = &args[..] else {
        return Err("usage: mir-native CRATE OUTPUT_FOLDER MODULES FILE..".into());
    };
    let modules: usize = modules.parse().map_err(|_| "MODULES is not a number")?;
    let mut contents = Vec::new();
    for file in files {
        contents.push(fs::read(file).map_err(|error| format!("{file}: {error}"))?);
    }
    let mut units = Units::default();
    for (file, bytes) in files.iter().zip(&contents) {
        units.add_file(bytes).map_err(|error| format!("{file}: {error}"))?;
    }
    println!("{} functions, {} declarations", units.functions.len(), units.declarations.len());

    let mut program = Program::new(units);
    let main = path_id(&[name, "main"]);
    if !program.has_function(main) {
        return Err(format!("`{name}` has no `main`"));
    }
    let main = program.run(main)?;

    let write = |file: &str, text: &str| {
        fs::write(format!("{folder}/{file}"), text).map_err(|error| format!("{file}: {error}"))
    };
    let mut data = program.data_module();
    data.insert_str(0, HEAD);
    let head = &program.instances[main].head;
    let (class, symbol) = (
        if head.starts_with("dso_local i8 ") { "i8" } else { "void" },
        &program.instances[main].symbol,
    );
    writeln!(data, "define i32 @rattle_main() #0 {{").unwrap();
    if class == "i8" {
        writeln!(data, "  %status = call i8 {symbol}()\n  %wide = zext i8 %status to i32").unwrap();
        writeln!(data, "  ret i32 %wide\n}}").unwrap();
    } else {
        writeln!(data, "  call void {symbol}()\n  ret i32 0\n}}").unwrap();
    }
    write("data.ll", &data)?;

    let total: usize = program.instances.iter().map(|it| it.text.len()).sum();
    let share = (total / modules.max(1) + 1).max(1 << 16);
    let (mut start, mut count) = (0, 0);
    while start < program.instances.len() {
        // Neighbors were found one after the other, so they often call each other.
        let (mut end, mut size) = (start, 0);
        while end < program.instances.len() && size < share {
            size += program.instances[end].text.len();
            end += 1;
        }
        let (mut text, mut uses) = (String::with_capacity(size), BTreeSet::new());
        for it in &program.instances[start..end] {
            text.push_str(&it.globals);
            text.push_str(&it.text);
            uses.extend(&it.uses);
        }
        let mut module = String::from(HEAD);
        declare_called(&text, &mut module);
        for symbol in uses {
            if !matches!(symbol, Symbol::Function(it) if (start..end).contains(&it)) {
                module.push_str(&program.declaration_of(symbol));
            }
        }
        module.push_str(&text);
        write(&format!("code{count}.ll"), &module)?;
        (start, count) = (end, count + 1);
    }
    println!("{} instances in {count} modules, {} KB of LLVM IR", program.instances.len(), total / 1024);
    for (problem, count) in &program.problems {
        println!("unsupported, {count} times: {problem}");
    }
    Ok(())
}

fn main() -> ExitCode {
    // Types nest, and so do statements.
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap();
    match worker.join() {
        Ok(Ok(())) => ExitCode::SUCCESS,
        Ok(Err(error)) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
        Err(_) => ExitCode::from(101),
    }
}
