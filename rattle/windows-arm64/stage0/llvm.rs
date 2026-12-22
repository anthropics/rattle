//! Windows ARM64 stage 0. Input is the closed, prefix-encoded MIR subset
//! selected by LLVM.antt. No Rattle source or user identifiers reach LLVM.
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fmt, fs,
    process::ExitCode,
};

type Result<T> = std::result::Result<T, String>;
macro_rules! require {
    ($cond:expr, $($arg:tt)*) => { if !($cond) { return Err(format!($($arg)*)); } }
}
#[derive(Clone, Copy, Debug)]
struct Op<'a>(&'a str, usize, usize);

fn decode(input: &str) -> Result<Vec<Op<'_>>> {
    let list = input
        .trim()
        .strip_suffix(" ∷ []")
        .ok_or("missing end of selection")?;
    list.split(" ∷ ")
        .map(|s| {
            let (tag, args) = s
                .strip_prefix("(\"")
                .and_then(|v| v.strip_suffix(')'))
                .and_then(|v| v.split_once("\", "))
                .ok_or("invalid selection record")?;
            let (a, b) = args.split_once(", ").ok_or("missing arguments")?;
            require!(!tag.starts_with("bad_"), "unsupported MIR: {s}");
            Ok(Op(
                tag,
                a.parse().map_err(|_| format!("invalid argument in {s}"))?,
                b.parse().map_err(|_| format!("invalid argument in {s}"))?,
            ))
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq)]
enum Ty {
    Unit,
    Never,
    Bool,
    Int(usize, bool),
    Ptr,
    Named(usize),
    Array(usize, Box<Ty>),
}
use Ty::*;

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unit | Never => write!(f, "{{}}"),
            Bool => write!(f, "i1"),
            Int(w, _) => write!(f, "i{w}"),
            Ptr => write!(f, "ptr"),
            Named(n) => write!(f, "%s{n}"),
            Array(n, t) => write!(f, "[{n} x {t}]"),
        }
    }
}
impl Ty {
    fn width(&self) -> Result<usize> {
        match self {
            Int(w, _) => Ok(*w),
            Bool => Ok(1),
            _ => Err(format!("expected integer, found {self}")),
        }
    }
    fn signed(&self) -> bool {
        matches!(self, Int(_, true))
    }
    fn prefix(&self) -> &'static str {
        if self.signed() { "s" } else { "u" }
    }
    fn extension(&self) -> &'static str {
        if self.signed() { "sext" } else { "zext" }
    }
    fn check(&self, want: &Ty) -> Result<()> {
        require!(self == want, "expected {want:?}, found {self:?}");
        Ok(())
    }
}

enum Term {
    Type(Ty),
    Number(usize),
}
struct Reader<'a> {
    ops: &'a [Op<'a>],
    terms: Vec<Term>,
}
impl<'a> Reader<'a> {
    fn next(&mut self) -> Result<Op<'a>> {
        let (op, rest) = self.ops.split_first().ok_or("unexpected end of MIR")?;
        self.ops = rest;
        Ok(*op)
    }
    fn expect(&mut self, name: &str) -> Result<usize> {
        let Op(tag, n, _) = self.next()?;
        require!(tag == name, "expected {name}, found {tag}");
        Ok(n)
    }
    fn term(&self, i: usize) -> Result<Ty> {
        match self.terms.get(i) {
            Some(Term::Type(t)) => Ok(t.clone()),
            _ => Err(format!("invalid type term {i}")),
        }
    }
    fn ty(&mut self) -> Result<Ty> {
        let Op(tag, n, m) = self.next()?;
        Ok(match tag {
            "unit" => Unit,
            "never" => Never,
            "bool" => Bool,
            "ptr" => Ptr,
            "uint" | "sint" if matches!(n, 8 | 16 | 32 | 64) => Int(n, tag == "sint"),
            "named" => Named(n),
            "term" => self.term(n)?,
            "array" => Array(n, Box::new(self.ty()?)),
            "array_term" => {
                let Some(Term::Number(len)) = self.terms.get(m) else {
                    return Err("invalid array length term".into());
                };
                Array(*len, Box::new(self.term(n)?))
            }
            _ => return Err(format!("invalid MIR type {tag}")),
        })
    }
    fn generics(&mut self) -> Result<()> {
        let Op("terms", count, 0) = self.next()? else {
            return Err("expected monomorphic MIR".into());
        };
        for _ in 0..count {
            let item = if let Some(&Op("number", n, _)) = self.ops.first() {
                self.next()?;
                Term::Number(n)
            } else {
                Term::Type(self.ty()?)
            };
            self.terms.push(item);
        }
        Ok(())
    }
    fn types(&mut self, n: usize) -> Result<Vec<Ty>> {
        (0..n).map(|_| self.ty()).collect()
    }
}

struct Signature {
    params: usize,
    locals: Vec<Ty>,
    result: Ty,
}
#[derive(Default)]
struct Module {
    structs: BTreeMap<usize, Vec<Ty>>,
    signatures: BTreeMap<usize, Signature>,
    intrinsics: BTreeSet<String>,
    imports: BTreeMap<usize, &'static str>,
}

impl Module {
    // Match stage0/std/lib.rt and runtime.c. The host ABI uses only pointers,
    // unsigned 32-bit counts and 64-bit sizes. Never use a source symbol here.
    fn import(&mut self, id: usize, slot: usize) -> Result<()> {
        let count = Int(32, false);
        let (symbol, locals, result) = match slot {
            0 => ("rt_allocate", vec![Int(64, false)], Ptr),
            1 => ("rt_release", vec![Ptr], count),
            2 => ("rt_read", vec![Ptr, count.clone()], count),
            3 => ("rt_write", vec![Ptr, count.clone()], count),
            _ => return Err(format!("invalid runtime slot {slot}")),
        };
        require!(
            !self.imports.values().any(|name| *name == symbol),
            "duplicate runtime slot {slot}"
        );
        let args = locals
            .iter()
            .map(Ty::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        self.intrinsics
            .insert(format!("declare {result} @{symbol}({args})\n"));
        let sig = Signature {
            params: locals.len(),
            locals,
            result,
        };
        require!(
            self.signatures.insert(id, sig).is_none(),
            "duplicate import {id}"
        );
        self.imports.insert(id, symbol);
        Ok(())
    }
}

fn lower(input: &str) -> Result<String> {
    let ops = decode(input)?;
    let Some((&Op("entry", main, 0), defs)) = ops.split_first() else {
        return Err("missing entry".into());
    };
    let mut module = Module::default();
    let mut bodies = vec![];
    let mut rest = defs;
    while let Some((&Op("runtime", id, slot), tail)) = rest.split_first() {
        module.import(id, slot)?;
        rest = tail;
    }
    // Collect all signatures first, including callees defined after callers.
    while let Some((&Op(kind, id, n), tail)) = rest.split_first() {
        let end = tail
            .iter()
            .position(|op| matches!(op.0, "fn" | "struct"))
            .unwrap_or(tail.len());
        let mut r = Reader {
            ops: &tail[..end],
            terms: vec![],
        };
        rest = &tail[end..];
        r.generics()?;
        match kind {
            "fn" => {
                let result = r.ty()?;
                let count = r.expect("locals")?;
                require!(count >= n, "missing parameter locals");
                let sig = Signature {
                    params: n,
                    locals: r.types(count)?,
                    result,
                };
                require!(
                    module.signatures.insert(id, sig).is_none(),
                    "duplicate function {id}"
                );
                bodies.push((id, r));
            }
            "struct" => {
                let fields = r.types(n)?;
                require!(
                    r.ops.is_empty() && module.structs.insert(id, fields).is_none(),
                    "invalid struct {id}"
                );
            }
            _ => return Err(format!("unexpected definition {kind}")),
        }
    }
    let entry = module.signatures.get(&main).ok_or("unknown main")?;
    require!(
        entry.params == 0 && entry.result == Int(8, false),
        "expected fn main() -> u8"
    );
    let mut ir = String::from(
        "target triple = \"aarch64-w64-windows-gnu\"\n\
        declare dllimport void @ExitProcess(i32) noreturn\n",
    );
    for (id, fields) in &module.structs {
        let types = fields
            .iter()
            .map(Ty::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        ir += &format!("%s{id} = type {{ {types} }}\n");
    }
    for (id, r) in bodies {
        ir += &Function::emit(&mut module, id, r).map_err(|e| format!("function {id}: {e}"))?;
    }
    for decl in module.intrinsics {
        ir += &decl;
    }
    ir += &format!(
        "define i32 @entry() {{\n  %r = call i8 @f{main}()\n  %code = zext i8 %r to i32\n  ret i32 %code\n}}\n"
    );
    Ok(ir)
}

struct Value(Ty, String);
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.0, self.1)
    }
}

struct Function<'m, 'a> {
    module: &'m mut Module,
    id: usize,
    r: Reader<'a>,
    entry: String,
    code: String,
    targets: Vec<String>,
    counter: usize,
}
impl<'m, 'a> Function<'m, 'a> {
    fn emit(module: &'m mut Module, id: usize, r: Reader<'a>) -> Result<String> {
        let sig = &module.signatures[&id];
        let args = (0..sig.params)
            .map(|i| format!("{} %a{i}", sig.locals[i]))
            .collect::<Vec<_>>()
            .join(", ");
        let mut entry = format!("\ndefine internal {} @f{id}({args}) {{\n", sig.result);
        for (i, t) in sig.locals.iter().enumerate() {
            entry += &format!("  %l{i} = alloca {t}\n");
            if i < sig.params {
                entry += &format!("  store {t} %a{i}, ptr %l{i}\n");
            }
        }
        let mut f = Self {
            module,
            id,
            r,
            entry,
            code: String::new(),
            targets: vec![],
            counter: 0,
        };
        f.body()?;
        require!(f.r.ops.is_empty(), "extra statements");
        f.entry += &f.code;
        f.entry +=
            "  br label %fault\nfault:\n  call void @ExitProcess(i32 256)\n  unreachable\n}\n";
        Ok(f.entry)
    }
    fn fresh(&mut self) -> String {
        self.counter += 1;
        format!("v{}", self.counter)
    }
    fn temp(&mut self, inst: String) -> String {
        let v = format!("%{}", self.fresh());
        self.code += &format!("  {v} = {inst}\n");
        v
    }
    fn jump(&mut self, target: &str) {
        self.code += &format!("  br label %{target}\n");
    }
    fn label(&mut self, label: &str) {
        self.code += &format!("{label}:\n");
    }
    fn branch(&mut self, c: &str, yes: &str, no: &str) {
        self.code += &format!("  br i1 {c}, label %{yes}, label %{no}\n");
    }
    fn fault_if(&mut self, c: String) {
        let next = self.fresh();
        self.branch(&c, "fault", &next);
        self.label(&next);
    }
    fn local(&self, i: usize) -> Result<Ty> {
        self.module.signatures[&self.id]
            .locals
            .get(i)
            .cloned()
            .ok_or_else(|| format!("unknown local {i}"))
    }
    fn save(&mut self, i: usize, x: Value) -> Result<()> {
        x.0.check(&self.local(i)?)?;
        self.code += &format!("  store {x}, ptr %l{i}\n");
        Ok(())
    }
    fn operand(&mut self) -> Result<Value> {
        match self.r.next()? {
            Op("copy", i, _) => {
                let t = self.local(i)?;
                let v = self.temp(format!("load {t}, ptr %l{i}"));
                Ok(Value(t, v))
            }
            Op("constant", bits, _) => {
                let t = self.r.ty()?;
                let value = match t {
                    Unit | Ptr if bits == 0 => "zeroinitializer".into(),
                    Int(..) | Bool if (bits as u128) < (1u128 << t.width()?) => bits.to_string(),
                    _ => return Err(format!("invalid constant {t} {bits}")),
                };
                Ok(Value(t, value))
            }
            op => Err(format!("expected operand, got {op:?}")),
        }
    }
    fn field(&self, t: &Ty, i: usize) -> Result<Ty> {
        match t {
            Named(id) => self
                .module
                .structs
                .get(id)
                .and_then(|v| v.get(i))
                .cloned()
                .ok_or_else(|| format!("unknown field {i} of {t}")),
            Array(n, elem) if i < *n => Ok(*elem.clone()),
            _ => Err(format!("invalid index {i} into {t}")),
        }
    }
    // A place carries its pointee type, even though LLVM pointers are opaque.
    fn place(&mut self) -> Result<(Ty, String)> {
        let Op(tag, i, _) = self.r.next()?;
        match tag {
            "deref" => {
                let t = self.r.ty()?;
                let p = self.operand()?;
                p.0.check(&Ptr)?;
                let null = self.temp(format!("icmp eq {p}, null"));
                self.fault_if(null);
                Ok((t, p.1))
            }
            "field" => {
                let (t, p) = self.place()?;
                let field = self.field(&t, i)?;
                let ptr = self.temp(format!("getelementptr {t}, ptr {p}, i32 0, i32 {i}"));
                Ok((field, ptr))
            }
            "element" => {
                let (t, p) = self.place()?;
                let Array(len, elem) = &t else {
                    return Err("expected array".into());
                };
                let index = self.operand()?;
                index.0.check(&Int(64, false))?;
                let bad = self.temp(format!("icmp uge {index}, {len}"));
                self.fault_if(bad);
                let ptr = self.temp(format!("getelementptr {t}, ptr {p}, i32 0, {index}"));
                Ok((*elem.clone(), ptr))
            }
            "further" => {
                let (t, p) = self.place()?;
                let count = self.operand()?;
                require!(matches!(count.0, Int(64, _)), "invalid pointer offset");
                let ptr = self.temp(format!("getelementptr {t}, ptr {p}, {count}"));
                Ok((t, ptr))
            }
            _ => Err(format!("unsupported place {tag}")),
        }
    }
    fn resize(&mut self, x: &Value, to: &Ty) -> Result<String> {
        let op = match x.0.width()?.cmp(&to.width()?) {
            std::cmp::Ordering::Equal => return Ok(x.1.clone()),
            std::cmp::Ordering::Less => x.0.extension(),
            std::cmp::Ordering::Greater => "trunc",
        };
        Ok(self.temp(format!("{op} {x} to {to}")))
    }
    fn cast(&mut self, x: Value, to: Ty, strict: bool) -> Result<Value> {
        require!(matches!(to, Int(..)), "expected integer cast target");
        let v = self.resize(&x, &to)?;
        let result = Value(to, v);
        if strict {
            // Compare mathematical values, including signedness changes.
            let wide = Int(128, true);
            let before = self.resize(&x, &wide)?;
            let after = self.resize(&result, &wide)?;
            let changed = self.temp(format!("icmp ne i128 {before}, {after}"));
            self.fault_if(changed);
        }
        Ok(result)
    }
    fn checked(&mut self, op: &str, t: &Ty, a: &str, b: &str) -> String {
        let name = format!("@llvm.{}{op}.with.overflow.{t}", t.prefix());
        let pair = format!("{{ {t}, i1 }}");
        self.module
            .intrinsics
            .insert(format!("declare {pair} {name}({t}, {t})\n"));
        let v = self.temp(format!("call {pair} {name}({t} {a}, {t} {b})"));
        let overflow = self.temp(format!("extractvalue {pair} {v}, 1"));
        self.fault_if(overflow);
        self.temp(format!("extractvalue {pair} {v}, 0"))
    }
    fn binary(&mut self, op: &str, strict: bool, x: Value, y: Value) -> Result<Value> {
        let t = &x.0;
        if matches!(op, "shl" | "shr") {
            let width = t.width()?;
            if strict {
                let invalid = self.temp(format!("icmp uge {y}, {width}"));
                self.fault_if(invalid);
            }
            let mut amount = self.resize(&y, t)?;
            if !strict {
                amount = self.temp(format!("and {t} {amount}, {}", width - 1));
            }
            let shift = if op == "shl" {
                "shl"
            } else if t.signed() {
                "ashr"
            } else {
                "lshr"
            };
            return Ok(Value(
                t.clone(),
                self.temp(format!("{shift} {x}, {amount}")),
            ));
        }
        y.0.check(t)?;
        let b = &y.1;
        if matches!(op, "eq" | "ne" | "lt" | "le" | "gt" | "ge") {
            require!(
                matches!(t, Int(..) | Bool | Ptr),
                "invalid comparison of {t}"
            );
            let prefix = if matches!(op, "eq" | "ne") {
                ""
            } else {
                t.prefix()
            };
            return Ok(Value(
                Bool,
                self.temp(format!("icmp {prefix}{op} {x}, {b}")),
            ));
        }
        let width = t.width()?;
        let v = match op {
            "add" | "sub" | "mul" if strict => self.checked(op, t, &x.1, b),
            "add" | "sub" | "mul" | "and" | "or" | "xor" => self.temp(format!("{op} {x}, {b}")),
            "div" | "rem" => {
                let zero = self.temp(format!("icmp eq {y}, 0"));
                self.fault_if(zero);
                if t.signed() {
                    let min = self.temp(format!("icmp eq {x}, {}", 1u64 << (width - 1)));
                    let minus_one = self.temp(format!("icmp eq {y}, -1"));
                    let overflow = self.temp(format!("and i1 {min}, {minus_one}"));
                    self.fault_if(overflow);
                }
                self.temp(format!("{}{op} {x}, {b}", t.prefix()))
            }
            _ => return Err(format!("invalid operator {op}")),
        };
        Ok(Value(t.clone(), v))
    }
    fn value(&mut self) -> Result<Value> {
        if matches!(self.r.ops.first(), Some(Op("constant" | "copy", ..))) {
            return self.operand();
        }
        let Op(op, n, _) = self.r.next()?;
        match op {
            "addr" | "with_addr" => {
                let base = self.operand()?;
                base.0.check(&Ptr)?;
                let addr = self.temp(format!("ptrtoint {base} to i64"));
                if op == "addr" {
                    return Ok(Value(Int(64, false), addr));
                }
                let target = self.operand()?;
                target.0.check(&Int(64, false))?;
                // Keep the result based on the original allocation. A wrapping
                // address offset is permitted, so don't assert inbounds.
                let offset = self.temp(format!("sub {target}, {addr}"));
                Ok(Value(
                    Ptr,
                    self.temp(format!("getelementptr i8, {base}, i64 {offset}")),
                ))
            }
            "load" | "address" => {
                let (t, p) = self.place()?;
                if op == "address" {
                    return Ok(Value(Ptr, p));
                }
                let v = self.temp(format!("load {t}, ptr {p}, align 1"));
                Ok(Value(t, v))
            }
            "size" | "align" => {
                let t = self.r.ty()?;
                let gep = if op == "size" {
                    format!("{t}, ptr null, i32 1")
                } else {
                    format!("{{ i8, {t} }}, ptr null, i32 0, i32 1")
                };
                Ok(Value(
                    Int(64, false),
                    format!("ptrtoint (ptr getelementptr ({gep}) to i64)"),
                ))
            }
            "construct" => {
                let t = self.r.ty()?;
                let count = match &t {
                    Named(id) => self.module.structs.get(id).ok_or("missing struct")?.len(),
                    Array(len, _) => *len,
                    _ => return Err("invalid aggregate".into()),
                };
                require!(n == count, "incorrect field count for {t}");
                let mut agg = String::from("zeroinitializer");
                for i in 0..n {
                    let x = self.operand()?;
                    x.0.check(&self.field(&t, i)?)?;
                    agg = self.temp(format!("insertvalue {t} {agg}, {x}, {i}"));
                }
                Ok(Value(t, agg))
            }
            "extract" => {
                let x = self.operand()?;
                let t = self.field(&x.0, n)?;
                Ok(Value(t, self.temp(format!("extractvalue {x}, {n}"))))
            }
            "cast" => {
                let from = self.r.ty()?;
                let to = self.r.ty()?;
                let x = self.operand()?;
                x.0.check(&from)?;
                self.cast(x, to, n == 0)
            }
            _ => {
                let t = self.r.ty()?;
                let x = self.operand()?;
                x.0.check(&t)?;
                match op {
                    "not" => Ok(Value(t, self.temp(format!("xor {x}, -1")))),
                    "neg" => Ok(Value(t.clone(), self.checked("sub", &t, "0", &x.1))),
                    _ => {
                        let y = self.operand()?;
                        self.binary(op, n == 0, x, y)
                    }
                }
            }
        }
    }

    fn call(&mut self, callee: usize) -> Result<Value> {
        let n = self.r.expect("args")?;
        let sig = self
            .module
            .signatures
            .get(&callee)
            .ok_or("unknown function")?;
        require!(sig.params == n, "argument count for function {callee}");
        let result = sig.result.clone();
        let mut args = vec![];
        for i in 0..n {
            let v = self.operand()?;
            v.0.check(&self.module.signatures[&callee].locals[i])?;
            args.push(v.to_string());
        }
        let symbol = self
            .module
            .imports
            .get(&callee)
            .map_or_else(|| format!("f{callee}"), |name| name.to_string());
        let call = self.temp(format!("call {result} @{symbol}({})", args.join(", ")));
        Ok(Value(result, call))
    }
    fn body(&mut self) -> Result<()> {
        loop {
            let Op(tag, n, m) = self.r.next()?;
            match tag {
                "end" => return Ok(()),
                "assign" => {
                    let v = self.value()?;
                    self.save(n, v)?;
                }
                "store" => {
                    let (t, p) = self.place()?;
                    let x = self.operand()?;
                    x.0.check(&t)?;
                    self.code += &format!("  store {x}, ptr {p}, align 1\n");
                }
                "storage" => {
                    // Reserve each lexical slot once, even inside a loop.
                    let t = self.r.ty()?;
                    let slot = format!("%{}", self.fresh());
                    self.entry += &format!("  {slot} = alloca {t}\n");
                    self.save(n, Value(Ptr, slot))?;
                    self.body()?;
                }
                "call" => {
                    let v = self.call(m)?;
                    self.save(n, v)?;
                }
                "if" => {
                    let c = self.operand()?;
                    c.0.check(&Bool)?;
                    let (yes, no, merge) = (self.fresh(), self.fresh(), self.fresh());
                    self.branch(&c.1, &yes, &no);
                    for arm in [yes, no] {
                        self.label(&arm);
                        self.body()?;
                        self.jump(&merge);
                    }
                    self.label(&merge);
                }
                "block" | "loop" => {
                    let target = self.fresh();
                    if tag == "loop" {
                        self.jump(&target);
                        self.label(&target);
                    }
                    self.targets.push(target.clone());
                    self.body()?;
                    self.targets.pop();
                    self.jump(&target);
                    let next = if tag == "loop" { self.fresh() } else { target };
                    self.label(&next);
                }
                "exit" | "return" | "trap" => {
                    match tag {
                        "exit" => {
                            let target = self
                                .targets
                                .iter()
                                .rev()
                                .nth(n)
                                .ok_or("invalid exit depth")?
                                .clone();
                            self.jump(&target);
                        }
                        "return" => {
                            let x = self.operand()?;
                            x.0.check(&self.module.signatures[&self.id].result)?;
                            self.code += &format!("  ret {x}\n");
                        }
                        _ => self.jump("fault"),
                    }
                    // MIR can contain dead statements after a terminator.
                    let dead = self.fresh();
                    self.label(&dead);
                }
                _ => return Err(format!("unknown statement {tag}")),
            }
        }
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().collect();
    require!(args.len() == 3, "usage: mir-llvm selection.txt program.ll");
    let input = fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
    fs::write(&args[2], lower(&input)?).map_err(|e| e.to_string())
}
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("mir-llvm: {e}");
            ExitCode::FAILURE
        }
    }
}
