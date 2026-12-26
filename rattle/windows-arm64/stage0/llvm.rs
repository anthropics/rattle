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
mod instances;
mod split;
mod statics;

#[derive(Clone, Copy, Debug)]
struct Op<'a>(&'a str, usize, usize);

fn decode(input: &str) -> Result<(Vec<Op<'_>>, Vec<String>)> {
    let list = input
        .trim()
        .strip_suffix(" ∷ []")
        .ok_or("missing end of selection")?;
    // Nested closure and method IDs are arbitrary naturals. Give every
    // declaration and reference a compact ID without truncating its digits.
    let mut ids = BTreeMap::new();
    let mut id = |digits| {
        let next = ids.len();
        *ids.entry(digits).or_insert(next)
    };
    let ops = list
        .split(" ∷ ")
        .map(|s| {
            let (tag, args) = s
                .strip_prefix("(\"")
                .and_then(|v| v.strip_suffix(')'))
                .and_then(|v| v.split_once("\", "))
                .ok_or("invalid selection record")?;
            let (a, b) = args.split_once(", ").ok_or("missing arguments")?;
            require!(!tag.starts_with("bad_"), "unsupported MIR: {s}");
            let number = |x: &str| x.parse().map_err(|_| format!("invalid argument in {s}"));
            require!(
                [a, b]
                    .iter()
                    .all(|x| !x.is_empty() && x.bytes().all(|d| d.is_ascii_digit())),
                "invalid MIR arguments"
            );
            // Constants and switch keys use both words of the decoded op.
            // Keep ordinary indices as usize so a large ID can never alias one.
            if matches!(tag, "constant" | "key") {
                require!(b == "0", "invalid literal record");
                let bits = a
                    .parse::<u128>()
                    .map_err(|_| format!("invalid literal {s}"))?;
                return Ok(Op(tag, bits as usize, (bits >> 64) as usize));
            }
            let first = match tag {
                "entry" | "runtime" | "fn" | "struct" | "static" | "impl" | "named" | "apply"
                | "witness" | "static_pointer" | "slot" | "target" => id(a),
                _ => number(a)?,
            };
            let second = match tag {
                "call" | "fn_addr" | "impl" => id(b),
                _ => number(b)?,
            };
            Ok(Op(tag, first, second))
        })
        .collect::<Result<_>>()?;
    let mut names = vec![String::new(); ids.len()];
    for (digits, index) in ids {
        names[index] = digits.to_owned();
    }
    Ok((ops, names))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ty {
    Unit,
    Never,
    Bool,
    F32,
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
            F32 => write!(f, "float"),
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Type(Ty),
    Number(usize),
    Witness(usize),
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
            "f32" => F32,
            "ptr" => Ptr,
            "uint" | "sint" if matches!(n, 8 | 16 | 32 | 64 | 128) => Int(n, tag == "sint"),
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
    mir_ids: Vec<String>,
    pending_functions: BTreeSet<usize>,
    structs: BTreeMap<usize, Vec<Vec<Ty>>>,
    instances: instances::Instances,
    statics: BTreeMap<usize, Ty>,
    globals: String,
    signatures: BTreeMap<usize, Signature>,
    intrinsics: BTreeSet<String>,
    imports: BTreeMap<usize, &'static str>,
}

impl Module {
    // Match stage0/std/lib.rt and runtime.c. The host ABI uses only pointers,
    // 32-bit counts and 64-bit sizes and offsets. Never use a source symbol here.
    fn import(&mut self, id: usize, slot: usize) -> Result<()> {
        let count = Int(32, false);
        let size = Int(64, false);
        let (symbol, locals, result) = match slot {
            0 => ("rt_allocate", vec![Int(64, false)], Ptr),
            1 => ("rt_release", vec![Ptr], count),
            2 => ("rt_read", vec![Ptr, count.clone()], count),
            3 => ("rt_write", vec![Ptr, count.clone()], count),
            4 => ("rt_decimal_arg", vec![count.clone()], count),
            5 => ("rt_arguments", vec![Ptr, count.clone()], count),
            6 => ("rt_file_open", vec![Ptr, size, count.clone(), Ptr], count),
            7 => ("rt_file_read", vec![size.clone(), Ptr, size, Ptr], count),
            8 => ("rt_file_write_all", vec![size.clone(), Ptr, size], count),
            9 => ("rt_file_close", vec![size], count),
            10 => ("rt_validate_utf8", vec![Ptr, size], count),
            11 => ("rt_file_metadata", vec![size, Ptr, Ptr], count),
            12 => (
                "rt_file_seek",
                vec![size, count.clone(), Int(64, true), Ptr],
                count,
            ),
            13 => (
                "rt_file_read_exact_at",
                vec![size.clone(), Ptr, size.clone(), size],
                count,
            ),
            14 => ("rt_file_rename", vec![Ptr, size.clone(), Ptr, size], count),
            15 => ("rt_file_remove", vec![Ptr, size], count),
            16 => ("rt_stderr_write", vec![Ptr, size], count),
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
    let (ops, mir_ids) = decode(input)?;
    let id_count = mir_ids.len();
    let Some((&Op("entry", main, status), defs)) = ops.split_first() else {
        return Err("missing entry".into());
    };
    let mut module = Module {
        mir_ids,
        ..Module::default()
    };
    let mut rest = defs;
    while let Some((&Op("runtime", id, slot), tail)) = rest.split_first() {
        module.import(id, slot)?;
        rest = tail;
    }
    let bodies = instances::collect(rest, &mut module, id_count)?;
    let entry = module.signatures.get(&main).ok_or("unknown main")?;
    require!(entry.params == 0, "main has parameters");
    let invocation = match (status, &entry.result) {
        (0, Int(8, false)) => format!("%r = call i8 @f{main}()"),
        (1, Named(id)) if module.structs.get(id) == Some(&vec![vec![Int(8, false)]]) => {
            format!("%s = call %s{id} @f{main}()\n  %r = extractvalue %s{id} %s, 0")
        }
        _ => return Err("unsupported main result".into()),
    };
    let mut ir = String::from(
        "target triple = \"aarch64-w64-windows-gnu\"\n\
        declare dllimport void @ExitProcess(i32) noreturn\n",
    );
    for (id, variants) in &module.structs {
        // Private tagged representation. All fields are zero-initialized
        // before filling the selected payload, including inactive fields.
        let mut fields = Vec::new();
        if variants.len() > 1 {
            fields.push("i32".to_owned());
        }
        fields.extend(variants.iter().flatten().map(Ty::to_string));
        ir += &format!("%s{id} = type {{ {} }}\n", fields.join(", "));
    }
    ir += &module.globals;
    // Calls and function address expressions enqueue their targets. Remove
    // each body before traversing it so recursive calls cannot re-emit it.
    let mut bodies: BTreeMap<_, _> = bodies.into_iter().collect();
    module.pending_functions.insert(main);
    while let Some(id) = module.pending_functions.pop_first() {
        if let Some(r) = bodies.remove(&id) {
            ir += &Function::emit(&mut module, id, r).map_err(|e| {
                let source = module.instances.source(id);
                format!("function {id} from MIR {}: {e}", module.mir_ids[source])
            })?;
        }
    }
    for decl in module.intrinsics {
        ir += &decl;
    }
    ir += &format!(
        "define i32 @entry() {{\n  {invocation}\n  %code = zext i8 %r to i32\n  ret i32 %code\n}}\n"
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
            Op("constant", lo, hi) => {
                let t = self.r.ty()?;
                statics::scalar(t, lo, hi)
            }
            op => Err(format!("expected operand, got {op:?}")),
        }
    }
    // Field count, first LLVM field and whether the aggregate has a tag.
    fn layout(&self, t: &Ty, variant: usize) -> Result<(usize, usize, bool)> {
        match t {
            Named(id) => {
                let variants = self
                    .module
                    .structs
                    .get(id)
                    .ok_or_else(|| format!("unknown aggregate {t}"))?;
                let fields = variants.get(variant).ok_or("invalid variant")?;
                let tagged = variants.len() > 1;
                let start =
                    usize::from(tagged) + variants[..variant].iter().map(Vec::len).sum::<usize>();
                Ok((fields.len(), start, tagged))
            }
            Array(n, _) if variant == 0 => Ok((*n, 0, false)),
            _ => Err(format!("invalid aggregate {t}")),
        }
    }
    fn field(&self, t: &Ty, variant: usize, i: usize) -> Result<(Ty, usize)> {
        let (count, start, _) = self.layout(t, variant)?;
        require!(i < count, "invalid field {variant}.{i} of {t}");
        let ty = match t {
            Named(id) => self.module.structs[id][variant][i].clone(),
            Array(_, elem) => *elem.clone(),
            _ => return Err("invalid field type".into()),
        };
        Ok((ty, start + i))
    }
    // A place carries its pointee type, even though LLVM pointers are opaque.
    fn place(&mut self) -> Result<(Ty, String)> {
        let Op(tag, i, variant) = self.r.next()?;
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
                let (field, i) = self.field(&t, variant, i)?;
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
        if x.0 == Int(32, true) && to == F32 && strict {
            // The reference strict cast bounds the magnitude even for larger
            // integers that happen to be exactly representable in binary32.
            let low = self.temp(format!("icmp slt {x}, -16777216"));
            let high = self.temp(format!("icmp sgt {x}, 16777216"));
            let outside = self.temp(format!("or i1 {low}, {high}"));
            self.fault_if(outside);
            return Ok(Value(F32, self.temp(format!("sitofp {x} to float"))));
        }
        require!(matches!(to, Int(..)), "expected integer cast target");
        let v = self.resize(&x, &to)?;
        let result = Value(to, v);
        if strict {
            // Compare mathematical values, including signedness changes.
            let width = if x.0.width()? == 128 || result.0.width()? == 128 {
                129
            } else {
                128
            };
            let wide = Int(width, true);
            let before = self.resize(&x, &wide)?;
            let after = self.resize(&result, &wide)?;
            let changed = self.temp(format!("icmp ne {wide} {before}, {after}"));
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
                    let min = self.temp(format!("icmp eq {x}, {}", 1u128 << (width - 1)));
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
    // MIR atomic operations require naturally aligned storage. CAS returns
    // the observed word, including on failure, and must never fail spuriously.
    fn atomic(&mut self, op: &str, order: usize) -> Result<Value> {
        let (load, store, success) = match order {
            0 => ("acquire", "release", "acq_rel"),
            1 => ("seq_cst", "seq_cst", "seq_cst"),
            _ => return Err(format!("invalid atomic ordering {order}")),
        };
        let t = self.r.ty()?;
        let Int(bits, _) = t else {
            return Err(format!("unsupported atomic type {t}"));
        };
        require!(bits <= 64, "unsupported atomic type {t}");
        let align = bits / 8;
        let p = self.operand()?;
        p.0.check(&Ptr)?;
        let null = self.temp(format!("icmp eq {p}, null"));
        self.fault_if(null);
        if align > 1 {
            let addr = self.temp(format!("ptrtoint {p} to i64"));
            let low = self.temp(format!("and i64 {addr}, {}", align - 1));
            let misaligned = self.temp(format!("icmp ne i64 {low}, 0"));
            self.fault_if(misaligned);
        }
        if op == "atomic_load" {
            let v = self.temp(format!("load atomic {t}, {p} {load}, align {align}"));
            return Ok(Value(t, v));
        }
        let x = self.operand()?;
        x.0.check(&t)?;
        if op == "atomic_store" {
            self.code += &format!("  store atomic {x}, {p} {store}, align {align}\n");
            return Ok(Value(Unit, "zeroinitializer".into()));
        }
        if op == "fetch_add" {
            let old = self.temp(format!("atomicrmw add {p}, {x} {success}, align {align}"));
            return Ok(Value(t, old));
        }
        let y = self.operand()?;
        y.0.check(&t)?;
        let pair = self.temp(format!(
            "cmpxchg {p}, {x}, {y} {success} {load}, align {align}"
        ));
        let old = self.temp(format!("extractvalue {{ {t}, i1 }} {pair}, 0"));
        Ok(Value(t, old))
    }

    fn value(&mut self) -> Result<Value> {
        if matches!(self.r.ops.first(), Some(Op("constant" | "copy", ..))) {
            return self.operand();
        }
        let Op(op, n, variant) = self.r.next()?;
        match op {
            "atomic_load" | "atomic_store" | "compare_exchange" | "fetch_add" => self.atomic(op, n),
            "fn_addr" => {
                let params = self.r.expect("params")?;
                let args = self.r.arguments(params)?;
                let target = self.module.instances.resolve(variant, args)?;
                let symbol = self.function_symbol(target)?;
                Ok(Value(Ptr, format!("@{symbol}")))
            }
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
            "static_pointer" => self.module.static_pointer(n, 0),
            "const_value" => {
                let Some(Term::Number(bits)) = self.r.terms.get(n) else {
                    return Err("missing const argument".into());
                };
                Ok(Value(Int(64, false), bits.to_string()))
            }
            "repeat_array" => self.repeat_array(),
            "variant_at" => {
                let (ty, p) = self.place()?;
                let tag = if self.layout(&ty, 0)?.2 {
                    self.temp(format!("load i32, ptr {p}, align 1"))
                } else {
                    "0".into()
                };
                Ok(Value(Int(32, false), tag))
            }
            "variant_of" => {
                let x = self.operand()?;
                let tag = if self.layout(&x.0, 0)?.2 {
                    self.temp(format!("extractvalue {x}, 0"))
                } else {
                    "0".into()
                };
                Ok(Value(Int(32, false), tag))
            }
            "construct" => {
                let t = self.r.ty()?;
                let (count, _, tagged) = self.layout(&t, variant)?;
                require!(n == count, "incorrect field count for {t}");
                let mut agg = String::from("zeroinitializer");
                if tagged {
                    agg = self.temp(format!("insertvalue {t} {agg}, i32 {variant}, 0"));
                }
                for field in 0..n {
                    let x = self.operand()?;
                    let (expected, i) = self.field(&t, variant, field)?;
                    x.0.check(&expected)?;
                    agg = self.temp(format!("insertvalue {t} {agg}, {x}, {i}"));
                }
                Ok(Value(t, agg))
            }
            "extract" => {
                let x = self.operand()?;
                let (t, n) = self.field(&x.0, variant, n)?;
                Ok(Value(t, self.temp(format!("extractvalue {x}, {n}"))))
            }
            "bit_cast" => {
                let from = self.r.ty()?;
                let to = self.r.ty()?;
                let x = self.operand()?;
                x.0.check(&from)?;
                // LLVM integers have no signedness. Retain the destination's
                // MIR type so later comparisons and extensions use its sign.
                if matches!((&from, &to), (Int(a, _), Int(b, _)) if a == b) {
                    return Ok(Value(to, x.1));
                }
                require!(from == F32 && to == Int(32, false), "unsupported bit cast");
                Ok(Value(to, self.temp(format!("bitcast {x} to i32"))))
            }
            "leading_zeros" | "trailing_zeros" => {
                let t = self.r.ty()?;
                let x = self.operand()?;
                x.0.check(&t)?;
                require!(matches!(t, Int(..)), "expected integer for {op}");
                let intrinsic = if op == "leading_zeros" {
                    "ctlz"
                } else {
                    "cttz"
                };
                let name = format!("@llvm.{intrinsic}.{t}");
                self.module
                    .intrinsics
                    .insert(format!("declare {t} {name}({t}, i1 immarg)\n"));
                let count = self.temp(format!("call {t} {name}({x}, i1 false)"));
                Ok(Value(t, count))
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
                require!(t != F32, "unsupported floating-point operator {op}");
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

    fn call(&mut self, callee: usize, method: bool) -> Result<Value> {
        let (source, args) = if method {
            let (slot, args) = instances::method_call(&self.r.terms, callee, &mut self.r.ops)?;
            self.module.instances.method(slot, args)?
        } else {
            let params = self.r.expect("params")?;
            (callee, self.r.arguments(params)?)
        };
        let callee = self.module.instances.resolve(source, args)?;
        let n = self.r.expect("args")?;
        let sig = self.module.signatures.get(&callee).ok_or_else(|| {
            format!(
                "unknown function {callee} from MIR {}",
                self.module.mir_ids[source]
            )
        })?;
        require!(sig.params == n, "argument count for function {callee}");
        let result = sig.result.clone();
        let mut args = vec![];
        for i in 0..n {
            let v = self.operand()?;
            v.0.check(&self.module.signatures[&callee].locals[i])?;
            args.push(v.to_string());
        }
        let symbol = self.function_symbol(callee)?;
        let call = self.temp(format!("call {result} @{symbol}({})", args.join(", ")));
        Ok(Value(result, call))
    }
    fn function_symbol(&mut self, callee: usize) -> Result<String> {
        require!(
            self.module.signatures.contains_key(&callee),
            "unknown function {callee}"
        );
        if let Some(name) = self.module.imports.get(&callee) {
            return Ok(name.to_string());
        }
        self.module.pending_functions.insert(callee);
        Ok(format!("f{callee}"))
    }
    fn indirect_call(&mut self, dest: usize, count: usize) -> Result<()> {
        // MIR has already checked the callable type. Its erased pointer is
        // paired with the instantiated locals of the caller or Fn adapter.
        let pointer = self.operand()?;
        pointer.0.check(&Ptr)?;
        let result = self.local(dest)?;
        let mut args = vec![];
        for _ in 0..count {
            args.push(self.operand()?.to_string());
        }
        let call = self.temp(format!("call {result} {}({})", pointer.1, args.join(", ")));
        self.save(dest, Value(result, call))
    }
    fn repeat_array(&mut self) -> Result<Value> {
        let ty = self.r.ty()?;
        let Array(length, element) = &ty else {
            return Err("expected array repeat".into());
        };
        let item = self.operand()?;
        item.0.check(element)?;
        if *length == 0 {
            return Ok(Value(ty, "zeroinitializer".into()));
        }
        // Emit a counted loop instead of expanding one instruction per element.
        let array = format!("%{}", self.fresh());
        let index = format!("%{}", self.fresh());
        self.entry += &format!("  {array} = alloca {ty}\n  {index} = alloca i64\n");
        self.code += &format!("  store i64 0, ptr {index}\n");
        let (head, end) = (self.fresh(), self.fresh());
        self.jump(&head);
        self.label(&head);
        let i = self.temp(format!("load i64, ptr {index}"));
        let p = self.temp(format!("getelementptr {ty}, ptr {array}, i32 0, i64 {i}"));
        self.code += &format!("  store {item}, ptr {p}\n");
        let next = self.temp(format!("add i64 {i}, 1"));
        self.code += &format!("  store i64 {next}, ptr {index}\n");
        let more = self.temp(format!("icmp ult i64 {next}, {length}"));
        self.branch(&more, &head, &end);
        self.label(&end);
        let result = self.temp(format!("load {ty}, ptr {array}"));
        Ok(Value(ty, result))
    }

    fn bulk(&mut self, dest: usize, n: usize) -> Result<()> {
        require!(n == 3, "invalid bulk arguments");
        let op = self.r.next()?.0;
        let target = self.operand()?;
        let source = self.operand()?;
        let len = self.operand()?;
        target.0.check(&Ptr)?;
        len.0.check(&Int(64, false))?;
        let name = match op {
            "move_bytes" => "memmove.p0.p0.i64",
            "copy_bytes" => "memcpy.p0.p0.i64",
            "fill_bytes" => "memset.p0.i64",
            _ => return Err("invalid bulk operation".into()),
        };
        source.0.check(&if op == "fill_bytes" {
            Int(8, false)
        } else {
            Ptr
        })?;
        self.module.intrinsics.insert(format!(
            "declare void @llvm.{name}(ptr, {}, i64, i1 immarg)\n",
            source.0
        ));
        self.code += &format!("  call void @llvm.{name}({target}, {source}, {len}, i1 false)\n");
        self.save(dest, Value(Unit, "zeroinitializer".into()))
    }

    fn switch(&mut self) -> Result<()> {
        // MIR picks the first matching arm, even if key sets overlap.
        let x = self.operand()?;
        let width = x.0.width()?;
        let merge = self.fresh();
        loop {
            let Op(tag, n, _) = self.r.next()?;
            if tag == "otherwise" {
                self.body()?;
                self.jump(&merge);
                self.label(&merge);
                return Ok(());
            }
            require!(tag == "arm", "expected switch arm");
            let (yes, no) = (self.fresh(), self.fresh());
            let mut cond = String::from("false");
            for _ in 0..n {
                let Op("key", lo, hi) = self.r.next()? else {
                    return Err("expected switch key".into());
                };
                let key = (hi as u128) << 64 | lo as u128;
                require!(width == 128 || key < (1u128 << width), "invalid switch key");
                let eq = self.temp(format!("icmp eq {x}, {key}"));
                cond = self.temp(format!("or i1 {cond}, {eq}"));
            }
            self.branch(&cond, &yes, &no);
            self.label(&yes);
            self.body()?;
            self.jump(&merge);
            self.label(&no);
        }
    }

    fn body(&mut self) -> Result<()> {
        loop {
            let Op(tag, n, m) = self.r.next()?;
            match tag {
                "end" => return Ok(()),
                "bulk" => self.bulk(n, m)?,
                "switch" => self.switch()?,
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
                "indirect" => self.indirect_call(n, m)?,
                "call" | "method" => {
                    let v = self.call(m, tag == "method")?;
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

#[test]
fn integer_bit_cast_keeps_width_and_changes_signedness() {
    let source = concat!(
        r#"("entry", 1, 0) ∷ ("fn", 1, 0) ∷ ("terms", 0, 0) ∷ ("uint", 8, 0) ∷ "#,
        r#"("locals", 1, 0) ∷ ("uint", 128, 0) ∷ ("assign", 0, 0) ∷ ("bit_cast", 0, 0) ∷ "#,
        r#"("sint", 128, 0) ∷ ("uint", 128, 0) ∷ ("constant", 0, 0) ∷ ("sint", 128, 0) ∷ "#,
        r#"("return", 0, 0) ∷ ("constant", 42, 0) ∷ ("uint", 8, 0) ∷ ("end", 0, 0) ∷ []"#
    );
    let ir = lower(source).unwrap();
    assert!(ir.contains("store i128 0, ptr %l0"));
    let narrow = source.replace("uint\", 128", "uint\", 64");
    assert!(lower(&narrow).unwrap_err().contains("unsupported bit cast"));
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().collect();
    require!(
        matches!(args.len(), 3 | 4),
        "usage: mir-llvm selection.txt program.ll [parts]"
    );
    let input = fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
    let ir = lower(&input)?;
    fs::write(&args[2], &ir).map_err(|e| e.to_string())?;
    if let Some(parts) = args.get(3) {
        let parts = parts.to_str().and_then(|it| it.parse().ok()).ok_or("invalid number of parts")?;
        for (i, text) in split::split(&ir, parts)?.iter().enumerate() {
            let path = std::path::Path::new(&args[2]).with_extension(format!("{i}.ll"));
            fs::write(path, text).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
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
