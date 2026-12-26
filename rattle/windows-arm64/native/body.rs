//! Writes one function as LLVM IR.
//!
//! Each local is a stack slot, which LLVM turns back into registers. A value that isn't a scalar is
//! just its bytes there. `logic/semantics/denotation` says what each statement does.
use crate::mir::*;
use crate::program::{Class, Held, Program, Symbol};
use crate::types::{C, Concrete, is_signed, width};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Debug)]
enum Kind {
    /// What follows the type in LLVM.
    Now(String),
    /// The bytes at this pointer.
    Memory(String),
    Undefined,
}

#[derive(Clone, Debug)]
struct Value {
    ty: C,
    kind: Kind,
}

#[derive(Clone)]
struct Slot {
    ty: C,
    name: String,
}

struct At {
    pointer: String,
    ty: C,
    is_unaligned: bool,
}

pub struct Emitted {
    pub text: String,
    pub globals: String,
    pub uses: BTreeSet<Symbol>,
    pub traits: BTreeMap<Id, usize>,
}

struct Exit {
    label: String,
    is_loop: bool,
    is_used: bool,
}

/// What a call reaches.
enum Callee {
    Known(usize),
    Pointer(String),
}

pub struct Emitter<'p, 'a> {
    program: &'p mut Program<'a>,
    number: usize,
    environment: Vec<Option<C>>,
    locals: Vec<Slot>,
    slots: String,
    out: String,
    globals: String,
    uses: BTreeSet<Symbol>,
    traits: BTreeMap<Id, usize>,
    next: usize,
    is_open: bool,
    is_coroutine: bool,
    result: C,
    exits: Vec<Exit>,
    /// Stack memory whose scope is open, and how many exits there were around it.
    storages: Vec<(String, usize)>,
    /// While a vector operation works on one lane: how many there are, and which one this is.
    lane: Option<(u32, String)>,
}

const NO_VALUE: &str = "a generic argument has no value";

/// The system calls that `linux.c` has. Linux gives `ENOSYS` for any that it lacks.
const SYSTEM_CALLS: &[&str] = &[
    "access", "chdir", "clock_gettime", "clock_nanosleep", "close", "dup", "exit_group",
    "faccessat", "fcntl_dupfd_cloexec", "fcntl_getfl", "fdatasync", "flock", "fstat", "fsync",
    "ftruncate", "getcwd", "getdents64", "getegid", "geteuid", "getgid", "getpid", "getrandom",
    "gettid", "getuid", "ioctl_tcgets", "ioctl_tiocgwinsz", "lseek", "lstat", "mkdir",
    "mkdirat", "nanosleep", "newfstatat", "open", "openat", "pread64", "preadv", "pwrite64",
    "pwritev", "read", "readv", "rename", "renameat", "renameat2", "rmdir",
    "sched_getaffinity", "stat", "statx", "unlink", "unlinkat", "write", "writev",
];

fn float_bits(format: Format, bits: u128) -> String {
    match format {
        Format::Binary32 => format!("bitcast (i32 {bits} to float)"),
        Format::Binary64 => format!("bitcast (i64 {bits} to double)"),
    }
}

impl<'p, 'a> Emitter<'p, 'a> {
    pub fn run(program: &'p mut Program<'a>, number: usize) -> Result<Emitted> {
        let instance = &program.instances[number];
        let (function, head, args) =
            (instance.function.clone(), instance.head.clone(), instance.args.clone());
        let environment = program.world.instantiate(&function.generics, &args)?;
        let mut emitter = Emitter {
            program,
            number,
            environment: Vec::new(),
            locals: Vec::new(),
            slots: String::new(),
            out: String::new(),
            globals: String::new(),
            uses: BTreeSet::new(),
            traits: BTreeMap::new(),
            next: 0,
            is_open: true,
            is_coroutine: matches!(function.entry, Entry::Resume(..)),
            result: 0,
            exits: Vec::new(),
            storages: Vec::new(),
            lane: None,
        };
        let can_start = match environment {
            Some(it) if it.iter().all(|it| it.is_some()) => {
                emitter.environment = it.to_vec();
                emitter.start(&function)?
            }
            _ => false,
        };
        let head = if can_start {
            emitter.body(&function.body)?;
            if emitter.is_open {
                emitter.line("unreachable");
            }
            head.split_once('(').unwrap().0.to_string() + &emitter.parameters(&function)?
        } else {
            emitter.locals.clear();
            emitter.slots.clear();
            emitter.out.clear();
            emitter.abort(AbortKind::TypeOverflow)?;
            head
        };
        let text = format!("define {head} #0 {{\n{}{}}}\n", emitter.slots, emitter.out);
        Ok(Emitted {
            text,
            globals: emitter.globals,
            uses: emitter.uses,
            traits: emitter.traits,
        })
    }

    /// False if a type of the function has no layout.
    fn start(&mut self, function: &Function) -> Result<bool> {
        let Some(result) = self.type_of(function.result) else { return Ok(false) };
        self.result = result;
        if self.program.world.layout(result)?.is_none() {
            return Ok(false);
        }
        let mut changed = BTreeSet::new();
        assigned(&function.body, &mut changed);
        for (index, ty) in function.parameters.iter().chain(&function.variables).enumerate() {
            let Some(ty) = self.type_of(*ty) else { return Ok(false) };
            if self.program.world.layout(ty)?.is_none() {
                return Ok(false);
            }
            let is_parameter = index < function.parameters.len();
            let class = self.program.class(ty)?;
            if is_parameter && class == Class::Memory && !changed.contains(&(index as u32)) {
                self.locals.push(Slot { ty, name: format!("%a{index}") });
                continue;
            }
            let name = self.slot(ty)?;
            if is_parameter {
                match class {
                    Class::Nothing => {}
                    Class::Scalar(it) | Class::Small(it) => {
                        self.line(&format!("store {it} %a{index}, ptr {name}"));
                    }
                    Class::Memory => {
                        let size = self.size(ty)?;
                        self.copy_bytes(&name, &format!("%a{index}"), size);
                    }
                }
            }
            self.locals.push(Slot { ty, name });
        }
        if let Entry::Resume(place, tag, count) = &function.entry {
            let at = self.place(place)?;
            let value = self.load(&at)?;
            self.write(*tag, value)?;
            let (value, class) = self.now_of(&Operand::Copy(*tag))?;
            let otherwise = self.name("never");
            let mut line = format!("switch {class} {value}, label %{otherwise} [");
            for label in 0..*count {
                write!(line, " {class} {label}, label %resume{label}").unwrap();
            }
            self.line(&(line + " ]"));
            self.open(&otherwise);
        }
        Ok(true)
    }

    fn parameters(&mut self, function: &Function) -> Result<String> {
        let mut parameters = Vec::new();
        if self.program.class(self.result)? == Class::Memory {
            parameters.push("ptr %result".to_string());
        }
        for index in 0..function.parameters.len() {
            let class = self.program.class(self.locals[index].ty)?;
            match class {
                Class::Memory => parameters.push(format!("ptr readonly %a{index}")),
                _ => parameters.extend(class.parameter().map(|ty| format!("{ty} %a{index}"))),
            }
        }
        Ok(format!("({})", parameters.join(", ")))
    }

    // ---- Text

    fn line(&mut self, text: &str) {
        self.out.push_str("  ");
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn name(&mut self, prefix: &str) -> String {
        self.next += 1;
        format!("{prefix}{}", self.next)
    }

    fn set(&mut self, text: &str) -> String {
        let name = self.name("%v");
        self.line(&format!("{name} = {text}"));
        name
    }

    fn open(&mut self, label: &str) {
        self.out.push_str(label);
        self.out.push_str(":\n");
        self.is_open = true;
    }

    fn end(&mut self, text: &str) {
        self.line(text);
        self.is_open = false;
    }

    fn go(&mut self, label: &str) {
        if self.is_open {
            self.end(&format!("br label %{label}"));
        }
    }

    fn refer(&mut self, symbol: Symbol) -> Result<String> {
        self.uses.insert(symbol);
        self.program.refer(symbol)
    }

    fn function(&mut self, id: Id, args: Vec<C>) -> Result<usize> {
        let number = self.program.instance(id, args)?;
        if number != self.number {
            self.uses.insert(Symbol::Function(number));
        }
        Ok(number)
    }

    /// The symbol of a function of the library's runtime, which is Rattle code.
    fn runtime(&mut self, name: &str) -> Result<String> {
        let number = self.function(path_id(&["os", "windows", "runtime", name]), Vec::new())?;
        Ok(self.program.instances[number].symbol.clone())
    }

    fn abort(&mut self, kind: AbortKind) -> Result<()> {
        let abort = self.runtime("abort")?;
        self.line(&format!("call void {abort}(i32 {})", kind as u32));
        self.end("unreachable");
        Ok(())
    }

    /// What the runtime asks of whichever back end compiles it.
    fn own_call(&mut self, name: &str) -> Result<String> {
        if name == "main" {
            let main = self.program.main;
            self.uses.insert(Symbol::Function(main));
            let it = &self.program.instances[main];
            let (symbol, has_status) = (it.symbol.clone(), it.head.starts_with("dso_local i8 "));
            if !has_status {
                self.line(&format!("call void {symbol}()"));
                return Ok("0".into());
            }
            let status = self.set(&format!("call i8 {symbol}()"));
            return Ok(self.set(&format!("zext i8 {status} to i64")));
        }
        let Some(name) = name.strip_prefix("address:") else {
            return Err(format!("no back end has `rattle!{name}`"));
        };
        let symbol = self.runtime(name)?;
        Ok(self.set(&format!("ptrtoint ptr {symbol} to i64")))
    }

    /// For what this back end lacks. It is an error only if the program gets here.
    fn refuse(&mut self, reason: &str) -> Result<()> {
        let symbol = &self.program.instances[self.number].symbol;
        let message = format!("{}: {reason}", symbol.trim_start_matches("@\"").trim_end_matches('"'));
        self.program.note(reason.to_string());
        let text: String =
            message.chars().filter(|it| (' '..='~').contains(it) && !"\"\\".contains(*it)).collect();
        let name = format!("@u{}.{}", self.number, self.next);
        self.next += 1;
        writeln!(
            self.globals,
            "{name} = private constant [{} x i8] c\"{text}\"",
            text.len()
        )
        .unwrap();
        let unsupported = self.runtime("unsupported")?;
        self.line(&format!("call void {unsupported}(ptr {name}, i64 {})", text.len()));
        self.end("unreachable");
        Ok(())
    }

    // ---- Types

    fn type_of(&mut self, ty: Ty) -> Option<C> {
        self.program.world.concrete_type(&self.environment, ty)
    }

    fn known(&mut self, ty: Ty) -> Result<C> {
        self.type_of(ty).ok_or_else(|| NO_VALUE.into())
    }

    fn argument(&self, index: TermIndex) -> Result<C> {
        self.environment.get(index as usize).copied().flatten().ok_or_else(|| NO_VALUE.into())
    }

    fn layout(&mut self, ty: C) -> Result<std::rc::Rc<crate::types::Layout>> {
        match self.program.world.layout(ty)? {
            Some(it) => Ok(it),
            None => Err(format!("`{}` has no layout", self.program.world.describe(ty))),
        }
    }

    fn size(&mut self, ty: C) -> Result<u64> {
        Ok(self.layout(ty)?.size)
    }

    fn concrete(&self, ty: C) -> &Concrete {
        &self.program.world.concrete[ty as usize]
    }

    fn scalar(&mut self, ty: C) -> Result<&'static str> {
        match self.program.class(ty)? {
            Class::Scalar(it) => Ok(it),
            _ => Err(format!("`{}` is not a scalar", self.program.world.describe(ty))),
        }
    }

    fn integer(&self, ty: C) -> Result<IntTy> {
        match self.concrete(ty) {
            Concrete::Int(it) => Ok(*it),
            _ => Err(format!("`{}` is not an integer", self.program.world.describe(ty))),
        }
    }

    fn number_of(&mut self, it: Concrete) -> C {
        self.program.world.number(it)
    }

    // ---- Memory

    fn slot(&mut self, ty: C) -> Result<String> {
        let layout = self.layout(ty)?;
        let name = self.name("%s");
        match self.program.class(ty)? {
            Class::Nothing => return Ok("null".into()),
            Class::Scalar(it) => {
                writeln!(self.slots, "  {name} = alloca {it}, align {}", layout.align.max(1)).unwrap();
            }
            // A register is stored whole.
            Class::Small(it) => {
                writeln!(self.slots, "  {name} = alloca {it}, align {}", layout.align.max(8)).unwrap();
            }
            Class::Memory => {
                let (size, align) = (layout.size, layout.align);
                writeln!(self.slots, "  {name} = alloca [{size} x i8], align {align}").unwrap();
            }
        }
        Ok(name)
    }

    fn copy_bytes(&mut self, to: &str, from: &str, size: u64) {
        if size > 0 && to != from {
            self.line(&format!(
                "call void @llvm.memcpy.p0.p0.i64(ptr {to}, ptr {from}, i64 {size}, i1 false)"
            ));
        }
    }

    fn moved(&mut self, pointer: &str, offset: u64) -> String {
        if offset == 0 {
            return pointer.to_string();
        }
        self.set(&format!("getelementptr i8, ptr {pointer}, i64 {offset}"))
    }

    /// Reads a scalar from its form in memory, or refers to anything else where it is.
    fn load_at(&mut self, pointer: &str, ty: C, align: u64) -> Result<Value> {
        let kind = match self.program.class(ty)? {
            Class::Nothing => Kind::Undefined,
            Class::Scalar("i1") => {
                let byte = self.set(&format!("load i8, ptr {pointer}, align 1"));
                Kind::Now(self.set(&format!("trunc i8 {byte} to i1")))
            }
            Class::Scalar(it) => {
                Kind::Now(self.set(&format!("load {it}, ptr {pointer}, align {align}")))
            }
            _ => Kind::Memory(pointer.to_string()),
        };
        Ok(Value { ty, kind })
    }

    fn store_at(&mut self, pointer: &str, value: &Value, align: u64) -> Result<()> {
        match &value.kind {
            Kind::Undefined => {}
            Kind::Memory(from) => {
                let size = self.size(value.ty)?;
                self.copy_bytes(pointer, &from.clone(), size);
            }
            Kind::Now(it) => match self.scalar(value.ty)? {
                "i1" => {
                    let byte = self.set(&format!("zext i1 {it} to i8"));
                    self.line(&format!("store i8 {byte}, ptr {pointer}, align 1"));
                }
                ty => self.line(&format!("store {ty} {it}, ptr {pointer}, align {align}")),
            },
        }
        Ok(())
    }

    /// Puts the value in memory if it isn't there, in the form that it has in any other place.
    fn spill(&mut self, value: &Value) -> Result<String> {
        match &value.kind {
            Kind::Memory(it) => Ok(it.clone()),
            _ => {
                let layout = self.layout(value.ty)?;
                if layout.size == 0 {
                    return Ok("null".into());
                }
                let name = self.name("%s");
                writeln!(
                    self.slots,
                    "  {name} = alloca [{} x i8], align {}",
                    layout.size.next_multiple_of(8),
                    layout.align.max(8)
                )
                .unwrap();
                self.store_at(&name, value, layout.align)?;
                Ok(name)
            }
        }
    }

    /// A copy that stays as it is when a local changes.
    fn kept(&mut self, value: Value) -> Result<Value> {
        let Kind::Memory(from) = &value.kind else { return Ok(value) };
        let (from, size, name) = (from.clone(), self.size(value.ty)?, self.slot(value.ty)?);
        self.copy_bytes(&name, &from, size);
        Ok(Value { ty: value.ty, kind: Kind::Memory(name) })
    }

    fn place(&mut self, place: &Place) -> Result<At> {
        let ty = self.known(place.ty)?;
        let mut at = At { pointer: self.now(&place.pointer)?, ty, is_unaligned: false };
        for projection in &place.projections {
            match projection {
                Projection::Unaligned => at.is_unaligned = true,
                Projection::Field(variant, index) => {
                    let layout = self.layout(at.ty)?;
                    let (offset, ty) = *layout
                        .variants
                        .get(*variant as usize)
                        .and_then(|it| it.get(*index as usize))
                        .ok_or("a place has no such field")?;
                    at.pointer = self.moved(&at.pointer, offset);
                    at.ty = ty;
                }
                Projection::Element(index) => {
                    let (element, _) =
                        self.program.world.elements(at.ty).ok_or("only an array has elements")?;
                    at.pointer = self.further(&at.pointer, element, index)?;
                    at.ty = element;
                }
                Projection::Further(count) => {
                    at.pointer = self.further(&at.pointer, at.ty, count)?;
                }
            }
        }
        Ok(at)
    }

    fn further(&mut self, pointer: &str, ty: C, count: &Operand) -> Result<String> {
        let size = self.size(ty)?;
        let (count, class) = self.now_of(count)?;
        if size == 0 {
            return Ok(pointer.to_string());
        }
        Ok(self.set(&format!("getelementptr [{size} x i8], ptr {pointer}, {class} {count}")))
    }

    fn align(&mut self, at: &At) -> Result<u64> {
        Ok(if at.is_unaligned { 1 } else { self.layout(at.ty)?.align.max(1) })
    }

    fn load(&mut self, at: &At) -> Result<Value> {
        let align = self.align(at)?;
        self.load_at(&at.pointer, at.ty, align)
    }

    // ---- Operands

    fn read(&mut self, operand: &Operand) -> Result<Value> {
        let (ty, bits) = match operand {
            Operand::Copy(local) => return self.read_local(*local),
            Operand::Constant(ty, bits) => (*ty, *bits as u128),
            Operand::WideConstant(ty, bits) => (*ty, *bits),
        };
        let ty = self.known(ty)?;
        let kind = match self.program.class(ty)? {
            Class::Scalar("i1") => Kind::Now((bits != 0).to_string()),
            Class::Scalar("ptr") if bits == 0 => Kind::Now("null".into()),
            Class::Scalar("ptr") => Kind::Now(format!("inttoptr (i64 {bits} to ptr)")),
            Class::Scalar("float") => Kind::Now(float_bits(Format::Binary32, bits)),
            Class::Scalar("double") => Kind::Now(float_bits(Format::Binary64, bits)),
            Class::Scalar(_) => Kind::Now(bits.to_string()),
            _ => Kind::Undefined,
        };
        Ok(Value { ty, kind })
    }

    fn read_local(&mut self, local: Local) -> Result<Value> {
        let slot = self.locals.get(local as usize).ok_or("no local has this number")?.clone();
        if let (Some((count, index)), Concrete::Simd(lane, own)) =
            (self.lane.clone(), self.concrete(slot.ty).clone())
            && count == own
        {
            return self.element(&slot.name, lane, &index);
        }
        let kind = match self.program.class(slot.ty)? {
            Class::Nothing => Kind::Undefined,
            Class::Scalar(it) => Kind::Now(self.set(&format!("load {it}, ptr {}", slot.name))),
            _ => Kind::Memory(slot.name),
        };
        Ok(Value { ty: slot.ty, kind })
    }

    fn element(&mut self, pointer: &str, ty: C, index: &str) -> Result<Value> {
        let layout = self.layout(ty)?;
        let at =
            self.set(&format!("getelementptr [{} x i8], ptr {pointer}, i64 {index}", layout.size));
        self.load_at(&at, ty, layout.align.max(1))
    }

    /// A scalar operand.
    fn now(&mut self, operand: &Operand) -> Result<String> {
        Ok(self.now_of(operand)?.0)
    }

    fn now_of(&mut self, operand: &Operand) -> Result<(String, &'static str)> {
        let value = self.read(operand)?;
        let class = self.scalar(value.ty)?;
        match value.kind {
            Kind::Now(it) => Ok((it, class)),
            _ => Err("a scalar has no value".into()),
        }
    }

    fn write(&mut self, local: Local, value: Value) -> Result<()> {
        let slot = self.locals.get(local as usize).ok_or("no local has this number")?.clone();
        self.write_slot(&slot, value)
    }

    fn write_slot(&mut self, slot: &Slot, value: Value) -> Result<()> {
        match value.kind {
            Kind::Undefined => {}
            Kind::Now(it) => {
                let class = self.scalar(slot.ty)?;
                self.line(&format!("store {class} {it}, ptr {}", slot.name));
            }
            Kind::Memory(from) => {
                let size = self.size(slot.ty)?;
                self.copy_bytes(&slot.name, &from, size);
            }
        }
        Ok(())
    }

    // ---- Statements

    fn body(&mut self, body: &Body) -> Result<()> {
        for statement in body {
            if !self.is_open {
                // Only a coroutine can be resumed in the middle.
                if !self.is_coroutine {
                    return Ok(());
                }
                let label = self.name("dead");
                self.open(&label);
            }
            let (exits, lane) = (self.exits.len(), self.lane.clone());
            if let Err(reason) = self.statement(statement) {
                self.exits.truncate(exits);
                self.lane = lane;
                if reason == NO_VALUE || reason.ends_with("has no layout") {
                    self.abort(AbortKind::TypeOverflow)?;
                } else {
                    self.refuse(&reason)?;
                }
            }
        }
        Ok(())
    }

    fn close_storages(&mut self, exits: usize) {
        for index in (0..self.storages.len()).rev() {
            let (name, around) = self.storages[index].clone();
            if around < exits {
                break;
            }
            self.line(&format!("call void @llvm.lifetime.end.p0(ptr {name})"));
        }
    }

    fn statement(&mut self, statement: &Statement) -> Result<()> {
        match statement {
            Statement::Assign(target, rvalue) => {
                let slot = self.locals.get(*target as usize).ok_or("no local has this number")?.clone();
                if let Some(value) = self.rvalue(rvalue, Some(&slot))? {
                    self.write_slot(&slot, value)?;
                }
            }
            Statement::Store(place, source) => {
                let value = self.read(source)?;
                let at = self.place(place)?;
                let align = self.align(&at)?;
                self.store_at(&at.pointer, &value, align)?;
            }
            Statement::Vector(target, operation) => self.vector(*target, operation)?,
            Statement::Bulk(target, operation, sources) => {
                let [to, from, count] = &sources[..] else {
                    return Err("a bulk operation needs three operands".into());
                };
                let (to, from, count) = (self.now(to)?, self.now(from)?, self.now(count)?);
                match operation {
                    BulkOp::CopyBytes => self.line(&format!(
                        "call void @llvm.memmove.p0.p0.i64(ptr {to}, ptr {from}, i64 {count}, i1 false)"
                    )),
                    BulkOp::CopyNonoverlapping => self.line(&format!(
                        "call void @llvm.memcpy.p0.p0.i64(ptr {to}, ptr {from}, i64 {count}, i1 false)"
                    )),
                    BulkOp::FillBytes => self.line(&format!(
                        "call void @llvm.memset.p0.i64(ptr {to}, i8 {from}, i64 {count}, i1 false)"
                    )),
                    BulkOp::CompareBytes => {
                        let order =
                            self.set(&format!("call i32 @memcmp(ptr {to}, ptr {from}, i64 {count})"));
                        let order =
                            self.set(&format!("call i8 @llvm.scmp.i8.i32(i32 {order}, i32 0)"));
                        let ty = self.locals[*target as usize].ty;
                        self.write(*target, Value { ty, kind: Kind::Now(order) })?;
                    }
                }
            }
            Statement::Call(target, callee, arguments) => self.call(*target, callee, arguments)?,
            Statement::ReadConstant(target, source, trait_id, index) => {
                let ty = self.locals[*target as usize].ty;
                let pointer = match source {
                    GenericArg::Known(witness) => {
                        let witness = self.argument(*witness)?;
                        match self.program.constant_of(witness, *trait_id, *index)? {
                            Held::Static(id) => self.refer(Symbol::Static(id))?,
                            Held::Number(n) => {
                                let kind = Kind::Now(n.to_string());
                                return self.write(*target, Value { ty, kind });
                            }
                        }
                    }
                    _ => {
                        let table = self.table(source)?;
                        self.slot_of_table(&table, -2 - 2 * *index as i64)
                    }
                };
                let align = self.layout(ty)?.align.max(1);
                let value = self.load_at(&pointer, ty, align)?;
                self.write(*target, value)?;
            }
            Statement::WithStorage(target, ty, body) => {
                let ty = self.known(*ty)?;
                let layout = self.layout(ty)?;
                let name = self.name("%s");
                let (size, align) = (layout.size, layout.align.max(1));
                writeln!(self.slots, "  {name} = alloca [{size} x i8], align {align}").unwrap();
                self.line(&format!("call void @llvm.lifetime.start.p0(ptr {name})"));
                let pointer = self.locals[*target as usize].ty;
                self.write(*target, Value { ty: pointer, kind: Kind::Now(name.clone()) })?;
                self.storages.push((name, self.exits.len()));
                self.body(body)?;
                let (name, _) = self.storages.pop().unwrap();
                if self.is_open {
                    self.line(&format!("call void @llvm.lifetime.end.p0(ptr {name})"));
                }
            }
            Statement::WithWitness(table, trait_id, terms, variables, body) => {
                let table = self.now(table)?;
                self.for_each_witness(&table, *trait_id, |emitter, witness| {
                    emitter.with_witness(witness, terms, variables, body)
                })?;
            }
            Statement::Cond(condition, on_true, on_false) => {
                let condition = self.now(condition)?;
                let (then, other, end) = (self.name("then"), self.name("else"), self.name("end"));
                self.end(&format!("br i1 {condition}, label %{then}, label %{other}"));
                self.open(&then);
                self.body(on_true)?;
                let mut is_reached = self.is_open;
                self.go(&end);
                self.open(&other);
                self.body(on_false)?;
                is_reached |= self.is_open;
                self.go(&end);
                if is_reached {
                    self.open(&end);
                }
            }
            Statement::Switch(source, arms, otherwise) => {
                let (value, class) = self.now_of(source)?;
                let (last, end) = (self.name("other"), self.name("end"));
                let mut labels = Vec::new();
                let mut seen = BTreeSet::new();
                let mut line = format!("switch {class} {value}, label %{last} [");
                for arm in arms {
                    let label = self.name("arm");
                    for key in &arm.keys {
                        if seen.insert(*key) {
                            write!(line, " {class} {key}, label %{label}").unwrap();
                        }
                    }
                    labels.push(label);
                }
                self.end(&(line + " ]"));
                let mut is_reached = false;
                for (label, body) in
                    labels.iter().zip(arms.iter().map(|it| &it.body)).chain([(&last, otherwise)])
                {
                    self.open(label);
                    self.body(body)?;
                    is_reached |= self.is_open;
                    self.go(&end);
                }
                if is_reached {
                    self.open(&end);
                }
            }
            Statement::Block(body) => {
                let label = self.name("end");
                self.exits.push(Exit { label: label.clone(), is_loop: false, is_used: false });
                self.body(body)?;
                let is_used = self.exits.pop().unwrap().is_used;
                if is_used {
                    self.go(&label);
                    self.open(&label);
                }
            }
            Statement::Loop(body) => {
                let label = self.name("loop");
                self.go(&label);
                self.open(&label);
                self.exits.push(Exit { label: label.clone(), is_loop: true, is_used: false });
                self.body(body)?;
                self.exits.pop();
                self.go(&label);
            }
            Statement::Exit(depth) => {
                let index = self
                    .exits
                    .len()
                    .checked_sub(*depth as usize + 1)
                    .ok_or("an exit has nothing to leave")?;
                self.close_storages(index + 1);
                let it = &mut self.exits[index];
                it.is_used |= !it.is_loop;
                let label = it.label.clone();
                self.go(&label);
            }
            Statement::Return(source) => {
                let value = self.read(source)?;
                match self.program.class(self.result)? {
                    Class::Nothing => self.end("ret void"),
                    Class::Memory => {
                        self.store_at("%result", &Value { ty: self.result, ..value }, 1)?;
                        self.end("ret void");
                    }
                    Class::Scalar(ty) | Class::Small(ty) => {
                        let value = self.register(&value, ty)?;
                        self.end(&format!("ret {ty} {value}"));
                    }
                }
            }
            Statement::Label(number) => {
                let label = format!("resume{number}");
                if self.is_coroutine {
                    self.go(&label);
                    self.open(&label);
                }
            }
            Statement::Abort(kind) => self.abort(*kind)?,
            Statement::Unreachable => self.end("unreachable"),
        }
        Ok(())
    }

    fn with_witness(
        &mut self,
        witness: C,
        terms: &[Term],
        variables: &[Ty],
        body: &Body,
    ) -> Result<()> {
        let (environment, locals) = (self.environment.len(), self.locals.len());
        self.environment.push(Some(witness));
        let mut inner = std::mem::take(&mut self.environment);
        self.program.world.add_terms(&mut inner, terms)?;
        self.environment = inner;
        let mut can_enter = self.environment.iter().all(|it| it.is_some());
        for ty in variables {
            let Some(ty) = self.type_of(*ty).filter(|_| can_enter) else {
                can_enter = false;
                break;
            };
            if self.program.world.layout(ty)?.is_none() {
                can_enter = false;
                break;
            }
            let name = self.slot(ty)?;
            self.locals.push(Slot { ty, name });
        }
        if can_enter {
            self.body(body)?;
        } else {
            self.abort(AbortKind::TypeOverflow)?;
        }
        self.environment.truncate(environment);
        self.locals.truncate(locals);
        Ok(())
    }

    /// Compares a table with that of each witness which has one, since the whole program is known.
    fn for_each_witness(
        &mut self,
        table: &str,
        trait_id: Id,
        mut run: impl FnMut(&mut Self, C) -> Result<()>,
    ) -> Result<()> {
        let witnesses = self.program.tables.get(&trait_id).cloned().unwrap_or_default();
        self.traits.insert(trait_id, witnesses.len());
        let (end, mut is_reached) = (self.name("end"), false);
        for witness in witnesses {
            let own = self.refer(Symbol::Table(witness))?;
            let is_own = self.set(&format!("icmp eq ptr {table}, {own}"));
            let (then, next) = (self.name("is"), self.name("next"));
            self.end(&format!("br i1 {is_own}, label %{then}, label %{next}"));
            self.open(&then);
            run(self, witness)?;
            is_reached |= self.is_open;
            self.go(&end);
            self.open(&next);
        }
        self.end("unreachable");
        if is_reached {
            self.open(&end);
        }
        Ok(())
    }

    // ---- Tables and calls

    fn slot_of_table(&mut self, table: &str, index: i64) -> String {
        let slot = self.set(&format!("getelementptr ptr, ptr {table}, i64 {index}"));
        self.set(&format!("load ptr, ptr {slot}, align 8, !invariant.load !0"))
    }

    /// The pointer to a table, or to the size and alignment of a type.
    fn table(&mut self, source: &GenericArg) -> Result<String> {
        match source {
            GenericArg::Known(index) => {
                let it = self.argument(*index)?;
                match self.concrete(it) {
                    Concrete::Witness(..) => self.refer(Symbol::Table(it)),
                    _ => self.refer(Symbol::Shape(it)),
                }
            }
            GenericArg::FromTable(pointer) => self.now(pointer),
            GenericArg::TablePart(pointer, index) => {
                let table = self.now(pointer)?;
                Ok(self.slot_of_table(&table, -1 - 2 * *index as i64))
            }
        }
    }

    fn arguments(&mut self, sources: &[GenericArg]) -> Result<Vec<C>> {
        sources
            .iter()
            .map(|it| match it {
                GenericArg::Known(index) => self.argument(*index),
                _ => Err("a table is a generic argument".into()),
            })
            .collect()
    }

    fn method(&mut self, witness: C, trait_id: Id, index: u32, more: &[C]) -> Result<usize> {
        let (id, mut args) =
            self.program.world.method(witness, trait_id, index)?.ok_or(NO_VALUE)?;
        args.extend_from_slice(more);
        self.function(id, args)
    }

    /// Runs the code once for each function that this can mean.
    fn with_callee(
        &mut self,
        callee: &FunctionRef,
        mut run: impl FnMut(&mut Self, Callee) -> Result<()>,
    ) -> Result<()> {
        match callee {
            FunctionRef::Function(id, args) => {
                let args = self.arguments(args)?;
                let number = self.function(*id, args)?;
                run(self, Callee::Known(number))
            }
            FunctionRef::Method(GenericArg::Known(witness), trait_id, index, more) => {
                let (witness, more) = (self.argument(*witness)?, self.arguments(more)?);
                let number = self.method(witness, *trait_id, *index, &more)?;
                run(self, Callee::Known(number))
            }
            FunctionRef::Method(source, trait_id, index, more) => {
                let table = self.table(source)?;
                if more.is_empty() {
                    let pointer = self.slot_of_table(&table, *index as i64);
                    return run(self, Callee::Pointer(pointer));
                }
                let more = self.arguments(more)?;
                self.for_each_witness(&table, *trait_id, |emitter, witness| {
                    let number = emitter.method(witness, *trait_id, *index, &more)?;
                    run(emitter, Callee::Known(number))
                })
            }
            FunctionRef::Indirect(pointer) => {
                let pointer = self.now(pointer)?;
                run(self, Callee::Pointer(pointer))
            }
            FunctionRef::IndirectC(_) => Err("calling C is not supported".into()),
        }
    }

    /// The value as this register type.
    fn register(&mut self, value: &Value, ty: &str) -> Result<String> {
        match &value.kind {
            Kind::Now(it) => Ok(it.clone()),
            Kind::Undefined => Ok("undef".into()),
            Kind::Memory(from) => {
                // The value may lie at the end of a block, so this can't read a whole register there.
                let (from, size) = (from.clone(), self.size(value.ty)?);
                let pointer = if self.locals.iter().any(|it| it.name == from) || size % 8 == 0 {
                    from
                } else {
                    let name = self.slot(value.ty)?;
                    self.copy_bytes(&name, &from, size);
                    name
                };
                Ok(self.set(&format!("load {ty}, ptr {pointer}, align 1")))
            }
        }
    }

    fn call(&mut self, target: Local, callee: &FunctionRef, sources: &[Operand]) -> Result<()> {
        let slot = self.locals.get(target as usize).ok_or("no local has this number")?.clone();
        let class = self.program.class(slot.ty)?;
        let mut types = Vec::new();
        let mut arguments = Vec::new();
        // The callee writes its result last, so that may lie where an argument does.
        if class == Class::Memory {
            types.push("ptr");
            arguments.push(format!("ptr {}", slot.name));
        }
        for source in sources {
            let value = self.read(source)?;
            let class = self.program.class(value.ty)?;
            let Some(parameter) = class.parameter() else { continue };
            let it = match class {
                Class::Scalar(ty) | Class::Small(ty) => self.register(&value, ty)?,
                _ => self.spill(&value)?,
            };
            arguments.push(format!("{parameter} {it}"));
            types.push(parameter);
        }
        let arguments = arguments.join(", ");
        let is_never = !self.layout(slot.ty)?.inhabited;
        self.with_callee(callee, |emitter, callee| {
            let pointer = match callee {
                Callee::Known(number) => emitter.program.instances[number].symbol.clone(),
                Callee::Pointer(it) => it,
            };
            let text = format!("call {} {pointer}({arguments})", class.result());
            match class {
                Class::Nothing | Class::Memory => emitter.line(&text),
                Class::Scalar(ty) | Class::Small(ty) => {
                    let value = emitter.set(&text);
                    emitter.line(&format!("store {ty} {value}, ptr {}", slot.name));
                }
            }
            if is_never {
                emitter.end("unreachable");
            }
            Ok(())
        })
    }

    // ---- Values

    fn boolean(&mut self, it: String) -> Value {
        Value { ty: self.number_of(Concrete::Bool), kind: Kind::Now(it) }
    }

    fn word(&mut self, it: String) -> Value {
        Value { ty: self.number_of(Concrete::Int(IntTy::U64)), kind: Kind::Now(it) }
    }

    /// Computes a value, or writes it to the target and gives none.
    fn rvalue(&mut self, rvalue: &Rvalue, target: Option<&Slot>) -> Result<Option<Value>> {
        let value = match rvalue {
            Rvalue::Operand(source) => self.read(source)?,
            Rvalue::Unary(op, ty, source) => {
                let (ty, value) = (self.known(*ty)?, self.now(source)?);
                self.unary(*op, ty, &value)?
            }
            Rvalue::Binary(op, ty, left, right) => {
                let (ty, a) = (self.known(*ty)?, self.now(left)?);
                let b = self.read(right)?;
                self.binary(*op, ty, &a, &b)?
            }
            Rvalue::MulAdd(_, ty, a, b, c) => {
                let ty = self.known(*ty)?;
                let (name, a, b, c) = (self.scalar(ty)?, self.now(a)?, self.now(b)?, self.now(c)?);
                let bits = if name == "float" { 32 } else { 64 };
                let it = self.set(&format!(
                    "call {name} @llvm.fma.f{bits}({name} {a}, {name} {b}, {name} {c})"
                ));
                Value { ty, kind: Kind::Now(it) }
            }
            Rvalue::Cast(from, to, source)
            | Rvalue::TruncatingCast(from, to, source)
            | Rvalue::RoundingCast(_, from, to, source) => {
                let (from, to, value) = (self.known(*from)?, self.known(*to)?, self.now(source)?);
                self.cast(from, to, &value, false)?
            }
            Rvalue::SaturatingCast(from, to, source) => {
                let (from, to, value) = (self.known(*from)?, self.known(*to)?, self.now(source)?);
                self.cast(from, to, &value, true)?
            }
            Rvalue::BitCast(from, to, source) => {
                let (from, ty, value) = (self.known(*from)?, self.known(*to)?, self.now(source)?);
                let (from, to) = (self.scalar(from)?, self.scalar(ty)?);
                Value { ty, kind: Kind::Now(self.set(&format!("bitcast {from} {value} to {to}"))) }
            }
            Rvalue::ChooseBits(format, source) => {
                let ty = self.number_of(Concrete::Float(*format));
                Value { ty, kind: Kind::Now(self.now(source)?) }
            }
            Rvalue::Construct(ty, variant, sources) => {
                let ty = self.known(*ty)?;
                return self.construct(ty, *variant, sources, target);
            }
            Rvalue::Extract(source, variant, index) => {
                let value = self.read(source)?;
                let (offset, ty) = match self.program.world.elements(value.ty) {
                    Some((element, _)) => (*index as u64 * self.size(element)?, element),
                    None => *self
                        .layout(value.ty)?
                        .variants
                        .get(*variant as usize)
                        .and_then(|it| it.get(*index as usize))
                        .ok_or("a value has no such field")?,
                };
                let Kind::Memory(pointer) = value.kind else {
                    return Ok(Some(Value { ty, kind: Kind::Undefined }));
                };
                let (pointer, align) = (self.moved(&pointer, offset), self.layout(ty)?.align.max(1));
                let value = self.load_at(&pointer, ty, align)?;
                // The field can overlap what it is copied to.
                match target {
                    Some(slot) if matches!(source, Operand::Copy(it) if self.locals[*it as usize].name == slot.name) => {
                        self.kept(value)?
                    }
                    _ => value,
                }
            }
            Rvalue::VariantOf(source) => {
                let value = self.read(source)?;
                let pointer = self.spill(&value)?;
                self.variant(&pointer, value.ty, false)?
            }
            Rvalue::Load(place) => {
                let at = self.place(place)?;
                self.load(&at)?
            }
            Rvalue::AddressOf(place) => {
                let at = self.place(place)?;
                let ty = self.number_of(Concrete::NonNull);
                Value { ty, kind: Kind::Now(at.pointer) }
            }
            Rvalue::VariantAt(place) => {
                let at = self.place(place)?;
                self.variant(&at.pointer, at.ty, at.is_unaligned)?
            }
            Rvalue::SizeOf(ty) => {
                let ty = self.known(*ty)?;
                let size = self.size(ty)?;
                self.word(size.to_string())
            }
            Rvalue::AlignOf(ty) => {
                let ty = self.known(*ty)?;
                let align = self.layout(ty)?.align;
                self.word(align.to_string())
            }
            Rvalue::SizeFrom(source) | Rvalue::AlignFrom(source) => {
                let is_align = matches!(rvalue, Rvalue::AlignFrom(_));
                let shape = self.table(source)?;
                let pointer = self.moved(&shape, if is_align { 8 } else { 0 });
                let it = self.set(&format!("load i64, ptr {pointer}, align 8, !invariant.load !0"));
                self.word(it)
            }
            Rvalue::ConstValue(index) => {
                let it = self.argument(*index)?;
                match *self.concrete(it) {
                    Concrete::Const(n) => self.word(n.to_string()),
                    _ => return Err("a type is not a number".into()),
                }
            }
            Rvalue::IsSame(left, right) => {
                if let (GenericArg::Known(a), GenericArg::Known(b)) = (left, right) {
                    let is_same = self.argument(*a)? == self.argument(*b)?;
                    self.boolean(is_same.to_string())
                } else {
                    let (a, b) = (self.table(left)?, self.table(right)?);
                    let it = self.set(&format!("icmp eq ptr {a}, {b}"));
                    self.boolean(it)
                }
            }
            Rvalue::FunctionPointer(callee) => {
                let ty = self.number_of(Concrete::NonNull);
                let slot = Slot { ty, name: self.slot(ty)? };
                let name = slot.name.clone();
                self.with_callee(callee, |emitter, callee| {
                    let pointer = match callee {
                        Callee::Known(number) => emitter.program.instances[number].symbol.clone(),
                        Callee::Pointer(it) => it,
                    };
                    emitter.line(&format!("store ptr {pointer}, ptr {name}"));
                    Ok(())
                })?;
                Value { ty, kind: Kind::Now(self.set(&format!("load ptr, ptr {}", slot.name))) }
            }
            Rvalue::CFunctionPointer(_) => return Err("calling Rattle from C is not supported".into()),
            Rvalue::TablePointer(index) => {
                let witness = self.argument(*index)?;
                let kind = Kind::Now(self.refer(Symbol::Table(witness))?);
                Value { ty: self.number_of(Concrete::NonNull), kind }
            }
            Rvalue::StaticPointer(id) => {
                let kind = Kind::Now(self.refer(Symbol::Static(*id))?);
                Value { ty: self.number_of(Concrete::NonNull), kind }
            }
            Rvalue::ThreadLocalPointer(id) => {
                let own = self.refer(Symbol::ThreadLocal(*id))?;
                let it = self.set(&format!("call ptr @llvm.threadlocal.address.p0(ptr {own})"));
                Value { ty: self.number_of(Concrete::NonNull), kind: Kind::Now(it) }
            }
            Rvalue::Intrinsic(intrinsic, sources) => {
                return self.intrinsic(intrinsic, sources, target);
            }
        };
        Ok(Some(value))
    }

    fn construct(
        &mut self,
        ty: C,
        variant: u32,
        sources: &[Operand],
        target: Option<&Slot>,
    ) -> Result<Option<Value>> {
        let layout = self.layout(ty)?;
        if layout.size == 0 {
            return Ok(Some(Value { ty, kind: Kind::Undefined }));
        }
        // A field can come from what the target holds now.
        let reads_target = target.is_none_or(|slot| {
            sources.iter().any(
                |it| matches!(it, Operand::Copy(it) if self.locals[*it as usize].name == slot.name),
            )
        });
        let pointer = match target {
            Some(slot) if !reads_target && slot.ty == ty => slot.name.clone(),
            _ => self.slot(ty)?,
        };
        let elements = self.program.world.elements(ty);
        for (index, source) in sources.iter().enumerate() {
            let value = self.read(source)?;
            let offset = match elements {
                Some((element, _)) => index as u64 * self.size(element)?,
                None => {
                    layout
                        .variants
                        .get(variant as usize)
                        .and_then(|it| it.get(index))
                        .ok_or("a type has no such field")?
                        .0
                }
            };
            let at = self.moved(&pointer, offset);
            let align = self.layout(value.ty)?.align.max(1);
            self.store_at(&at, &value, align)?;
        }
        if let Some(Some(tag)) = layout.tags.get(variant as usize) {
            let at = self.moved(&pointer, layout.tag_start);
            let bits = 8 * layout.tag_size;
            self.line(&format!("store i{bits} {tag}, ptr {at}, align {}", layout.tag_size));
        }
        if target.is_some_and(|it| it.name == pointer) {
            return Ok(None);
        }
        Ok(Some(Value { ty, kind: Kind::Memory(pointer) }))
    }

    fn variant(&mut self, pointer: &str, ty: C, is_unaligned: bool) -> Result<Value> {
        let layout = self.layout(ty)?;
        let u32_type = self.number_of(Concrete::Int(IntTy::U32));
        let give = |it: String| Value { ty: u32_type, kind: Kind::Now(it) };
        if layout.tag_size == 0 {
            return Ok(give(layout.untagged.unwrap_or(0).to_string()));
        }
        let class = format!("i{}", 8 * layout.tag_size);
        let at = self.moved(pointer, layout.tag_start);
        let align = if is_unaligned { 1 } else { layout.tag_size.min(layout.align) };
        let tag = self.set(&format!("load {class}, ptr {at}, align {align}"));
        let tags: Vec<(usize, u128)> =
            layout.tags.iter().enumerate().filter_map(|(at, it)| Some((at, (*it)?))).collect();
        let count = 1u128 << (8 * layout.tag_size);
        let Some(&(first, base)) = tags.first() else {
            return Ok(give(layout.untagged.unwrap_or(0).to_string()));
        };
        let base = (base + count - first as u128) % count;
        let are_in_order = tags.iter().all(|(at, tag)| (base + *at as u128) % count == *tag);
        if !are_in_order || tags.len() < 3 && layout.untagged.is_some() {
            // The last one needs no test, unless every other number stands for a variant too.
            let (mut found, rest) = match layout.untagged {
                Some(it) => (it.to_string(), &tags[..]),
                None => (tags[tags.len() - 1].0.to_string(), &tags[..tags.len() - 1]),
            };
            for (at, number) in rest {
                let is_this = self.set(&format!("icmp eq {class} {tag}, {number}"));
                found = self.set(&format!("select i1 {is_this}, i32 {at}, i32 {found}"));
            }
            return Ok(give(found));
        }
        let index = match base {
            0 => tag,
            _ => self.set(&format!("sub {class} {tag}, {base}")),
        };
        let resized = match layout.tag_size {
            4 => index.clone(),
            8 => self.set(&format!("trunc {class} {index} to i32")),
            _ => self.set(&format!("zext {class} {index} to i32")),
        };
        let Some(untagged) = layout.untagged else { return Ok(give(resized)) };
        let last = tags[tags.len() - 1].0;
        let distance = self.set(&format!("sub {class} {index}, {first}"));
        let is_tagged = self.set(&format!("icmp ule {class} {distance}, {}", last - first));
        Ok(give(self.set(&format!("select i1 {is_tagged}, i32 {resized}, i32 {untagged}"))))
    }

    fn unary(&mut self, op: UnaryOp, ty: C, a: &str) -> Result<Value> {
        let class = self.scalar(ty)?;
        let give = |ty: C, it: String| Ok(Value { ty, kind: Kind::Now(it) });
        if let Concrete::Float(format) | Concrete::MaybeNan(format) = *self.concrete(ty) {
            let suffix = if class == "float" { "f32" } else { "f64" };
            let name = match op {
                UnaryOp::Neg => {
                    let it = self.set(&format!("fneg {class} {a}"));
                    return give(ty, it);
                }
                UnaryOp::IsNan => {
                    let it = self.set(&format!("fcmp uno {class} {a}, 0.0"));
                    return Ok(self.boolean(it));
                }
                UnaryOp::Canonical => {
                    let is_nan = self.set(&format!("fcmp uno {class} {a}, 0.0"));
                    let bits = match format {
                        Format::Binary32 => 0x7fc0_0000,
                        Format::Binary64 => 0x7ff8_0000_0000_0000,
                    };
                    let nan = float_bits(format, bits);
                    let it = self.set(&format!("select i1 {is_nan}, {class} {nan}, {class} {a}"));
                    return give(self.number_of(Concrete::Float(format)), it);
                }
                UnaryOp::Abs(_) => "fabs",
                UnaryOp::Sqrt(_) => "sqrt",
                UnaryOp::ToWhole(_, how) => match how {
                    Rounding::TowardZero => "trunc",
                    Rounding::TowardNegative => "floor",
                    Rounding::TowardPositive => "ceil",
                    Rounding::TiesAway => "round",
                    Rounding::TiesEven => "roundeven",
                },
                _ => return Err(format!("{op:?} of a float")),
            };
            let it = self.set(&format!("call {class} @llvm.{name}.{suffix}({class} {a})"));
            return give(ty, it);
        }
        let it = match op {
            UnaryOp::Neg => self.set(&format!("sub {class} 0, {a}")),
            UnaryOp::Not if class == "i1" => self.set(&format!("xor i1 {a}, true")),
            UnaryOp::Not => self.set(&format!("xor {class} {a}, -1")),
            UnaryOp::Abs(Mode::Saturating) => {
                let negated =
                    self.set(&format!("call {class} @llvm.ssub.sat.{class}({class} 0, {class} {a})"));
                self.set(&format!("call {class} @llvm.smax.{class}({class} {a}, {class} {negated})"))
            }
            UnaryOp::Abs(_) => {
                self.set(&format!("call {class} @llvm.abs.{class}({class} {a}, i1 false)"))
            }
            UnaryOp::LeadingZeros => {
                self.set(&format!("call {class} @llvm.ctlz.{class}({class} {a}, i1 false)"))
            }
            UnaryOp::TrailingZeros => {
                self.set(&format!("call {class} @llvm.cttz.{class}({class} {a}, i1 false)"))
            }
            UnaryOp::CountOnes => self.set(&format!("call {class} @llvm.ctpop.{class}({class} {a})")),
            UnaryOp::SwapBytes if class == "i8" => a.to_string(),
            UnaryOp::SwapBytes => self.set(&format!("call {class} @llvm.bswap.{class}({class} {a})")),
            UnaryOp::ReverseBits => {
                self.set(&format!("call {class} @llvm.bitreverse.{class}({class} {a})"))
            }
            _ => return Err(format!("{op:?} of an integer")),
        };
        give(ty, it)
    }

    /// A shift's amount in the type of what it shifts, modulo the width.
    fn amount(&mut self, class: &str, by: &Value) -> Result<String> {
        let Kind::Now(amount) = &by.kind else { return Err("a shift has no amount".into()) };
        let from = self.integer(by.ty)?;
        let (own, wanted): (u32, u32) = (width(from), class[1..].parse().unwrap());
        let resized = match own.cmp(&wanted) {
            std::cmp::Ordering::Equal => amount.clone(),
            std::cmp::Ordering::Less => {
                let how = if is_signed(from) { "sext" } else { "zext" };
                self.set(&format!("{how} i{own} {amount} to {class}"))
            }
            std::cmp::Ordering::Greater => self.set(&format!("trunc i{own} {amount} to {class}")),
        };
        Ok(self.set(&format!("and {class} {resized}, {}", wanted - 1)))
    }

    fn binary(&mut self, op: BinaryOp, ty: C, a: &str, right: &Value) -> Result<Value> {
        let class = self.scalar(ty)?;
        let Kind::Now(b) = right.kind.clone() else { return Err("an operand has no value".into()) };
        let give = |it: String| Ok(Value { ty, kind: Kind::Now(it) });
        if let Concrete::Float(_) | Concrete::MaybeNan(_) = self.concrete(ty) {
            return self.float_binary(op, ty, class, a, &b);
        }
        let is_signed = matches!(self.concrete(ty), Concrete::Int(it) if is_signed(*it));
        let sign = if is_signed { "s" } else { "u" };
        let compare = match op {
            BinaryOp::Eq => "eq",
            BinaryOp::Ne => "ne",
            BinaryOp::Lt if is_signed => "slt",
            BinaryOp::Le if is_signed => "sle",
            BinaryOp::Gt if is_signed => "sgt",
            BinaryOp::Ge if is_signed => "sge",
            BinaryOp::Lt => "ult",
            BinaryOp::Le => "ule",
            BinaryOp::Gt => "ugt",
            BinaryOp::Ge => "uge",
            _ => "",
        };
        if !compare.is_empty() {
            let it = self.set(&format!("icmp {compare} {class} {a}, {b}"));
            return Ok(self.boolean(it));
        }
        if op == BinaryOp::ThreeWay {
            let (mut a, mut b, mut class) = (a.to_string(), b, class);
            if class == "ptr" {
                a = self.set(&format!("ptrtoint ptr {a} to i64"));
                b = self.set(&format!("ptrtoint ptr {b} to i64"));
                class = "i64";
            }
            let it =
                self.set(&format!("call i8 @llvm.{sign}cmp.i8.{class}({class} {a}, {class} {b})"));
            let ty = self.number_of(Concrete::Int(IntTy::I8));
            return Ok(Value { ty, kind: Kind::Now(it) });
        }
        let simple = |name: &str| format!("{name} {class} {a}, {b}");
        let named = |name: &str| {
            format!("call {class} @llvm.{sign}{name}.{class}({class} {a}, {class} {b})")
        };
        let text = match op {
            BinaryOp::Add(Mode::Saturating) => named("add.sat"),
            BinaryOp::Sub(Mode::Saturating) => named("sub.sat"),
            BinaryOp::Mul(Mode::Saturating) => {
                let pair = self.set(&format!(
                    "call {{ {class}, i1 }} @llvm.{sign}mul.with.overflow.{class}({class} {a}, {class} {b})"
                ));
                let product = self.set(&format!("extractvalue {{ {class}, i1 }} {pair}, 0"));
                let overflows = self.set(&format!("extractvalue {{ {class}, i1 }} {pair}, 1"));
                let limit = if is_signed {
                    let bits: u32 = class[1..].parse().unwrap();
                    let signs = self.set(&format!("xor {class} {a}, {b}"));
                    let filled = self.set(&format!("ashr {class} {signs}, {}", bits - 1));
                    self.set(&format!("xor {class} {filled}, {}", i128::MAX >> (128 - bits)))
                } else {
                    "-1".into()
                };
                format!("select i1 {overflows}, {class} {limit}, {class} {product}")
            }
            BinaryOp::Add(_) => simple("add"),
            BinaryOp::Sub(_) => simple("sub"),
            BinaryOp::Mul(_) => simple("mul"),
            BinaryOp::Div(mode) | BinaryOp::Rem(mode) => {
                let is_rem = matches!(op, BinaryOp::Rem(_));
                let name = if is_rem { "rem" } else { "div" };
                if !is_signed || mode == Mode::Strict {
                    simple(&format!("{sign}{name}"))
                } else {
                    // `MIN / -1` overflows, and LLVM leaves it undefined.
                    let is_special = self.set(&format!("icmp eq {class} {b}, -1"));
                    let safe =
                        self.set(&format!("select i1 {is_special}, {class} 1, {class} {b}"));
                    let usual = self.set(&format!("s{name} {class} {a}, {safe}"));
                    let special = if is_rem {
                        "0".into()
                    } else if mode == Mode::Wrapping {
                        self.set(&format!("sub {class} 0, {a}"))
                    } else {
                        self.set(&format!(
                            "call {class} @llvm.ssub.sat.{class}({class} 0, {class} {a})"
                        ))
                    };
                    format!("select i1 {is_special}, {class} {special}, {class} {usual}")
                }
            }
            BinaryOp::Min(_) => named("min"),
            BinaryOp::Max(_) => named("max"),
            BinaryOp::BitAnd => simple("and"),
            BinaryOp::BitOr => simple("or"),
            BinaryOp::BitXor => simple("xor"),
            BinaryOp::BitNand => {
                let both = self.set(&simple("and"));
                format!("xor {class} {both}, {}", if class == "i1" { "true" } else { "-1" })
            }
            BinaryOp::Shl(_) => {
                let by = self.amount(class, right)?;
                format!("shl {class} {a}, {by}")
            }
            BinaryOp::Shr(_) => {
                let by = self.amount(class, right)?;
                format!("{} {class} {a}, {by}", if is_signed { "ashr" } else { "lshr" })
            }
            BinaryOp::RotateLeft | BinaryOp::RotateRight => {
                let by = self.amount(class, right)?;
                let way = if op == BinaryOp::RotateLeft { "l" } else { "r" };
                format!(
                    "call {class} @llvm.fsh{way}.{class}({class} {a}, {class} {a}, {class} {by})"
                )
            }
            _ => return Err(format!("{op:?} of `{class}`")),
        };
        let it = self.set(&text);
        give(it)
    }

    fn float_binary(&mut self, op: BinaryOp, ty: C, class: &str, a: &str, b: &str) -> Result<Value> {
        let compare = match op {
            BinaryOp::Eq => "oeq",
            BinaryOp::Ne => "une",
            BinaryOp::Lt => "olt",
            BinaryOp::Le => "ole",
            BinaryOp::Gt => "ogt",
            BinaryOp::Ge => "oge",
            _ => "",
        };
        if !compare.is_empty() {
            let it = self.set(&format!("fcmp {compare} {class} {a}, {b}"));
            return Ok(self.boolean(it));
        }
        let suffix = if class == "float" { "f32" } else { "f64" };
        let simple = |name: &str| format!("{name} {class} {a}, {b}");
        let named =
            |name: &str| format!("call {class} @llvm.{name}.{suffix}({class} {a}, {class} {b})");
        let text = match op {
            BinaryOp::Add(_) => simple("fadd"),
            BinaryOp::Sub(_) => simple("fsub"),
            BinaryOp::Mul(_) => simple("fmul"),
            BinaryOp::Div(_) => simple("fdiv"),
            BinaryOp::Rem(_) => simple("frem"),
            BinaryOp::Minimum(_) => named("minimum"),
            BinaryOp::Maximum(_) => named("maximum"),
            BinaryOp::CopySign => named("copysign"),
            BinaryOp::Min(_) | BinaryOp::Max(_) => {
                let is_nan = self.set(&format!("fcmp uno {class} {a}, 0.0"));
                let (x, y) = if matches!(op, BinaryOp::Min(_)) { (b, a) } else { (a, b) };
                let is_better = self.set(&format!("fcmp olt {class} {x}, {y}"));
                let takes_second = self.set(&format!("or i1 {is_nan}, {is_better}"));
                format!("select i1 {takes_second}, {class} {b}, {class} {a}")
            }
            _ => return Err(format!("{op:?} of a float")),
        };
        Ok(Value { ty, kind: Kind::Now(self.set(&text)) })
    }

    fn cast(&mut self, from: C, to: C, a: &str, saturates: bool) -> Result<Value> {
        let (old, new) = (self.scalar(from)?, self.scalar(to)?);
        let is_float = |it: &str| it == "float" || it == "double";
        let signed = |emitter: &Self, ty: C| matches!(emitter.concrete(ty), Concrete::Int(it) if is_signed(*it));
        let (from_sign, to_sign) = (signed(self, from), signed(self, to));
        let give = |it: String| Ok(Value { ty: to, kind: Kind::Now(it) });
        let text = match (is_float(old), is_float(new)) {
            (true, true) if old == new => return give(a.to_string()),
            (true, true) if new == "double" => format!("fpext float {a} to double"),
            (true, true) => format!("fptrunc double {a} to float"),
            (false, true) => format!("{}itofp {old} {a} to {new}", if from_sign { "s" } else { "u" }),
            (true, false) => {
                let (sign, suffix) =
                    (if to_sign { "s" } else { "u" }, if old == "float" { "f32" } else { "f64" });
                format!("call {new} @llvm.fpto{sign}i.sat.{new}.{suffix}({old} {a})")
            }
            (false, false) => {
                let (own, wanted): (u32, u32) =
                    match (old[1..].parse(), new[1..].parse()) {
                        (Ok(own), Ok(wanted)) => (own, wanted),
                        _ => return Err(format!("a cast from `{old}` to `{new}`")),
                    };
                let extend = if from_sign { "sext" } else { "zext" };
                if saturates {
                    let bits = own.max(wanted) + 2;
                    let wide = self.set(&format!("{extend} {old} {a} to i{bits}"));
                    // The limits are shifted into place, since one can need 128 bits.
                    let one = format!("i{bits} 1");
                    let (low, high) = if to_sign {
                        let limit = self.set(&format!("shl {one}, {}", wanted - 1));
                        let low = self.set(&format!("sub i{bits} 0, {limit}"));
                        (low, self.set(&format!("sub i{bits} {limit}, 1")))
                    } else {
                        let limit = self.set(&format!("shl {one}, {wanted}"));
                        ("0".into(), self.set(&format!("sub i{bits} {limit}, 1")))
                    };
                    let it = self.set(&format!(
                        "call i{bits} @llvm.smax.i{bits}(i{bits} {wide}, i{bits} {low})"
                    ));
                    let it = self.set(&format!(
                        "call i{bits} @llvm.smin.i{bits}(i{bits} {it}, i{bits} {high})"
                    ));
                    format!("trunc i{bits} {it} to {new}")
                } else if own == wanted {
                    return give(a.to_string());
                } else if own < wanted {
                    format!("{extend} {old} {a} to {new}")
                } else {
                    format!("trunc {old} {a} to {new}")
                }
            }
        };
        let it = self.set(&text);
        give(it)
    }

    // ---- Intrinsics

    fn order(order: Ordering, usual: &'static str) -> &'static str {
        if order == Ordering::SeqCst { "seq_cst" } else { usual }
    }

    /// The form in which an atomic has this type, and its size.
    fn atomic(&mut self, ty: C) -> Result<(&'static str, u64)> {
        let class = self.scalar(ty)?;
        Ok((if class == "i1" { "i8" } else { class }, self.size(ty)?))
    }

    fn to_atomic(&mut self, ty: C, value: &str) -> Result<String> {
        Ok(match self.scalar(ty)? {
            "i1" => self.set(&format!("zext i1 {value} to i8")),
            _ => value.to_string(),
        })
    }

    fn from_atomic(&mut self, ty: C, value: String) -> Result<Value> {
        let it = match self.scalar(ty)? {
            "i1" => self.set(&format!("trunc i8 {value} to i1")),
            _ => value,
        };
        Ok(Value { ty, kind: Kind::Now(it) })
    }

    fn intrinsic(
        &mut self,
        intrinsic: &Intrinsic,
        sources: &[Operand],
        target: Option<&Slot>,
    ) -> Result<Option<Value>> {
        let nothing = Value { ty: self.number_of(Concrete::Unit), kind: Kind::Undefined };
        let pointer_type = self.number_of(Concrete::RawPointer);
        let pointer = |it: String| Value { ty: pointer_type, kind: Kind::Now(it) };
        let count = |wanted: usize| {
            if sources.len() == wanted { Ok(()) } else { Err(format!("{intrinsic:?} has the wrong operands")) }
        };
        let value = match intrinsic {
            Intrinsic::Wide(op, pair) => {
                let pair = self.known(*pair)?;
                self.wide(*op, pair, sources)?
            }
            Intrinsic::FunnelShl | Intrinsic::FunnelShr => {
                count(3)?;
                let high = self.read(&sources[0])?;
                let class = self.scalar(high.ty)?;
                let (high_bits, low) = (self.now(&sources[0])?, self.now(&sources[1])?);
                let by = self.read(&sources[2])?;
                let by = self.amount(class, &by)?;
                let way = if matches!(intrinsic, Intrinsic::FunnelShl) { "l" } else { "r" };
                let it = self.set(&format!(
                    "call {class} @llvm.fsh{way}.{class}({class} {high_bits}, {class} {low}, {class} {by})"
                ));
                Value { ty: high.ty, kind: Kind::Now(it) }
            }
            Intrinsic::Select(ty) => {
                count(3)?;
                let ty = self.known(*ty)?;
                let condition = self.now(&sources[0])?;
                let (a, b) = (self.read(&sources[1])?, self.read(&sources[2])?);
                match (&a.kind, &b.kind, self.program.class(ty)?) {
                    (_, _, Class::Nothing) => nothing,
                    (Kind::Now(a), Kind::Now(b), Class::Scalar(class)) => {
                        let it =
                            self.set(&format!("select i1 {condition}, {class} {a}, {class} {b}"));
                        Value { ty, kind: Kind::Now(it) }
                    }
                    _ => {
                        let (a, b) = (self.spill(&a)?, self.spill(&b)?);
                        let it = self.set(&format!("select i1 {condition}, ptr {a}, ptr {b}"));
                        // The target may be one of them.
                        self.kept(Value { ty, kind: Kind::Memory(it) })?
                    }
                }
            }
            Intrinsic::Repeat(ty) => {
                count(1)?;
                let ty = self.known(*ty)?;
                let value = self.read(&sources[0])?;
                self.repeat(ty, &value)?
            }
            Intrinsic::BlackBox(_) => {
                count(1)?;
                self.read(&sources[0])?
            }
            Intrinsic::Transmute(_, to) => {
                count(1)?;
                let to = self.known(*to)?;
                let value = self.read(&sources[0])?;
                if self.size(value.ty)? != self.size(to)? {
                    return Err("a transmute changes the size".into());
                }
                if matches!(value.kind, Kind::Undefined) {
                    // The bytes can be anything, but LLVM needs some value.
                    match self.program.class(to)? {
                        Class::Scalar(class) => {
                            Value { ty: to, kind: Kind::Now(self.set(&format!("freeze {class} undef"))) }
                        }
                        _ => Value { ty: to, kind: Kind::Undefined },
                    }
                } else if self.program.class(to)? == self.program.class(value.ty)? {
                    Value { ty: to, ..value }
                } else {
                    let at = self.spill(&value)?;
                    self.load_at(&at, to, 1)?
                }
            }
            Intrinsic::Prefetch => nothing,
            Intrinsic::SpinLoop => {
                self.line("call void @llvm.aarch64.hint(i32 1)");
                nothing
            }
            Intrinsic::Offset => {
                count(2)?;
                let (base, by) = (self.read(&sources[0])?, self.now(&sources[1])?);
                let it = self.now(&sources[0])?;
                let it = self.set(&format!("getelementptr i8, ptr {it}, i64 {by}"));
                Value { ty: base.ty, kind: Kind::Now(it) }
            }
            Intrinsic::Distance => {
                count(2)?;
                let (to, from) = (self.now(&sources[0])?, self.now(&sources[1])?);
                let to = self.set(&format!("ptrtoint ptr {to} to i64"));
                let from = self.set(&format!("ptrtoint ptr {from} to i64"));
                let it = self.set(&format!("sub i64 {to}, {from}"));
                Value { ty: self.number_of(Concrete::Int(IntTy::I64)), kind: Kind::Now(it) }
            }
            Intrinsic::Addr | Intrinsic::ExposeProvenance => {
                count(1)?;
                let it = self.now(&sources[0])?;
                let it = self.set(&format!("ptrtoint ptr {it} to i64"));
                self.word(it)
            }
            Intrinsic::WithAddr => {
                count(2)?;
                let (base, address) = (self.now(&sources[0])?, self.now(&sources[1])?);
                let old = self.set(&format!("ptrtoint ptr {base} to i64"));
                let by = self.set(&format!("sub i64 {address}, {old}"));
                let it = self.set(&format!("getelementptr i8, ptr {base}, i64 {by}"));
                pointer(it)
            }
            Intrinsic::WithExposedProvenance => {
                count(1)?;
                let it = self.now(&sources[0])?;
                let it = self.set(&format!("inttoptr i64 {it} to ptr"));
                pointer(it)
            }
            Intrinsic::MapPages => {
                count(1)?;
                let size = self.now(&sources[0])?;
                let map_pages = self.runtime("map_pages")?;
                let it = self.set(&format!("call noalias ptr {map_pages}(i64 {size})"));
                pointer(it)
            }
            Intrinsic::UnmapPages => {
                count(2)?;
                let (at, size) = (self.now(&sources[0])?, self.now(&sources[1])?);
                let unmap_pages = self.runtime("unmap_pages")?;
                self.line(&format!("call void {unmap_pages}(ptr {at}, i64 {size})"));
                nothing
            }
            Intrinsic::RemapPages => {
                count(3)?;
                let (at, old, new) =
                    (self.now(&sources[0])?, self.now(&sources[1])?, self.now(&sources[2])?);
                let remap_pages = self.runtime("remap_pages")?;
                let it =
                    self.set(&format!("call ptr {remap_pages}(ptr {at}, i64 {old}, i64 {new})"));
                pointer(it)
            }
            Intrinsic::AtomicLoad(order, ty) => {
                count(1)?;
                let ty = self.known(*ty)?;
                let ((class, size), at) = (self.atomic(ty)?, self.now(&sources[0])?);
                let order = Self::order(*order, "acquire");
                let it = self.set(&format!("load atomic {class}, ptr {at} {order}, align {size}"));
                self.from_atomic(ty, it)?
            }
            Intrinsic::AtomicStore(order, ty) => {
                count(2)?;
                let ty = self.known(*ty)?;
                let ((class, size), at) = (self.atomic(ty)?, self.now(&sources[0])?);
                let value = self.now(&sources[1])?;
                let value = self.to_atomic(ty, &value)?;
                let order = Self::order(*order, "release");
                self.line(&format!("store atomic {class} {value}, ptr {at} {order}, align {size}"));
                nothing
            }
            Intrinsic::Swap(order, ty) => {
                count(2)?;
                let ty = self.known(*ty)?;
                let ((class, size), at) = (self.atomic(ty)?, self.now(&sources[0])?);
                let value = self.now(&sources[1])?;
                let value = self.to_atomic(ty, &value)?;
                let order = Self::order(*order, "acq_rel");
                let it = self.set(&format!(
                    "atomicrmw xchg ptr {at}, {class} {value} {order}, align {size}"
                ));
                self.from_atomic(ty, it)?
            }
            Intrinsic::CompareExchange(order, ty) => {
                count(3)?;
                let ty = self.known(*ty)?;
                let ((class, size), at) = (self.atomic(ty)?, self.now(&sources[0])?);
                let (old, new) = (self.now(&sources[1])?, self.now(&sources[2])?);
                let (old, new) = (self.to_atomic(ty, &old)?, self.to_atomic(ty, &new)?);
                let (on_swap, on_failure) =
                    (Self::order(*order, "acq_rel"), Self::order(*order, "acquire"));
                let pair = self.set(&format!(
                    "cmpxchg ptr {at}, {class} {old}, {class} {new} {on_swap} {on_failure}, align {size}"
                ));
                let it = self.set(&format!("extractvalue {{ {class}, i1 }} {pair}, 0"));
                self.from_atomic(ty, it)?
            }
            Intrinsic::Fetch(op, order, ty) => {
                count(2)?;
                let ty = self.known(*ty)?;
                let ((class, size), at) = (self.atomic(ty)?, self.now(&sources[0])?);
                let is_signed = matches!(self.concrete(ty), Concrete::Int(it) if is_signed(*it));
                let name = match op {
                    BinaryOp::Add(_) => "add",
                    BinaryOp::Sub(_) => "sub",
                    BinaryOp::BitAnd => "and",
                    BinaryOp::BitOr => "or",
                    BinaryOp::BitXor => "xor",
                    BinaryOp::BitNand if class != "i8" || self.scalar(ty)? != "i1" => "nand",
                    BinaryOp::Min(_) => if is_signed { "min" } else { "umin" },
                    BinaryOp::Max(_) => if is_signed { "max" } else { "umax" },
                    _ => return Err(format!("an atomic {op:?}")),
                };
                let value = self.now(&sources[1])?;
                let order = Self::order(*order, "acq_rel");
                if class == "ptr" {
                    // The operand is a number, and the result is the old pointer.
                    let old = self.set(&format!(
                        "atomicrmw {name} ptr {at}, i64 {value} {order}, align 8"
                    ));
                    Value { ty, kind: Kind::Now(self.set(&format!("inttoptr i64 {old} to ptr"))) }
                } else {
                    let value = self.to_atomic(ty, &value)?;
                    let it = self.set(&format!(
                        "atomicrmw {name} ptr {at}, {class} {value} {order}, align {size}"
                    ));
                    self.from_atomic(ty, it)?
                }
            }
            Intrinsic::Fence => {
                self.line("fence seq_cst");
                nothing
            }
            Intrinsic::Spawn => {
                count(3)?;
                let (entry, argument, size) =
                    (self.now(&sources[0])?, self.now(&sources[1])?, self.now(&sources[2])?);
                let spawn = self.runtime("spawn")?;
                let it = self.set(&format!(
                    "call zeroext i1 {spawn}(ptr {entry}, ptr {argument}, i64 {size})"
                ));
                self.boolean(it)
            }
            Intrinsic::Wait => {
                let (word, expected) = match sources {
                    [word, expected] | [word, expected, _] => (self.now(word)?, self.now(expected)?),
                    _ => return Err("a wait has the wrong operands".into()),
                };
                let (has_timeout, time) = match sources.get(2) {
                    Some(it) => (1, self.now(it)?),
                    None => (0, "0".into()),
                };
                let wait = self.runtime("wait")?;
                self.line(&format!(
                    "call void {wait}(ptr {word}, i32 {expected}, i32 {has_timeout}, i64 {time})"
                ));
                nothing
            }
            Intrinsic::Wake => {
                let word = self.now(sources.first().ok_or("a wake has no word")?)?;
                let number = match sources.get(1) {
                    Some(it) => self.now(it)?,
                    None => "-1".into(),
                };
                let wake = self.runtime("wake")?;
                self.line(&format!("call void {wake}(ptr {word}, i32 {number})"));
                nothing
            }
            Intrinsic::SystemCall(CallName(name)) => {
                let ty = self.number_of(Concrete::Int(IntTy::I64));
                if let Some(name) = name.strip_prefix("rattle!") {
                    let it = self.own_call(name)?;
                    return Ok(Some(Value { ty, kind: Kind::Now(it) }));
                }
                let import = name.split_once('!').map(|(_, function)| function);
                if name == "report" {
                    let (at, size) = match sources {
                        [at, size] => (self.now(at)?, self.now(size)?),
                        _ => return Err("a report has the wrong operands".into()),
                    };
                    let report = self.runtime("report")?;
                    let it = self.set(&format!("call i64 {report}(ptr {at}, i64 {size})"));
                    return Ok(Some(Value { ty, kind: Kind::Now(it) }));
                }
                if import.is_none() && !SYSTEM_CALLS.contains(&name.as_str()) {
                    return Ok(Some(Value { ty, kind: Kind::Now("-38".into()) }));
                }
                let mut arguments = Vec::new();
                for source in sources {
                    let value = self.read(source)?;
                    let it = self.now(source)?;
                    let it = match self.scalar(value.ty)? {
                        "i64" => it,
                        "ptr" => self.set(&format!("ptrtoint ptr {it} to i64")),
                        class => {
                            let how = if is_signed(self.integer(value.ty)?) { "sext" } else { "zext" };
                            self.set(&format!("{how} {class} {it} to i64"))
                        }
                    };
                    arguments.push(format!("i64 {it}"));
                }
                let it = if let Some(function) = import {
                    // The registers for arguments. Windows would take a ninth from the stack.
                    if arguments.len() > 8 {
                        return Err(format!("`{name}` takes more than eight arguments"));
                    }
                    // `declare_called` looks for the comment.
                    self.set(&format!("call i64 @{function}({}) ; import", arguments.join(", ")))
                } else {
                    arguments.resize(6, "i64 0".into());
                    self.set(&format!("call i64 @rattle_sys_{name}({})", arguments.join(", ")))
                };
                Value { ty, kind: Kind::Now(it) }
            }
        };
        let _ = target;
        Ok(Some(value))
    }

    fn repeat(&mut self, ty: C, value: &Value) -> Result<Value> {
        let (element, count) =
            self.program.world.elements(ty).ok_or("only an array repeats a value")?;
        let total = self.size(ty)?;
        if total == 0 || matches!(value.kind, Kind::Undefined) {
            return Ok(Value { ty, kind: Kind::Undefined });
        }
        let layout = self.layout(element)?;
        let array = self.slot(ty)?;
        let fill = match &value.kind {
            Kind::Now(it) if it == "0" || it == "null" || it == "false" => Some("0".to_string()),
            Kind::Now(it) if layout.size == 1 => Some(match self.scalar(element)? {
                "i1" => self.set(&format!("zext i1 {it} to i8")),
                _ => it.clone(),
            }),
            _ => None,
        };
        if let Some(byte) = fill {
            self.line(&format!(
                "call void @llvm.memset.p0.i64(ptr {array}, i8 {byte}, i64 {total}, i1 false)"
            ));
            return Ok(Value { ty, kind: Kind::Memory(array) });
        }
        // The index has a slot of its own, like any local.
        let index = self.name("%s");
        writeln!(self.slots, "  {index} = alloca i64, align 8").unwrap();
        self.line(&format!("store i64 0, ptr {index}"));
        let (next, end) = (self.name("fill"), self.name("filled"));
        self.go(&next);
        self.open(&next);
        let at = self.set(&format!("load i64, ptr {index}"));
        let place =
            self.set(&format!("getelementptr [{} x i8], ptr {array}, i64 {at}", layout.size));
        self.store_at(&place, value, layout.align.max(1))?;
        let after = self.set(&format!("add i64 {at}, 1"));
        self.line(&format!("store i64 {after}, ptr {index}"));
        let is_last = self.set(&format!("icmp eq i64 {after}, {count}"));
        self.end(&format!("br i1 {is_last}, label %{end}, label %{next}"));
        self.open(&end);
        Ok(Value { ty, kind: Kind::Memory(array) })
    }

    fn wide(&mut self, op: WideOp, pair: C, sources: &[Operand]) -> Result<Value> {
        let first = self.read(sources.first().ok_or("a wide operator has no operands")?)?;
        let own = self.integer(first.ty)?;
        let (bits, is_signed) = (width(own), is_signed(own));
        let mut numbers = Vec::new();
        for source in sources {
            numbers.push(self.now_of(source)?);
        }
        let extend = if is_signed { "sext" } else { "zext" };
        let (first, second) = match op {
            WideOp::OverflowingAdd | WideOp::OverflowingSub | WideOp::OverflowingMul => {
                let name = match op {
                    WideOp::OverflowingAdd => "add",
                    WideOp::OverflowingSub => "sub",
                    _ => "mul",
                };
                let sign = if is_signed { "s" } else { "u" };
                let step = |emitter: &mut Self, a: &str, b: &str| {
                    let pair = emitter.set(&format!(
                        "call {{ i{bits}, i1 }} @llvm.{sign}{name}.with.overflow.i{bits}(i{bits} {a}, i{bits} {b})"
                    ));
                    let it = emitter.set(&format!("extractvalue {{ i{bits}, i1 }} {pair}, 0"));
                    (it, emitter.set(&format!("extractvalue {{ i{bits}, i1 }} {pair}, 1")))
                };
                let (mut it, mut overflows) = step(self, &numbers[0].0, &numbers[1].0);
                if let Some((carry, _)) = numbers.get(2) {
                    let carry = self.set(&format!("zext i1 {carry} to i{bits}"));
                    let (last, more) = step(self, &it, &carry);
                    // Of two signed overflows, the second undoes the first.
                    let how = if is_signed { "xor" } else { "or" };
                    overflows = self.set(&format!("{how} i1 {overflows}, {more}"));
                    it = last;
                }
                (it, overflows)
            }
            WideOp::WideningMul => {
                let double = 2 * bits;
                let mut wide = Vec::new();
                for (it, _) in &numbers {
                    wide.push(self.set(&format!("{extend} i{bits} {it} to i{double}")));
                }
                let mut total = self.set(&format!("mul i{double} {}, {}", wide[0], wide[1]));
                for more in &wide[2..] {
                    total = self.set(&format!("add i{double} {total}, {more}"));
                }
                let low = self.set(&format!("trunc i{double} {total} to i{bits}"));
                let high = self.set(&format!("lshr i{double} {total}, {bits}"));
                (low, self.set(&format!("trunc i{double} {high} to i{bits}")))
            }
            WideOp::WideningCarrylessMul => return Err("a carryless product".into()),
        };
        let layout = self.layout(pair)?;
        let slot = self.slot(pair)?;
        for (index, it) in [first, second].into_iter().enumerate() {
            let (offset, ty) = layout.variants[0][index];
            let at = self.moved(&slot, offset);
            let align = self.layout(ty)?.align.max(1);
            self.store_at(&at, &Value { ty, kind: Kind::Now(it) }, align)?;
        }
        Ok(Value { ty: pair, kind: Kind::Memory(slot) })
    }

    // ---- Vectors, one lane at a time

    fn in_lane<T>(
        &mut self,
        count: u32,
        lane: u32,
        run: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.lane = Some((count, lane.to_string()));
        let result = run(self);
        self.lane = None;
        result
    }

    fn vector_of(&mut self, operand: &Operand) -> Result<(String, C, u32)> {
        let value = self.read(operand)?;
        let Concrete::Simd(lane, count) = *self.concrete(value.ty) else {
            return Err("an operand is not a vector".into());
        };
        let pointer = self.spill(&value)?;
        Ok((pointer, lane, count))
    }

    fn top_bit(&mut self, value: &Value) -> Result<String> {
        let Kind::Now(it) = &value.kind else { return Err("a lane has no value".into()) };
        Ok(match self.scalar(value.ty)? {
            "i1" => it.clone(),
            class => self.set(&format!("icmp slt {class} {it}, 0")),
        })
    }

    fn is_active(&mut self, mask: &Mask, count: u32, lane: u32) -> Result<String> {
        match mask {
            Mask::TrueLanes(source) | Mask::TopBits(source) => {
                let value = self.in_lane(count, lane, |it| it.read(source))?;
                self.top_bit(&value)
            }
            Mask::SetBits(source) => {
                let (bits, class) = self.now_of(source)?;
                let it = self.set(&format!("lshr {class} {bits}, {lane}"));
                Ok(self.set(&format!("trunc {class} {it} to i1")))
            }
            Mask::FirstLanes(source) => {
                let (active, class) = self.now_of(source)?;
                Ok(self.set(&format!("icmp ugt {class} {active}, {lane}")))
            }
        }
    }

    /// A lane's index as an `i64`, and whether it is within bounds.
    fn index(&mut self, operand: &Operand, bound: u32) -> Result<(String, String)> {
        let (it, class) = self.now_of(operand)?;
        let it = match class {
            "i64" => it,
            _ => self.set(&format!("zext {class} {it} to i64")),
        };
        let is_inside = self.set(&format!("icmp ult i64 {it}, {bound}"));
        Ok((it, is_inside))
    }

    fn vector(&mut self, target: Local, operation: &VectorOp) -> Result<()> {
        let slot = self.locals.get(target as usize).ok_or("no local has this number")?.clone();
        match operation {
            VectorOp::FromArray(source) | VectorOp::ToArray(source) | VectorOp::Reinterpret(source) => {
                let value = self.read(source)?;
                return self.write_slot(&slot, value);
            }
            VectorOp::Fold(op, start, source) => {
                let (pointer, lane, count) = self.vector_of(source)?;
                let mut total = self.read(start)?;
                for index in 0..count {
                    let next = self.element(&pointer, lane, &index.to_string())?;
                    let Kind::Now(so_far) = &total.kind else {
                        return Err("a fold has no start".into());
                    };
                    total = self.binary(*op, total.ty, &so_far.clone(), &next)?;
                }
                return self.write_slot(&slot, total);
            }
            VectorOp::GetLane(source, index) => {
                let (pointer, lane, _) = self.vector_of(source)?;
                let (index, _) = self.index(index, u32::MAX)?;
                let value = self.element(&pointer, lane, &index)?;
                return self.write_slot(&slot, value);
            }
            VectorOp::SetLane(source, index, new) => {
                let (pointer, lane, _) = self.vector_of(source)?;
                let (index, _) = self.index(index, u32::MAX)?;
                let (value, size) = (self.read(new)?, self.size(lane)?);
                let total = self.size(slot.ty)?;
                self.copy_bytes(&slot.name, &pointer, total);
                let at = self.set(&format!(
                    "getelementptr [{size} x i8], ptr {}, i64 {index}",
                    slot.name
                ));
                return self.store_at(&at, &value, size);
            }
            VectorOp::ToBitmask(source) => {
                let (pointer, lane, count) = self.vector_of(source)?;
                let mut bits = String::from("0");
                for index in 0..count {
                    let value = self.element(&pointer, lane, &index.to_string())?;
                    let bit = self.top_bit(&value)?;
                    let bit = self.set(&format!("zext i1 {bit} to i64"));
                    let bit = self.set(&format!("shl i64 {bit}, {index}"));
                    bits = self.set(&format!("or i64 {bits}, {bit}"));
                }
                let value = self.word(bits);
                return self.write_slot(&slot, value);
            }
            VectorOp::MaskedStore(mask, pointer, source) | VectorOp::Scatter(mask, pointer, source) => {
                let is_scattered = matches!(operation, VectorOp::Scatter(..));
                let (from, lane, count) = self.vector_of(source)?;
                let size = self.size(lane)?;
                for index in 0..count {
                    let is_active = self.is_active(mask, count, index)?;
                    let (then, end) = (self.name("active"), self.name("end"));
                    self.end(&format!("br i1 {is_active}, label %{then}, label %{end}"));
                    self.open(&then);
                    let at = self.lane_pointer(is_scattered, pointer, count, index, size)?;
                    let value = self.element(&from, lane, &index.to_string())?;
                    self.store_at(&at, &value, size)?;
                    self.go(&end);
                    self.open(&end);
                }
                return Ok(());
            }
            VectorOp::Sha256Rounds(..) | VectorOp::Sha256Schedule(_) => {
                return Err("SHA-256 instructions".into());
            }
            _ => {}
        }

        // The rest make a vector. It is built apart, since the operands can be in the target.
        let Concrete::Simd(lane, count) = *self.concrete(slot.ty) else {
            return Err("the target is not a vector".into());
        };
        let (size, made) = (self.size(lane)?, self.slot(slot.ty)?);
        for index in 0..count {
            let at = self.moved(&made, index as u64 * size);
            let value = match operation {
                VectorOp::EachLane(rvalue) => {
                    self.in_lane(count, index, |it| it.rvalue(rvalue, None))?
                        .ok_or("a lane has no value")?
                }
                VectorOp::AllOnesIf(test) => {
                    let holds = self
                        .in_lane(count, index, |it| it.rvalue(test, None))?
                        .ok_or("a lane has no value")?;
                    let Kind::Now(holds) = holds.kind else { return Err("a lane has no value".into()) };
                    let class = self.scalar(lane)?;
                    let it = self.set(&format!("sext i1 {holds} to {class}"));
                    Value { ty: lane, kind: Kind::Now(it) }
                }
                VectorOp::LaneIndices => Value { ty: lane, kind: Kind::Now(index.to_string()) },
                VectorOp::Select(mask, on_true, on_false) => {
                    let is_active = self.is_active(mask, count, index)?;
                    let class = self.scalar(lane)?;
                    let a = self.in_lane(count, index, |it| it.now(on_true))?;
                    let b = self.in_lane(count, index, |it| it.now(on_false))?;
                    let it = self.set(&format!("select i1 {is_active}, {class} {a}, {class} {b}"));
                    Value { ty: lane, kind: Kind::Now(it) }
                }
                VectorOp::ToBools(mask) => {
                    let it = self.is_active(mask, count, index)?;
                    self.boolean(it)
                }
                VectorOp::Shuffle(first, second, indices) => {
                    let which = *indices.get(index as usize).ok_or("a shuffle lacks an index")?;
                    let (a, own, length) = self.vector_of(first)?;
                    let (from, which) = if which < length {
                        (a, which)
                    } else {
                        (self.vector_of(second)?.0, which - length)
                    };
                    self.element(&from, own, &which.to_string())?
                }
                VectorOp::ShuffleBy(first, second, indices) => {
                    let ((a, own, length), (b, ..)) =
                        (self.vector_of(first)?, self.vector_of(second)?);
                    let (which, is_first) =
                        self.in_lane(count, index, |it| it.index(indices, length))?;
                    let from = self.set(&format!("select i1 {is_first}, ptr {a}, ptr {b}"));
                    let which = self.set(&format!("urem i64 {which}, {length}"));
                    self.element(&from, own, &which)?
                }
                VectorOp::Swizzle(block, table, indices) => {
                    let (from, own, length) = self.vector_of(table)?;
                    let bound = block.unwrap_or(length);
                    let (which, is_inside) =
                        self.in_lane(count, index, |it| it.index(indices, bound))?;
                    let start = block.map_or(0, |it| index / it * it);
                    let safe = self.set(&format!("select i1 {is_inside}, i64 {which}, i64 0"));
                    let safe = self.set(&format!("add i64 {safe}, {start}"));
                    let value = self.element(&from, own, &safe)?;
                    let Kind::Now(it) = value.kind else { return Err("a lane has no value".into()) };
                    let class = self.scalar(own)?;
                    let it = self.set(&format!("select i1 {is_inside}, {class} {it}, {class} 0"));
                    Value { ty: own, kind: Kind::Now(it) }
                }
                VectorOp::MaskedLoad(mask, pointer, fallback) | VectorOp::Gather(mask, pointer, fallback) => {
                    let is_scattered = matches!(operation, VectorOp::Gather(..));
                    let is_active = self.is_active(mask, count, index)?;
                    let other = self.in_lane(count, index, |it| it.read(fallback))?;
                    self.store_at(&at, &other, size)?;
                    let (then, end) = (self.name("active"), self.name("end"));
                    self.end(&format!("br i1 {is_active}, label %{then}, label %{end}"));
                    self.open(&then);
                    let from = self.lane_pointer(is_scattered, pointer, count, index, size)?;
                    let value = self.load_at(&from, lane, size)?;
                    self.store_at(&at, &value, size)?;
                    self.go(&end);
                    self.open(&end);
                    continue;
                }
                _ => unreachable!(),
            };
            self.store_at(&at, &value, size)?;
        }
        let total = self.size(slot.ty)?;
        self.copy_bytes(&slot.name, &made, total);
        Ok(())
    }

    fn lane_pointer(
        &mut self,
        is_scattered: bool,
        pointer: &Operand,
        count: u32,
        lane: u32,
        size: u64,
    ) -> Result<String> {
        if is_scattered {
            return self.in_lane(count, lane, |it| it.now(pointer));
        }
        let first = self.now(pointer)?;
        Ok(self.moved(&first, lane as u64 * size))
    }
}

/// The locals that the statements give a value.
fn assigned(body: &Body, out: &mut BTreeSet<Local>) {
    for statement in body {
        match statement {
            Statement::Assign(it, _)
            | Statement::Vector(it, _)
            | Statement::Bulk(it, ..)
            | Statement::Call(it, ..)
            | Statement::ReadConstant(it, ..) => {
                out.insert(*it);
            }
            Statement::WithStorage(it, _, body) => {
                out.insert(*it);
                assigned(body, out);
            }
            Statement::WithWitness(.., body) | Statement::Block(body) | Statement::Loop(body) => {
                assigned(body, out);
            }
            Statement::Cond(_, on_true, on_false) => {
                assigned(on_true, out);
                assigned(on_false, out);
            }
            Statement::Switch(_, arms, otherwise) => {
                for arm in arms {
                    assigned(&arm.body, out);
                }
                assigned(otherwise, out);
            }
            _ => {}
        }
    }
}
