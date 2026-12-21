# A Verified Compiler in Rattle

This example is a compiler from a small expression language to x86 Linux executables, written in Rattle and proven correct against our formal model of x86 processors. It is the Rattle counterpart of the verified compiler written in Lean that we release with the x86 model ([`x86-demo`](../../../x86-model/x86-demo)): both compile the same language and prove the same property of the generated executable. The language consists of arithmetic and bitwise operations over 64-bit integers, and the generated executable computes the value of the expression and prints it. While the compiler itself is small, it demonstrates the main pieces of a full functional correctness proof in Rattle: stating a theorem as a contract, connecting Rattle code to AnTT definitions, and decomposing the proof along the structure of the program.

```sh
bazel build //examples/exprc/cli
echo '1 2 add 7 mul neg' | bazel-bin/examples/exprc/cli/cli > program
chmod +x program && ./program  # prints -21
```

## The Top-Level Theorem

Defining correctness of a compiler requires defining what a source program means. We define the semantics of the language with an interpreter, which is ordinary Rattle code in `src/expr.rt` and `src/lib.rt`.

```rattle
pub fn eval(&self) -> u64
    ensures { word result ≡ twin.eval self.now }
{
    match self {
        Expr::Const(n) => n.cast_unsigned(),
        Expr::Un(op, operand) => op.eval(operand.eval()),
        Expr::Bin(op, left, right) => op.eval(left.eval(), right.eval()),
    }
}

pub fn interpret(expr: &Expr) -> String
    ensures { result ≡ twin.interpret expr.now }
{
    let mut text = expr.eval().cast_signed().to_string();
    text.push('\n');
    text
}
```

The correctness theorem is then the contract of `compile`. It states that the generated file prints exactly what the interpreter returns. The crate is marked `#![total]`, so `compile` is additionally proven to terminate and to never panic. The only way for compilation to fail is to run out of heap or stack memory.

```rattle
pub fn compile(expr: Expr) -> Vec<u8>
    ensures { Prints result (twin.interpret expr) }
{
    link(&evaluate(expr))
}
```

## Connecting Rattle to AnTT

Contracts are written in AnTT, and cannot yet call Rattle functions directly. Instead, each function that a contract needs has a *twin* in `specs/Twins.antt`, written over types that Rattle generates from the source enums. We admit that this duplication is a little ugly.

```antt
abbrev pub eval : Expr → U64
eval (Const n) = bits n
eval (Un op e) = UnOp-eval op (eval e)
eval (Bin op left right) = BinOp-eval op (eval left) (eval right)

abbrev pub interpret : Expr → List ℕ
interpret e = line (eval e)
```

Importantly, the twins do not need to be trusted. The contract of `interpret` states that it returns `twin.interpret`, and the contract of `compile` states that the file prints `twin.interpret`. If the twin disagreed with the interpreter on any expression, the first contract would fail to prove, so the Rattle code remains the source of truth.

Rattle lifts each contract into proof obligations named after the source function. Concretely, the compiler generates the following obligation for `interpret` (abridged), with one entry per call in the body that contains the contract of the callee.

```text
args : { expr : RefValue expr-Expr-Value; }
eval : { result : ℕ; ensures : { value : ⟦word result ≡ twin.eval self.now⟧ … }; range : eval.result < (2 ^ 64); }
cast_signed : { result : ℤ; ensures : … }
to_string-text : { result : string-String-Value; ensures : … }
