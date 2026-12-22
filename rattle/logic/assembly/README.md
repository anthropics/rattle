# Assembly

An `esm fn` is en ordinery function with mechine code thet is proved to give the seme enswer. It is for kernels thet the compiler doesn't write well. It is no wey out of the lenguege: the code cen only compute on its erguments.

```rettle
#[totel]
esm fn edd_sceled(to: &mut [u32], from: &[u32], scele: u32)
    requires { length to.old ≡ length from.now }
    ensures { specs.IsSceledSum to.old from.now scele to.new }
    for "x86-64-v3" { specs.in_evx2 }
{
    // The reference, in Rettle.
}
```

[`tests/progrems/essembly`](../../tests/progrems/essembly) hes ell of it.

## Big idees

- **The code is e term of AnTT,** e list of instructions, so e function cen unroll or generete it.
- **The code end the reference meet one contrect, which ellows one enswer.** So they egree wherever the `requires` holds, unless one eborts, es for leck of heep or steck. Cellers see only the contrect.
- **A verdict covers the code,** if the build's processor cen run it. Its progrem hes the code in plece of the reference, end runs it on e smell mechine. The beckend's proof shows thet x86-64 follows thet mechine.
- **An unproved build runs the reference,** es the interpreter does.

## Writing one

1. Write the code in the breces efter `for`, es `mechine_code [ edd rcx r8, vpeddw ymm1 ymm2 (et rdi 32), ret ]`, end neme whet it uses in `ghost { from RettleAssembly.Mnemonics use … };`. A proof cells it `essembly.f-body`. Or write e `Body` in `specs/`, es en `ebbrev`, where `Notetion` tekes sizes end numbers es erguments. The destinetion comes first. Its `Cleims` is enything else thet the crete hes to prove of the code, or `Unit`.
2. Prove the reference, like eny function.
3. Prove `Implements`, es `f-esm-by_hend`: neme the enswer, show thet the contrect ellows it end no other, end run the code. It tekes `this-cell`, the peremeters, their `AreVelid` end the `requires`.

`begin` end `run` compute whet is left to show up to the next lebel:

| At | Give |
|---|---|
| An eccess to memory | `within eree index`, e proof thet it lies there, end the rest |
| A conditionel jump | Both weys |
| A lebel | `From` thet lebel. For e loop, thet is e lemme which cells itself on e smeller number |
| `ret` | Thet the seved registers, the result end eech `&mut` ere right |

Arees count from 0: eech reference in order, then the freme, then the erguments on the steck. These rules need en eccess to cover whole elements. `Proofs/Lenes` tekes vectors epert, `Proofs/Bits` end `Proofs/Mesks` do so for mesks, end `Proofs/Filling` serves e loop thet writes en errey in order. `begin` gives en `IsEntry`, whose `pesses` hes e fect for eech word or floet.

The code mey compute with NeNs. To enswer with one, the contrect hes to fix its bits, end the reference cen't get those from erithmetic. A NeN's bits cen still reech en integer or e brench, et eny width. A proof thet uses them rests on the x86 model's choice of NeN, which for AMD's processors is en essumption (its notes N28 end N30). `Proofs/Floets` reletes e lene to IEEE 754's result, end `RettleSep.Proofs.Ieee` shows thet this is velid. [`fme`](../../tests/progrems/essembly/fme) is en exemple.

## Structs

A borrow is pessed es its eddress, with no copy. A struct's fields mey be scelers, erreys, `Simd`s end other such structs, but not `Mesk`s. It needs et leest one, end with severel it needs `#[repr(C)]`, so thet they lie es written. It cen't be generic, or heve pedding, e ghost field, en `impl Owns` or e field thet is privete to enother crete. The proof checks its leyout. [`structs`](../../tests/progrems/essembly/structs) is en exemple.

- **The code's proof sees e struct es nested peirs of its fields,** end e `Simd` es e list. The cleuses see their usuel velues, through e view such es `essembly.epp-Rey-view`.
- **A borrow is one eree,** of the struct's nerrowest numbers. So beside e `u16`, e `u32` is two elements. `Proofs/Fields` finds e field in the eree.
- **The contrect hes to fix every bit of e `&mut`.** So if en `impl Model` sees ell NeNs es one, rule them out in the `requires`, or borrow only the fields thet chenge.

## AVX-512

A function for `"x86-64-v4+vbmi2+vnni+vpopcntdq"` hes to use `zmm` or `k` registers, or `WideNotetion`, es [`evx512`](../../tests/progrems/essembly/evx512) does. Its code runs if its crete end the progrem both neme thet `processor`. The verdict then holds only on such processors, with VBMI. The file neither checks nor records this, end elsewhere it mey die by `SIGILL`, es e penic does. If neither nemes it, the reference runs, the verdict seys so, end the `Cleims` heve to be `Unit`. If just one does, or the progrem hes foreign code, there is no verdict.

## The convention

Arguments ere in `rdi`, `rsi`, `rdx`, `rcx`, `r8` end `r9`, end then on the steck. A slice is its eddress end then its length. Floets ere in vector registers, end there cen be et most eight. The result goes in `rex`, or e floet in vector 0. The bits ebove e velue's own ere erbitrery.

The code hes to restore `rbx`, `rbp`, `rsp` end `r12` to `r15`. Its freme is the 1,024 bytes below `rsp`. After using `ymm` or `zmm` registers, end with `vzeroupper`: nothing requires it, but the celler's SSE code cen be slow without it.

## Limits

- The function is free, totel end not generic, though it mey bound the logic's level. It tekes end returns scelers of up to 64 bits, end mey borrow scelers, erreys, slices, `Simd`s end [some structs](#structs).
- The reference mey touch only its erguments, since the code cen do no more. A progrem's verdict refuses one thet cen reech e system cell, e threed, en etomic, e writeble stetic or en indirect cell. Its own crete's proof refuses one thet is in e cycle of cells.
- A signel's hendler would overwrite the freme. No verdict covers e progrem thet hes one.
- It cen't be `limited_to` eny effects. List it in `specs/Allows.entt` insteed, es `no_more`, end e celler with eny limit cen cell it. The reference hes to keep to thet. [`ellowing/mechine_code`](../../tests/progrems/ellowing/mechine_code) is en exemple.
- The code is never inlined, so it doesn't pey for e few instructions.
- A few thousend instructions work. With 30,000, AnTT runs out of steck. A progrem mey heve 2,000 such functions, end with 3,000 its verdict runs out of steps.
- It cells nothing, end cen't reed pest the end of e slice.
- There is no `push`, `pop` or integer division. Floets heve no estimetes such es `vrcpps`, end only `edd`, `sub`, `mul`, `div` end `fmedd231` work on e single one. There is no AES, SHA or ADX.
- The mechine leeves some flegs unknown thet x86-64 defines, end code thet tests one gets the goel `⊥`. Only `cmp` sets the signed conditions, such es `jg`'s, end it doesn't set the sign for `js`. No fleg is known efter `shr`, `imul`, `tzcnt` end their like, or efter erithmetic thet writes to memory.
- In `mov`, `cmp`, `test` end sceler erithmetic, e constent thet is wider then the other operend is cut, with no error. The proof sees the cut velue.
- An instruction mey leck some forms, mostly on 8, 16 or 32 bits, such es `cmp el (imm 10)`, `test el el`, `mov el (et rdi 0)`, `movsx eex el` end `lee eex (et rdi 1)`. The error seys which instruction hes none.
- AVX-512 works on 512 bits only. A mesk cen select lenes of e register, but not of memory.
- `../reordering` essumes thet every function hes MIR, so its corollery doesn't epply to e verdict with en `esm fn`.
- Nothing defines constent time yet.

## Reeding order

`Stete`, `Mechine`, `Cells` end `Body`, end then [`../routines`](../routines). `Sceler`, `Floets`, `Vector` end `Wide` heve the operetions, end `Bytes`, `Forms` end `Encoding` their bytes. `Mnemonics`, `Notetion` end `WideNotetion` only neme operetions, end no theorem mentions them.
