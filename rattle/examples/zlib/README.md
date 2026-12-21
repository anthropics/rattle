# A Verified zlib in Rattle

This example performs the [lean-zip experiment](https://leodemoura.github.io/static/etaps2026/#/1) in Rattle, implementing a compressor and decompressor for the `zlib` format (RFC 1950 and 1951) in Rattle and proven correct down to the x86 executable. The goal is not to release a better `zlib`, but to show that Rattle can enable verification of an implementation against a small specification, as well as that the implementation can be aggressively optimized to achieve high performance. We provide three implementations of the compressor and decompressor that all prove the same theorem: a translation of lean-zip's algorithm, a faster algorithm, and the faster algorithm with hand-written, inline AVX-512 assembly.

```sh
bazel build //examples/zlib:programs --define=variant=faster  # or lean-zip, or assembly
echo hello | bazel-bin/examples/zlib/compress/compress | bazel-bin/examples/zlib/decompress/decompress
```

## The Top-Level Theorem

We define the correctness of the encoder and decoder by implementing a compact and slow reference decoder, which is about 500 lines of ordinary Rattle code that follows the RFCs. Contracts refer to it through `twin`, a copy in AnTT that we discuss at the end. The decoder starts in [`format/src/zlib.rt`](format/src/zlib.rt).

```rattle
pub fn decode(stream: &[u8]) -> Option<Vec<u8>>
    ensures { result ≡ twin.decode stream.now }
{
    let &[cmf, flg, ..] = stream else { return None };
    require(is_header(cmf, flg))?;
    let mut rest = &stream[2..];
    let out = inflate(&mut rest)?;
    require(rest == adler32(&out).to_be_bytes().as_slice())?;
    Some(out)
}
```

The core of the format is the loop in [`format/src/deflate.rt`](format/src/deflate.rt), where each symbol is a byte, the end of a block, or a copy of earlier output.

```rattle
fn symbols(literals: &Code, distances: &Code, mut out: Vec<u8>, input: &mut Bits) -> Option<Vec<u8>>
    ensures { result leaving input.new ≡ twin.symbols literals.now distances.now out input.old }
{
    loop {
        let s = literals.symbol(input)?;
        if s < 256 {
            out.push(s as u8);
        } else if s == 256 {
            return Some(out);
        } else {
            let len = match_length(s, input)?;
            let distance = match_distance(distances.symbol(input)?, input)?;
            require(distance <= out.len())?;
            copy_back(len, distance, &mut out);
        }
    }
}
```

The correctness theorem is then the contracts of `compress` and `decompress` in [`zip/src/lib.rt`](zip/src/lib.rt). As in zlib, both write into a buffer provided by the caller. `compress` writes a stream that the reference decodes to the input. `decompress` writes what the reference returns whenever that fits in the buffer, and returns an error otherwise: `TooSmall` if the buffer filled up before the stream ended, or `Invalid` if the stream is malformed. The contract also allows `TooSmall` for any malformed stream. The crate is marked `#![total]`, so both functions are additionally proven to terminate and to never panic. The only way for them to fail is to run out of heap or stack memory.

```rattle
pub fn compress(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { twin.stored_size (length data.now) ≤ length out.old }
    ensures decodes { twin.decode (take result out.new) ≡ Some data.now }
    ensures short { result ≤ twin.stored_size (length data.now) }
    ensures window { take 1 (take result out.new) ≡ [ 0x78 ] }

pub fn decompress(stream: &[u8], out: &mut [u8]) -> Result<usize, Error>
    ensures {
        elim result [
          | Ok n ↦ (n ≤ length out.new) × (twin.decode stream.now ≡ Some (take n out.new))
          | Err Error.Invalid ↦ twin.decode stream.now ≡ None
          | Err Error.TooSmall ↦ (all : List ℕ) → twin.decode stream.now ≡ Some all → length out.new < length all
        ]
    }
```

The round-trip theorem in [`round_trip/src/main.rt`](round_trip/src/main.rt) follows from these two contracts, and needs no hand-written proof.

```rattle
fn round_trip(data: &[u8], level: u8) -> Option<Vec<u8>>
    ensures { result ≡ Some data.now }
{
    let mut stream = Vec::zeroed(compress_bound(data.len()));
    let len = compress(data, level, &mut stream);
    let mut back = Vec::zeroed(data.len());
    let len = decompress(&stream[..len], &mut back).ok()?;
    back.truncate(len);
    Some(back)
}
```

## Three Implementations

Having defined the top-level theorem, we provide three implementations that all satisfy it, ordered below from the most direct to the most optimized. `compress` and `decompress` only handle the header and the checksum, so the implementations differ in `deflate` and `inflate`, whose contracts are defined once in [`common/specs/Claims.antt`](common/specs/Claims.antt).

```antt
-- `stream` is a deflate stream for `content`, whatever follows it.
abbrev pub Deflates : (content stream : List ℕ) → Type 0
Deflates content stream = (rest : List ℕ) → inflate (stream ++ rest) ≡ some (content, rest)

-- Stored blocks for n bytes take no more bytes than this.
abbrev pub deflate_bound : ℕ → ℕ
deflate_bound n = n + 5 * (n / 65535 + 1)

-- The first n bytes of `out` are such a stream, which is no longer than stored blocks.
abbrev pub Deflated : (content out : List ℕ) (n : ℕ) → Type 0
Deflated content out n = Deflates content (take n out) × (n ≤ deflate_bound (length content))

-- An answer for the deflate stream at the start of `input`: the counts of bytes written and read.
abbrev pub Inflates : (input out : List ℕ) → Result (ℕ × ℕ) Error → Type 0
Inflates input out (Ok n) =
    (inflate input ≡ some (take n.0 out, drop n.1 input)) × n.0 ≤ length out × n.1 ≤ length input
Inflates input out (Err Error.Invalid) = inflate input ≡ none
Inflates input out (Err Error.TooSmall) =
    (all : List ℕ × List ℕ) → inflate input ≡ some all → length out < length all.0
```

Each implementation declares these two functions with the same contracts.

**1. lean-zip's algorithm.** [`variants/lean_zip`](variants/lean_zip/src/lib.rt) calls our Rattle version of lean-zip's [encoder](../../third_party/lean-zip/lean_deflate/src/lib.rt) ([proof](../../third_party/lean-zip/lean_deflate/proofs/Lib.antt)) and [decoder](../../third_party/lean-zip/lean_inflate/src/lib.rt) ([proof](../../third_party/lean-zip/lean_inflate/proofs/Blocks.antt)).

```rattle
pub fn deflate(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { deflate_bound (length data.now) ≤ length out.old }
    ensures { Deflated data.now out.new result }
{
    lean_deflate::deflate(data, level, out)
}

pub fn inflate(input: &[u8], out: &mut [u8]) -> Result<(usize, usize), Error>
    ensures { Inflates input.now out.new result }
{
    lean_inflate::inflate(input, out)
}
```

**2. A faster algorithm.** [`variants/faster`](variants/faster/src/lib.rt) calls the faster [encoder](deflate/src/lib.rt) ([proof](deflate/proofs/Lib.antt)) and [decoder](inflate/src/lib.rt) ([proof](inflate/proofs/Blocks.antt)) that use a different algorithm than lean-zip, tuned mainly on lean-zip's benchmark set (Silesia and Canterbury).

```rattle
pub fn deflate(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { deflate_bound (length data.now) ≤ length out.old }
    ensures { Deflated data.now out.new result }
{
    deflate::deflate(data, level, Kernels::None, out)
}

pub fn inflate(input: &[u8], out: &mut [u8]) -> Result<(usize, usize), Error>
    ensures { Inflates input.now out.new result }
{
    inflate::inflate(input, out)
}
```
