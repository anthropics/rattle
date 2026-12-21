  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  x ^^^ (x >>> 31)
--
--
--
-- ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR
-- and related and neighboring rights to this software to the public domain
-- ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
-- IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-- MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
-- Modified by Anthropic, 2026-12-13
-- Permission to use, copy, modify, and/or distribute this software for any
-- purpose with or without fee is hereby granted.
-- THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
-- To the extent possible under law, the author has dedicated all copyright
-- WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
-- WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
-- worldwide.
-- Written in 2015 by Sebastiano Vigna (vigna@acm.org)
/-- The mixing step of SplitMix64 (NOTICE). -/
def X86.Fast.mix (x : UInt64) : UInt64 :=
