


































      opmask := x.bit 5, zmmHi256 := x.bit 6, hi16Zmm := x.bit 7, pkru := x.bit 9,
      tilecfg := x.bit 17, tiledata := x.bit 18, apx := x.bit 19 }
     (13, c.vmxe), (14, c.smxe), (16, c.fsgsbase), (17, c.pcide), (18, c.osxsave), (19, c.kl),
     (16, f.rf), (17, f.vm), (18, f.ac), (19, f.vif), (20, f.vip), (21, f.id)]
     (18, c.intwb), (20, c.uaie), (21, c.aibrse), (24, c.enhancedTlbi)]
     (19, c.apx)]
     (20, c.smep), (21, c.smap), (22, c.pke), (23, c.cet), (24, c.pks), (25, c.uintr),
     (27, c.lass), (28, c.lamSup), (32, c.fred)]
     (29, c.nw), (30, c.cd), (31, c.pg)]
     (6, c.zmmHi256), (7, c.hi16Zmm), (9, c.pkru), (17, c.tilecfg), (18, c.tiledata),
     (7, c.pge), (8, c.pce), (9, c.osfxsr), (10, c.osxmmexcpt), (11, c.umip), (12, c.la57),
    [(0, c.pe), (1, c.mp), (2, c.em), (3, c.ts), (4, true), (5, c.ne), (16, c.wp), (18, c.am),
    [(0, c.sce), (8, c.lme), (10, c.lma), (11, c.nxe), (12, c.svme), (14, c.ffxsr), (15, c.tce),
    [(0, c.vme), (1, c.pvi), (2, c.tsd), (3, c.de), (4, c.pse), (5, c.pae), (6, c.mce),
    [(0, c.x87), (1, c.sse), (2, c.avx), (3, c.bndregs), (4, c.bndcsr), (5, c.opmask),
    [(1, true), (8, f.tf), (9, f.ie), (12, f.iopl.bit 0), (13, f.iopl.bit 1), (14, f.nt),
    aibrse := x.bit 21, enhancedTlbi := x.bit 24 }
    df := x.bit 10 }
    ffxsr := x.bit 14, tce := x.bit 15, intwb := x.bit 18, uaie := x.bit 20,
    kl := x.bit 19, smep := x.bit 20, smap := x.bit 21, pke := x.bit 22, cet := x.bit 23,
    osxmmexcpt := x.bit 10, umip := x.bit 11, la57 := x.bit 12, vmxe := x.bit 13,
    pae := x.bit 5, mce := x.bit 6, pge := x.bit 7, pce := x.bit 8, osfxsr := x.bit 9,
    pks := x.bit 24, uintr := x.bit 25, lass := x.bit 27, lamSup := x.bit 28, fred := x.bit 32 }
    smxe := x.bit 14, fsgsbase := x.bit 16, pcide := x.bit 17, osxsave := x.bit 18,
    spare := 0#64 }
    vif := x.bit 19, vip := x.bit 20, id := x.bit 21, iopl := x.slice 12 2 }
    wp := x.bit 16, am := x.bit 18, nw := x.bit 29, cd := x.bit 30, pg := x.bit 31
    x.opmask == x.zmmHi256 && x.opmask == x.hi16Zmm && x.tilecfg == x.tiledata
    { x87 := x.bit 0, sse := x.bit 1, avx := x.bit 2, bndregs := x.bit 3, bndcsr := x.bit 4,
   osxsave kl smep smap pke cet pks uintr lass lamSup fred : Bool)
  (c.spare &&& Cr0.unused) ||| Bits.ofFlags 64
  (cf pf af zf sf of df : Bool)
  (lamU57 lamU48 : Bool)
  (pe mp em ts ne wp am nw cd pg : Bool)
  (sce lme lma nxe svme ffxsr tce intwb uaie aibrse enhancedTlbi : Bool)
  (tf ie nt rf vm ac vif vip id : Bool)
  (vme pvi tsd de pse pae mce pge pce osfxsr osxmmexcpt umip la57 vmxe smxe fsgsbase pcide
  (x87 sse avx bndregs bndcsr opmask zmmHi256 hi16Zmm pkru tilecfg tiledata apx : Bool)
  /-- Addresses in the lower half carry a tag from bit 57 or 48. -/
  /-- Unused bits that a write left set. -/
  Bits.ofFlags 64
  Bits.ofFlags 64
  Bits.ofFlags 64
  Bits.ofFlags 64
  Bits.ofFlags 64 [(0, f.cf), (2, f.pf), (4, f.af), (6, f.zf), (7, f.sf), (10, f.df), (11, f.of)]
  Bits.zext 64 (c.frame ++ c.low) ||| Bits.ofFlags 64 [(61, c.lamU57), (62, c.lamU48)]
  frame : Bits 40
  if (known x).toBits == x then some (known x) else none
  if c.toBits == x then some c else none
  iopl : Bits 2
  let c : Xcr0 :=
  low : Bits 12
  spare : Bits 64
  x.x87 && (x.sse || !x.avx) && x.bndregs == x.bndcsr && (x.avx || !x.opmask) &&
  { cf := x.bit 0, pf := x.bit 2, af := x.bit 4, zf := x.bit 6, sf := x.bit 7, of := x.bit 11
  { Flags.ofBits 0#64 with df := f.df }.set b flag
  { low := x.slice 0 12, frame := x.slice 12 40, lamU57 := x.bit 61, lamU48 := x.bit 62 }
  { pe := x.bit 0, mp := x.bit 1, em := x.bit 2, ts := x.bit 3, ne := x.bit 5,
  { sce := x.bit 0, lme := x.bit 8, lma := x.bit 10, nxe := x.bit 11, svme := x.bit 12,
  { tf := x.bit 8, ie := x.bit 9, nt := x.bit 14, rf := x.bit 16, vm := x.bit 17, ac := x.bit 18
  { vme := x.bit 0, pvi := x.bit 1, tsd := x.bit 2, de := x.bit 3, pse := x.bit 4,
  | .af => f.af
  | .af => { f with af := b }
  | .cf => f.cf
  | .cf => { f with cf := b }
  | .of => f.of
  | .of => { f with of := b }
  | .pf => f.pf
  | .pf => { f with pf := b }
  | .sf => f.sf
  | .sf => { f with sf := b }
  | .zf => f.zf
  | .zf => { f with zf := b }
  | cf | pf | af | zf | sf | of
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Registers made of named bits, under the manuals' names. The `Flags` are carry, parity,
/-- `none` if a bit that is not modelled is set, such as the retired LMSLE and MCOMMIT. -/
/-- Ignores the bits that are not modelled. -/
/-- Protection, paging and caching switches. SDM 3A 2.5, APM 2 3.1.1. -/
/-- Set `flag` to `b` and clear the other arithmetic flags. -/
/-- Switches for 64-bit mode and AMD's extensions. SDM 3A 2.2.1, APM 2 3.1.7. -/
/-- Switches for later extensions. SDM 3A 2.5, APM 2 3.1.3. -/
/-- The bits of RFLAGS that control traps, interrupts and checks. `ie` is IF. -/
/-- The bits of RFLAGS that ordinary instructions compute and test. -/
/-- The root of the page tables. `low` is the context identifier when CR4.PCIDE is set,
/-- The width of linear addresses in long mode. -/
/-- Which groups of registers are enabled. SDM 3A 2.6. -/
@[expose] public section
a bit that is not modelled is set. -/
and holds cache controls otherwise. SDM 3A 5.5.2, APM 2 5.3.2. -/
auxiliary carry, zero, sign, overflow and direction. Where `ofBits` is partial, it is `none` when
def Cr0.ofBits (x : Bits 64) : Cr0 :=
def Cr0.toBits (c : Cr0) : Bits 64 :=
def Cr0.unused : Bits 64 := 0x1FFAFFC0#64
def Cr3.cacheBits (c : Cr3) : Bits 2 := c.low.slice 3 2
def Cr3.ofBits (x : Bits 64) : Cr3 :=
def Cr3.toBits (c : Cr3) : Bits 64 :=
def Cr4.linearBits (c : Cr4) : Nat := if c.la57 then 57 else 48
def Cr4.ofBits (x : Bits 64) : Cr4 :=
def Cr4.toBits (c : Cr4) : Bits 64 :=
def Efer.initial : Efer := known 0#64
def Efer.known (x : Bits 64) : Efer :=
def Efer.ofBits (x : Bits 64) : Option Efer :=
def Efer.toBits (c : Efer) : Bits 64 :=
def Flags.get (f : Flags) : Flag → Bool
def Flags.ofBits (x : Bits 64) : Flags :=
def Flags.only (flag : Flag) (b : Bool) (f : Flags) : Flags :=
def Flags.set (f : Flags) (b : Bool) : Flag → Flags
def Flags.toBits (f : Flags) : Bits 64 :=
def SystemFlags.ofBits (x : Bits 64) : SystemFlags :=
def SystemFlags.toBits (f : SystemFlags) : Bits 64 :=
def Xcr0.consistent (x : Xcr0) : Bool :=
def Xcr0.ofBits (x : Bits 64) : Option Xcr0 :=
def Xcr0.toBits (c : Xcr0) : Bits 64 :=
end X86
inductive Flag
module
namespace X86
public import X86.Base.Bits
structure Cr0 where
structure Cr3 where
structure Cr4 where
structure Efer where
structure Flags where
structure SystemFlags where
structure Xcr0 where
