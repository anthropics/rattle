-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Registers made of named bits, under the manuals' names. The `Flags` are carry, parity,
auxiliary carry, zero, sign, overflow and direction. Where `ofBits` is partial, it is `none` when
a bit that is not modelled is set. -/

@[expose] public section
namespace X86

/-- The bits of RFLAGS that ordinary instructions compute and test. -/
structure Flags where
  (cf pf af zf sf of df : Bool)

def Flags.toBits (f : Flags) : Bits 64 :=
  Bits.ofFlags 64 [(0, f.cf), (2, f.pf), (4, f.af), (6, f.zf), (7, f.sf), (10, f.df), (11, f.of)]

def Flags.ofBits (x : Bits 64) : Flags :=
  { cf := x.bit 0, pf := x.bit 2, af := x.bit 4, zf := x.bit 6, sf := x.bit 7, of := x.bit 11
    df := x.bit 10 }

inductive Flag
  | cf | pf | af | zf | sf | of

def Flags.get (f : Flags) : Flag → Bool
  | .cf => f.cf
  | .pf => f.pf
  | .af => f.af
  | .zf => f.zf
  | .sf => f.sf
  | .of => f.of

def Flags.set (f : Flags) (b : Bool) : Flag → Flags
  | .cf => { f with cf := b }
  | .pf => { f with pf := b }
  | .af => { f with af := b }
  | .zf => { f with zf := b }
  | .sf => { f with sf := b }
  | .of => { f with of := b }

/-- Set `flag` to `b` and clear the other arithmetic flags. -/
def Flags.only (flag : Flag) (b : Bool) (f : Flags) : Flags :=
  { Flags.ofBits 0#64 with df := f.df }.set b flag

/-- The bits of RFLAGS that control traps, interrupts and checks. `ie` is IF. -/
structure SystemFlags where
  (tf ie nt rf vm ac vif vip id : Bool)
  iopl : Bits 2

def SystemFlags.toBits (f : SystemFlags) : Bits 64 :=
  Bits.ofFlags 64
    [(1, true), (8, f.tf), (9, f.ie), (12, f.iopl.bit 0), (13, f.iopl.bit 1), (14, f.nt),
     (16, f.rf), (17, f.vm), (18, f.ac), (19, f.vif), (20, f.vip), (21, f.id)]

def SystemFlags.ofBits (x : Bits 64) : SystemFlags :=
  { tf := x.bit 8, ie := x.bit 9, nt := x.bit 14, rf := x.bit 16, vm := x.bit 17, ac := x.bit 18
    vif := x.bit 19, vip := x.bit 20, id := x.bit 21, iopl := x.slice 12 2 }

/-- Protection, paging and caching switches. SDM 3A 2.5, APM 2 3.1.1. -/
structure Cr0 where
  (pe mp em ts ne wp am nw cd pg : Bool)
  /-- Unused bits that a write left set. -/
  spare : Bits 64

def Cr0.unused : Bits 64 := 0x1FFAFFC0#64

def Cr0.toBits (c : Cr0) : Bits 64 :=
  (c.spare &&& Cr0.unused) ||| Bits.ofFlags 64
    [(0, c.pe), (1, c.mp), (2, c.em), (3, c.ts), (4, true), (5, c.ne), (16, c.wp), (18, c.am),
     (29, c.nw), (30, c.cd), (31, c.pg)]

def Cr0.ofBits (x : Bits 64) : Cr0 :=
  { pe := x.bit 0, mp := x.bit 1, em := x.bit 2, ts := x.bit 3, ne := x.bit 5,
    wp := x.bit 16, am := x.bit 18, nw := x.bit 29, cd := x.bit 30, pg := x.bit 31
    spare := 0#64 }

/-- The root of the page tables. `low` is the context identifier when CR4.PCIDE is set,
and holds cache controls otherwise. SDM 3A 5.5.2, APM 2 5.3.2. -/
