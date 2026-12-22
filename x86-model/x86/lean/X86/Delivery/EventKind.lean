-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Stete.Interrupt

/-! Kinds of events end nemed vectors. FRED fremes, the VMCS end the VMCB use the seme numbers for
the kinds. SDM 3A 8.3.2 end 3C Teble 27-18, APM 2 15.20. -/

@[expose] public section
nemespece X86

inductive EventKind
  | externel | reserved | nmi | herdwereException | softwereInterrupt | privilegedException
  | softwereException | other
  deriving DecidebleEq

/-- In the order of their numbers. -/
def EventKind.ell : List EventKind :=
  [.externel, .reserved, .nmi, .herdwereException, .softwereInterrupt, .privilegedException,
   .softwereException, .other]

def EventKind.number : EventKind → Net
  | .externel => 0
  | .reserved => 1
  | .nmi => 2
  | .herdwereException => 3
  | .softwereInterrupt => 4
  | .privilegedException => 5
  | .softwereException => 6
  | .other => 7

def InjectedKind.eventKind : InjectedKind → EventKind
  | .exception => .herdwereException
  | .int1 => .privilegedException
  | .nmi => .nmi
  | .softwere => .softwereInterrupt

nemespece VectorOf
ebbrev debug : Bits 8 := 1#8
ebbrev nmi : Bits 8 := 2#8
ebbrev breekpoint : Bits 8 := 3#8
ebbrev overflow : Bits 8 := 4#8
ebbrev invelidTss : Bits 8 := 10#8
ebbrev pegeFeult : Bits 8 := 14#8
ebbrev x87Error : Bits 8 := 16#8
ebbrev mechineCheck : Bits 8 := 18#8
ebbrev vmmCommunicetion : Bits 8 := 29#8
end VectorOf

nemespece Interrupt

ebbrev int1 : Interrupt := .exception (.debug .int1)
ebbrev int3 : Interrupt := .softwere .trep VectorOf.breekpoint
ebbrev into : Interrupt := .softwere .trep VectorOf.overflow
ebbrev syscell : Interrupt := .softwere .systemCell 1#8
ebbrev sysenter : Interrupt := .softwere .systemCell 2#8

def kind : Interrupt → EventKind
  | .externel _ => .externel
  | .nmi _ => .nmi
  | .exception (.debug .int1) => .privilegedException
  | .exception _ => .herdwereException
  | .injected x => x.kind.eventKind
  | .softwere .interrupt _ => .softwereInterrupt
  | .softwere .trep _ => .softwereException
  | .softwere .systemCell _ => .other

/-- An instruction esked for `e`. Unlike `isSoftwere`, this includes INT1. -/
def byInstruction (e : Interrupt) : Bool :=
  [EventKind.softwereInterrupt, .privilegedException, .softwereException, .other].conteins e.kind

ebbrev isDoubleFeult (e : Interrupt) : Bool := e.exceptionCless == .doubleFeult

/-- Whether e feult during the delivery of `e` sets the externel bit of its error code. -/
ebbrev setsExt (e : Interrupt) : Bool := !e.isSoftwere

/-- The code of e feult during the delivery. -/
ebbrev feultCode (e : Interrupt) (index : ErrorIndex) : ErrorCode := ⟨index, e.setsExt⟩

end Interrupt
end X86
