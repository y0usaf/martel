import Martel.Semantics.Files

namespace Martel.Semantics

open Martel.Ir

inductive Reached (S : Type) where
  | next (state : S)
  | wait (request : Request) (state : S)
  | halt (outcome : Outcome)
  | impossible

structure System (S : Type) where
  start : Choice → Reached S
  step : Choice → S → Reached S
  resume : Choice → S → Request → Reply → Reached S
  memory : S → Memory

namespace System

variable {S : Type} (sys : System S) (ok : Choice → Prop)

inductive Step : S → Option Event → S → Prop where
  | silent {c s t} : ok c → sys.step c s = .next t → Step s none t
  | event {c c' s w t request reply} : ok c → ok c' → sys.step c s = .wait request w →
      sys.resume c' w request reply = .next t → Step s (some ⟨sys.memory w, request, reply⟩) t

inductive Halts : S → List Event → Outcome → Prop where
  | silent {c s outcome} : ok c → sys.step c s = .halt outcome → Halts s [] outcome
  | event {c c' s w request reply outcome} : ok c → ok c' → sys.step c s = .wait request w →
      sys.resume c' w request reply = .halt outcome → Halts s [⟨sys.memory w, request, reply⟩] outcome

inductive Steps : S → List Event → S → Prop where
  | refl {s} : Steps s [] s
  | cons {s event t events u} : sys.Step ok s event t → Steps t events u → Steps s (event.toList ++ events) u

inductive Behaves : Behaviour → Prop where
  | fails {c outcome} : ok c → sys.start c = .halt outcome → Behaves (.stops [] outcome)
  | stops {c s t events last outcome} : ok c → sys.start c = .next s → sys.Steps ok s events t →
      sys.Halts ok t last outcome → Behaves (.stops (events ++ last) outcome)
  | runs {c} (s : Nat → S) (events : Nat → Option Event) : ok c → sys.start c = .next (s 0) →
      (∀ n, sys.Step ok (s n) (events n) (s (n + 1))) → Behaves (.runs events)

end System

structure SameEvent (a b : Event) : Prop where
  request : a.request = b.request
  reply : a.reply = b.reply
  memory : ∀ x n, a.memory.load x n = b.memory.load x n

def SameEvents : List Event → List Event → Prop
  | [], [] => True
  | a :: as, b :: bs => SameEvent a b ∧ SameEvents as bs
  | _, _ => False

def SameOutcome : Outcome → Outcome → Prop
  | .returned (some _), .returned none => True
  | a, b => a = b

def Behaviour.Shows : Behaviour → Behaviour → Prop
  | .stops as a, .stops bs b => SameEvents as bs ∧ SameOutcome a b
  | .runs as, .runs bs =>
    (∀ n, ∃ k, SameEvents (eventsBefore as n) (eventsBefore bs k)) ∧
      ∀ k, ∃ n, SameEvents (eventsBefore as n) (eventsBefore bs k)
  | _, _ => False

def Behaviour.Reaches (b : Behaviour) (before : List Event) : Prop := ∃ shown, b.StartsWith shown ∧ SameEvents shown before

def Result.reached {R : Type} : Result R → Reached (State R)
  | .next s => .next s
  | .wait request s => .wait request s
  | .halt outcome => .halt outcome
  | .impossible => .impossible

section
variable (align : Nat) (p : Program)

def lockedCountFull (m : Memory) (inst : Inst) (args : Array Word) : Bool :=
  match p.rc, rcThunkKind p.rc inst with
  | some stubs, some 0 =>
    arrGetD args 0 0 != 0 && arrGetD args 0 0 &&& 1 == 0 && m.load (arrGetD args 0 0) 4 == some 0xffffffff &&
      (m.load (p.bssBase + stubs.mtBss.toUInt64) 8).any (· != 0)
  | _, _ => false

def enterAligned (c : Choice) (m : Memory) (callee : FnId) (top : Nat) (callers : List (Frame Virtual)) (args : Array Word) :
    Reached (State Virtual) :=
  if callee.toNat < p.funcs.size then
    if args.size < (p.func callee).params.size then .halt (.stuck .badOperand) else
    match c.stack top callee with
    | none => .halt (.exhausted .stack)
    | some base =>
      let size := p.stackSize callee
      if base % align == 0 && m.stackLow ≤ base && base + size ≤ top && top ≤ m.stackHigh then
        match Virtual.enter (p.func callee) args with
        | .ok regs => .next ⟨m.openFrame c.stale base size, ⟨⟨callee, 0, base, top, regs⟩, callers⟩⟩
        | .error e => .halt (.stuck e)
      else .impossible
  else .halt (.stuck .badFunction)

def meaningStep (c : Choice) (s : State Virtual) : Reached (State Virtual) :=
  let ⟨m, ⟨⟨f, pc, stackBase, stackTop, regs⟩, callers⟩⟩ := s
  let func := p.func f
  if h : pc < func.insts.size then
    let inst := func.insts[pc]
    match eval p m stackBase func.callArgs regs.read inst with
    | .ok (.enter callee args) =>
      if lockedCountFull p m inst args then .halt (.stuck .badOperand)
      else enterAligned align p c m callee stackBase (⟨f, pc, stackBase, stackTop, regs⟩ :: callers) args
    | .ok (.tail callee args) => enterAligned align p c (m.closeFrame (p.stackSize f)) callee stackTop callers args
    | .ok action => (perform p (virtualFiles p) c m f inst pc stackBase stackTop regs callers action).reached
    | .error e => .halt (.stuck e)
  else .halt (.stuck .endOfFunction)

def meaning (l : Launch) : System (State Virtual) where
  start c := enterAligned align p c l.memory l.main l.stackTop [] l.args
  step := meaningStep align p
  resume c s request reply := (resume p (virtualFiles p) c s request reply).reached
  memory := State.memory

end

end Martel.Semantics
