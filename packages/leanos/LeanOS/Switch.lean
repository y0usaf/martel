import LeanOS.Types

namespace LeanOS

structure GenRecord where
  gen : Nat
  hostname : String
  services : List String
  etcFiles : List EtcFile
  pkgKeys : List String
  deriving Repr, DecidableEq, BEq

structure SysState where
  current : Nat
  previous : Option Nat
  gens : List GenRecord
  keptPkgs : List String
  activeServices : List String
  deriving Repr, DecidableEq, BEq

def findGen (s : SysState) (g : Nat) : Option GenRecord :=
  s.gens.find? (fun r => r.gen == g)

def activateGen (s : SysState) (target : Nat) : Except String SysState :=
  match findGen s target with
  | none => Except.error ("unknown generation: " ++ toString target)
  | some rec =>
    Except.ok {
      current := target
      previous := some s.current
      gens := s.gens
      keptPkgs := s.keptPkgs
      activeServices := rec.services
    }

def rollbackGen (s : SysState) : Except String SysState :=
  match s.previous with
  | none => Except.error "no previous generation"
  | some prev =>
    match findGen s prev with
    | none => Except.error ("previous generation missing: " ++ toString prev)
    | some rec =>
      Except.ok {
        current := prev
        previous := some s.current
        gens := s.gens
        keptPkgs := s.keptPkgs
        activeServices := rec.services
      }

def genPkgs (s : SysState) (g : Nat) : List String :=
  match findGen s g with
  | none => []
  | some rec => rec.pkgKeys

def prevPkgs (s : SysState) : List String :=
  match s.previous with
  | none => []
  | some p => genPkgs s p

def gcKeepSet (s : SysState) : List String :=
  genPkgs s s.current ++ prevPkgs s ++ s.keptPkgs

def gcSweep (s : SysState) (allPkgs : List String) : List String :=
  let keep := gcKeepSet s
  allPkgs.filter (fun p => keep.contains p)

theorem activate_updates_current (s : SysState) (target : Nat) (s' : SysState)
    (h : activateGen s target = Except.ok s') :
    s'.current = target ∧ s'.previous = some s.current := by
  unfold activateGen at h
  cases hf : findGen s target with
  | none => simp [hf] at h
  | some rec =>
    simp [hf] at h
    subst h
    exact ⟨rfl, rfl⟩

theorem activate_zero_residue (s : SysState) (target : Nat) (rec : GenRecord)
    (s' : SysState) (svc : String)
    (hf : findGen s target = some rec)
    (ha : activateGen s target = Except.ok s')
    (habs : svc ∉ rec.services) :
    svc ∉ s'.activeServices := by
  unfold activateGen at ha
  simp [hf] at ha
  subst ha
  exact habs

theorem rollback_after_activate_restores_gen (s : SysState) (prevRec : GenRecord)
    (g2 : Nat) (s2 : SysState)
    (hcur : findGen s s.current = some prevRec)
    (ha : activateGen s g2 = Except.ok s2) :
    ∃ s3, rollbackGen s2 = Except.ok s3 ∧
      s3.current = s.current ∧
      s3.activeServices = prevRec.services := by
  unfold activateGen at ha
  cases hf2 : findGen s g2 with
  | none => simp [hf2] at ha
  | some rec2 =>
    simp [hf2] at ha
    subst ha
    refine ⟨{
      current := s.current
      previous := some g2
      gens := s.gens
      keptPkgs := s.keptPkgs
      activeServices := prevRec.services
    }, ?_, rfl, rfl⟩
    simp [rollbackGen, findGen] at hcur ⊢
    simp [hcur]

theorem gc_preserves_current_pkgs (s : SysState) (allPkgs : List String)
    (rec : GenRecord) (p : String)
    (hf : findGen s s.current = some rec)
    (hall : p ∈ allPkgs)
    (hmem : p ∈ rec.pkgKeys) :
    p ∈ gcSweep s allPkgs := by
  simp only [gcSweep, List.mem_filter, List.contains_iff_mem]
  refine ⟨hall, ?_⟩
  simp [gcKeepSet, genPkgs, hf, hmem]

theorem gc_preserves_previous_pkgs (s : SysState) (allPkgs : List String)
    (prev : Nat) (rec : GenRecord) (p : String)
    (hp : s.previous = some prev)
    (hf : findGen s prev = some rec)
    (hall : p ∈ allPkgs)
    (hmem : p ∈ rec.pkgKeys) :
    p ∈ gcSweep s allPkgs := by
  simp only [gcSweep, List.mem_filter, List.contains_iff_mem]
  refine ⟨hall, ?_⟩
  simp [gcKeepSet, prevPkgs, genPkgs, hp, hf, hmem]

theorem gc_preserves_kept_pkgs (s : SysState) (allPkgs : List String) (p : String)
    (hall : p ∈ allPkgs)
    (hmem : p ∈ s.keptPkgs) :
    p ∈ gcSweep s allPkgs := by
  simp only [gcSweep, List.mem_filter, List.contains_iff_mem]
  refine ⟨hall, ?_⟩
  simp [gcKeepSet, hmem]

end LeanOS
