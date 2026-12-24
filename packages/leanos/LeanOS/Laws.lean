import LeanOS.Types

namespace LeanOS

def listPrefix [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => x == y && listPrefix xs ys

def hasNul (s : String) : Bool :=
  s.toList.any (fun c => c.toNat == 0)

def splitCharsOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then
      [] :: splitCharsOn sep cs
    else
      match splitCharsOn sep cs with
      | [] => [[c]]
      | hd :: tl => (c :: hd) :: tl

def charsStartsWith (s pre : List Char) : Bool :=
  listPrefix pre s

def cleanAbsPath (p : String) : Bool :=
  let cs := p.toList
  if cs.isEmpty || hasNul p || !charsStartsWith cs ['/'] then
    false
  else
    match splitCharsOn '/' cs with
    | [] :: rest =>
      if rest == [[]] then
        true
      else
        rest.all (fun seg => !seg.isEmpty && seg != ['.'] && seg != ['.', '.'])
    | _ => false

def pathInsideRoot (p root : String) : Bool :=
  let pc := p.toList
  let rc := root.toList
  cleanAbsPath p && cleanAbsPath root &&
    (if rc == ['/'] then true else pc == rc || charsStartsWith pc (rc ++ ['/']))

def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem allDistinct_iff_nodup {α : Type} [DecidableEq α] (xs : List α) :
    allDistinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [allDistinct]
  | cons x xs ih =>
    simp [allDistinct, List.nodup_cons, ih]

def mountsDisjoint (h : HostConfig) : Bool :=
  let targets := h.mounts.map (fun m => m.target)
  targets.all cleanAbsPath && allDistinct targets

def validPort (p : Nat) : Bool :=
  decide (p > 0) && decide (p ≤ 65535)

def allPorts (svcs : List Service) : List Nat :=
  svcs.flatMap (fun s => s.ports)

def portsUnique (h : HostConfig) : Bool :=
  let ps := allPorts h.services
  ps.all validPort && allDistinct ps

def allDepsIn (names : List String) (s : Service) : Bool :=
  s.deps.all (fun d => names.contains d)

def depsExist (svcs : List Service) : Bool :=
  let names := svcs.map (fun s => s.name)
  allDistinct names && svcs.all (allDepsIn names)

def readyService (emitted : List String) (s : Service) : Bool :=
  s.deps.all (fun d => emitted.contains d)

def pickReady (emitted : List String) : List Service → Option (Service × List Service)
  | [] => none
  | s :: rest =>
    if readyService emitted s then
      some (s, rest)
    else
      match pickReady emitted rest with
      | none => none
      | some (picked, rem) => some (picked, s :: rem)

def topoLoop : Nat → List Service → List Service → Option (List Service)
  | 0, acc, [] => some acc.reverse
  | 0, _, _ :: _ => none
  | fuel + 1, acc, remaining =>
    let emitted := acc.map (fun s => s.name)
    match pickReady emitted remaining with
    | none => none
    | some (picked, rest) => topoLoop fuel (picked :: acc) rest

def topoSort (svcs : List Service) : Option (List Service) :=
  if depsExist svcs then
    topoLoop svcs.length [] svcs
  else
    none

def servicesAcyclic (h : HostConfig) : Bool :=
  (topoSort h.services).isSome

def respectsDepsPrefix : List Service → List Service → Prop
  | _, [] => True
  | emitted, s :: rest =>
    (∀ d ∈ s.deps, d ∈ emitted.map (fun t => t.name)) ∧
      respectsDepsPrefix (emitted ++ [s]) rest

theorem pickReady_spec {emitted : List String} {remaining : List Service}
    {picked : Service} {rest : List Service}
    (h : pickReady emitted remaining = some (picked, rest)) :
    readyService emitted picked = true ∧
    List.Perm remaining (picked :: rest) := by
  induction remaining generalizing picked rest with
  | nil => simp [pickReady] at h
  | cons s xs ih =>
    simp only [pickReady] at h
    split at h
    · rename_i hr
      injection h with hp
      have h1 : picked = s := (congrArg Prod.fst hp).symm
      have h2 : rest = xs := (congrArg Prod.snd hp).symm
      subst h1; subst h2
      exact ⟨hr, List.Perm.refl _⟩
    · cases hrec : pickReady emitted xs with
      | none => simp [hrec] at h
      | some pair =>
        rcases pair with ⟨p, rem⟩
        simp [hrec] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        obtain ⟨hready, hperm⟩ := ih hrec
        refine ⟨hready, ?_⟩
        exact (List.Perm.cons s hperm).trans (List.Perm.swap p s rem)

theorem readyService_iff {emitted : List String} {s : Service} :
    readyService emitted s = true ↔ ∀ d ∈ s.deps, d ∈ emitted := by
  simp [readyService]

theorem respectsDepsPrefix_append_one {pre : List Service} {s : Service}
    (hpre : respectsDepsPrefix [] pre)
    (hdeps : ∀ d ∈ s.deps, d ∈ pre.map (fun t => t.name)) :
    respectsDepsPrefix [] (pre ++ [s]) := by
  have aux : ∀ (emitted xs : List Service),
      respectsDepsPrefix emitted xs →
      (∀ d ∈ s.deps, d ∈ (emitted ++ xs).map (fun t => t.name)) →
      respectsDepsPrefix emitted (xs ++ [s]) := by
    intro emitted xs
    induction xs generalizing emitted with
    | nil =>
      intro _ hd
      simp [respectsDepsPrefix] at hd ⊢
      exact hd
    | cons x xs ih =>
      intro hx hd
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨hx1, ?_⟩
      apply ih (emitted ++ [x]) hx2
      intro d hdmem
      have := hd d hdmem
      simpa [List.append_assoc] using this
  apply aux [] pre hpre
  simpa using hdeps

theorem topoLoop_sound : ∀ (fuel : Nat) (acc remaining ordered : List Service),
    fuel = remaining.length →
    respectsDepsPrefix [] acc.reverse →
    topoLoop fuel acc remaining = some ordered →
    ordered.length = acc.length + remaining.length ∧
    List.Perm ordered (acc.reverse ++ remaining) ∧
    respectsDepsPrefix [] ordered := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc remaining ordered hlen hpre h
    cases remaining with
    | nil =>
      simp [topoLoop] at h
      subst h
      refine ⟨by simp, by simp, hpre⟩
    | cons r rs =>
      simp [topoLoop] at h
  | succ n ih =>
    intro acc remaining ordered hlen hpre h
    simp only [topoLoop] at h
    cases hpick : pickReady (acc.map (fun s => s.name)) remaining with
    | none => simp [hpick] at h
    | some pair =>
      rcases pair with ⟨picked, rest⟩
      simp [hpick] at h
      obtain ⟨hready, hperm⟩ := pickReady_spec hpick
      have hlen_rem : remaining.length = rest.length + 1 := by
        simpa using hperm.length_eq
      have hn : n = rest.length := by omega
      have hdeps : ∀ d ∈ picked.deps, d ∈ acc.reverse.map (fun t => t.name) := by
        intro d hd
        have hd' : d ∈ acc.map (fun s => s.name) := (readyService_iff.mp hready) d hd
        simpa [List.map_reverse] using hd'
      have hpre' : respectsDepsPrefix [] (picked :: acc).reverse := by
        simpa [List.reverse_cons] using respectsDepsPrefix_append_one hpre hdeps
      obtain ⟨hlen', hperm', hresp'⟩ := ih (picked :: acc) rest ordered hn hpre' h
      refine ⟨?_, ?_, hresp'⟩
      · simp at hlen' ⊢
        omega
      · have hstep : List.Perm ((picked :: acc).reverse ++ rest) (acc.reverse ++ remaining) := by
          have : (picked :: acc).reverse ++ rest = acc.reverse ++ (picked :: rest) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [this]
          exact List.Perm.append_left acc.reverse hperm.symm
        exact hperm'.trans hstep

theorem topoSort_implies_depsExist {svcs ordered : List Service}
    (h : topoSort svcs = some ordered) : depsExist svcs = true := by
  unfold topoSort at h
  split at h
  · assumption
  · simp at h

theorem topoSort_sound {svcs ordered : List Service}
    (h : topoSort svcs = some ordered) :
    ordered.length = svcs.length ∧
    List.Perm ordered svcs ∧
    respectsDepsPrefix [] ordered := by
  unfold topoSort at h
  split at h
  · have hres := topoLoop_sound svcs.length [] svcs ordered rfl trivial h
    simpa using hres
  · simp at h

theorem respectsDepsPrefix_exists_index {emitted tail : List Service}
    (h : respectsDepsPrefix emitted tail) :
    ∀ s ∈ tail, ∀ d ∈ s.deps,
      ∃ i j, ∃ hi : i < (emitted ++ tail).length, ∃ hj : j < (emitted ++ tail).length,
        (emitted ++ tail)[i].name = d ∧ (emitted ++ tail)[j] = s ∧ i < j := by
  induction tail generalizing emitted with
  | nil =>
    intro s hs
    simp at hs
  | cons t ts ih =>
    intro s hs d hd
    obtain ⟨ht, hts⟩ := h
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hmem
    · have hdmem : d ∈ emitted.map (fun x => x.name) := ht d hd
      rw [List.mem_map] at hdmem
      obtain ⟨e, hemem, hename⟩ := hdmem
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hemem
      have hi' : i < (emitted ++ (s :: ts)).length := by
        simp; omega
      have hj' : emitted.length < (emitted ++ (s :: ts)).length := by
        simp
      refine ⟨i, emitted.length, hi', hj', ?_, ?_, hi⟩
      · simp [List.getElem_append_left hi, hei, hename]
      · simp [List.getElem_append_right]
    · have hrec := ih hts s hmem d hd
      obtain ⟨i, j, hi, hj, hname, hval, hlt⟩ := hrec
      have heq : emitted ++ [t] ++ ts = emitted ++ t :: ts := by
        simp [List.append_assoc]
      simp only [heq] at hi hj hname hval
      exact ⟨i, j, hi, hj, hname, hval, hlt⟩

theorem topoSort_respects_deps {svcs ordered : List Service}
    (h : topoSort svcs = some ordered) :
    ordered.length = svcs.length ∧
    ∀ s ∈ ordered, ∀ d ∈ s.deps,
      ∃ i j, ∃ hi : i < ordered.length, ∃ hj : j < ordered.length,
        ordered[i].name = d ∧ ordered[j] = s ∧ i < j := by
  obtain ⟨hlen, _, hresp⟩ := topoSort_sound h
  refine ⟨hlen, ?_⟩
  have := respectsDepsPrefix_exists_index hresp
  simpa using this

theorem pickReady_of_exists {emitted : List String} {remaining : List Service}
    (hex : ∃ s ∈ remaining, readyService emitted s = true) :
    ∃ picked rest, pickReady emitted remaining = some (picked, rest) := by
  induction remaining with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    simp at hmem
  | cons s xs ih =>
    simp only [pickReady]
    by_cases hr : readyService emitted s = true
    · exact ⟨s, xs, by simp [hr]⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ t ∈ xs, readyService emitted t = true := by
        obtain ⟨t, ht, htr⟩ := hex
        simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact absurd htr hr
        · exact ⟨t, hmem, htr⟩
      obtain ⟨p, rem, hrec⟩ := ih hex'
      exact ⟨p, s :: rem, by simp [hrec]⟩

theorem find_first_ready_in_perm {cand emitted remaining : List Service}
    (hperm : List.Perm cand (emitted ++ remaining))
    (hresp : respectsDepsPrefix [] cand)
    (hrem_ne : remaining ≠ []) :
    ∃ s ∈ remaining, readyService (emitted.map (fun x => x.name)) s = true := by
  have aux : ∀ (pre xs : List Service),
      pre ++ xs = cand →
      respectsDepsPrefix pre xs →
      (∀ x ∈ pre, x.name ∈ emitted.map (fun e => e.name)) →
      (∃ x ∈ xs, x ∈ remaining) →
      ∃ s ∈ remaining, readyService (emitted.map (fun e => e.name)) s = true := by
    intro pre xs
    induction xs generalizing pre with
    | nil =>
      intro _ _ _ ⟨x, hx, _⟩
      simp at hx
    | cons x xs ih =>
      intro hsplit hrx hpre ⟨y, hy, hyr⟩
      obtain ⟨hxdeps, hxs⟩ := hrx
      by_cases hxr : x ∈ remaining
      · refine ⟨x, hxr, ?_⟩
        rw [readyService_iff]
        intro d hd
        have hdpre : d ∈ pre.map (fun t => t.name) := hxdeps d hd
        rw [List.mem_map] at hdpre
        obtain ⟨t, htmem, htname⟩ := hdpre
        simpa [htname] using hpre t htmem
      · have hxmem_cand : x ∈ cand := by
          rw [← hsplit]
          simp
        have hxmem : x ∈ emitted ++ remaining := hperm.mem_iff.mp hxmem_cand
        rw [List.mem_append] at hxmem
        have hxem : x ∈ emitted := by
          rcases hxmem with he | hr
          · exact he
          · exact absurd hr hxr
        have hsplit' : (pre ++ [x]) ++ xs = cand := by
          simpa [List.append_assoc] using hsplit
        apply ih (pre ++ [x]) hsplit' hxs
        · intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hpre z hz
          · exact List.mem_map_of_mem hxem
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact absurd hyr hxr
          · exact ⟨y, hy', hyr⟩
  cases remaining with
  | nil => contradiction
  | cons r rs =>
    apply aux [] cand (by simp) hresp (by intro x hx; simp at hx)
    refine ⟨r, ?_, by simp⟩
    exact hperm.mem_iff.mpr (by simp)

theorem topoLoop_complete : ∀ (fuel : Nat) (acc remaining cand : List Service),
    fuel = remaining.length →
    List.Perm cand (acc.reverse ++ remaining) →
    respectsDepsPrefix [] cand →
    (topoLoop fuel acc remaining).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc remaining _ hlen _ _
    cases remaining with
    | nil => simp [topoLoop]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc remaining cand hlen hperm hresp
    have hrem_ne : remaining ≠ [] := by
      intro hnil
      subst hnil
      simp at hlen
    have hperm' : List.Perm cand (acc.reverse ++ remaining) := hperm
    have hex := find_first_ready_in_perm hperm' hresp hrem_ne
    have hex' : ∃ s ∈ remaining, readyService (acc.map (fun x => x.name)) s = true := by
      obtain ⟨s, hs, hr⟩ := hex
      refine ⟨s, hs, ?_⟩
      rw [readyService_iff] at hr ⊢
      intro d hd
      have := hr d hd
      simpa [List.map_reverse] using this
    obtain ⟨picked, rest, hpick⟩ := pickReady_of_exists hex'
    simp only [topoLoop, hpick]
    obtain ⟨_, hp_perm⟩ := pickReady_spec hpick
    have hlen_rem : remaining.length = rest.length + 1 := by
      simpa using hp_perm.length_eq
    have hn : n = rest.length := by omega
    have hperm_next : List.Perm cand ((picked :: acc).reverse ++ rest) := by
      have hstep : List.Perm ((picked :: acc).reverse ++ rest) (acc.reverse ++ remaining) := by
        have : (picked :: acc).reverse ++ rest = acc.reverse ++ (picked :: rest) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [this]
        exact List.Perm.append_left acc.reverse hp_perm.symm
      exact hperm.trans hstep.symm
    exact ih (picked :: acc) rest cand hn hperm_next hresp

theorem topoSort_iff_exists_valid_order (svcs : List Service) :
    (topoSort svcs).isSome = true ↔
      depsExist svcs = true ∧
      ∃ cand, List.Perm cand svcs ∧ respectsDepsPrefix [] cand := by
  constructor
  · intro h
    cases ht : topoSort svcs with
    | none => simp [ht] at h
    | some ordered =>
      exact ⟨topoSort_implies_depsExist ht, ordered, (topoSort_sound ht).2.1, (topoSort_sound ht).2.2⟩
  · rintro ⟨hd, cand, hperm, hresp⟩
    simp only [topoSort, hd, ↓reduceIte]
    exact topoLoop_complete svcs.length [] svcs cand rfl (by simpa using hperm) hresp

def mutableDirSafe (d : MutableDir) : Bool :=
  cleanAbsPath d.path &&
  cleanAbsPath d.root &&
  pathInsideRoot d.path d.root &&
  !pathInsideRoot d.path "/leanos/store" &&
  !pathInsideRoot d.path "/etc"

def mutableFileSafe (f : MutableFile) : Bool :=
  cleanAbsPath f.path &&
  cleanAbsPath f.root &&
  pathInsideRoot f.path f.root &&
  !pathInsideRoot f.path "/leanos/store" &&
  !pathInsideRoot f.path "/etc"

def mutablePathsSafe (h : HostConfig) : Bool :=
  h.mutableDirs.all mutableDirSafe && h.mutableFiles.all mutableFileSafe

def findCell (cells : List SealedCell) (name : String) : Option SealedCell :=
  cells.find? (fun c => c.name == name)

def readyFileAllowed (c : SealedCell) (rf : String) : Bool :=
  cleanAbsPath rf &&
    (pathInsideRoot rf c.root || c.allowPaths.any (fun ap => pathInsideRoot rf ap))

def serviceCellSafe (cells : List SealedCell) (s : Service) : Bool :=
  match s.cell with
  | none => true
  | some cname =>
    match findCell cells cname with
    | none => false
    | some c => readyFileAllowed c s.readyFile

def cellsIsolated (h : HostConfig) : Bool :=
  let names := h.cells.map (fun c => c.name)
  let roots := h.cells.map (fun c => c.root)
  names.all (fun n => !n.isEmpty) &&
  allDistinct names &&
  roots.all cleanAbsPath &&
  allDistinct roots &&
  h.cells.all (fun c => c.allowPaths.all cleanAbsPath) &&
  h.services.all (serviceCellSafe h.cells)

def isHexChar (c : Char) : Bool :=
  (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')

def isValidSha256 (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isHexChar

def asciiLower (c : Char) : Char :=
  if c >= 'A' && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

def listContains [DecidableEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | x :: xs => listPrefix needle (x :: xs) || listContains needle xs

def hasSecretMarker (s : String) : Bool :=
  let low := s.toList.map asciiLower
  listContains "password=".toList low ||
  listContains "token=".toList low ||
  listContains "guard=".toList low

def adapterClean : SourceAdapter → Bool
  | .url uri sha256 => isValidSha256 sha256 && !hasSecretMarker uri
  | .git repo rev sha256 => isValidSha256 sha256 && !hasSecretMarker repo && !hasSecretMarker rev
  | .steamDepot app depot manifest sha256 _ =>
    isValidSha256 sha256 && decide (app > 0) && decide (depot > 0) && decide (manifest > 0)
  | .magnet infoHash sha256 => isValidSha256 sha256 && !hasSecretMarker infoHash

def adaptersClean (h : HostConfig) : Bool :=
  h.packages.all (fun p => adapterClean p.source)

def validModChar (c : Char) : Bool :=
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_' || c == '-'

def validModuleName (m : String) : Bool :=
  match m.toList with
  | [] => false
  | c :: cs => c != '-' && validModChar c && cs.all validModChar

def kernelModulesValid (h : HostConfig) : Bool :=
  h.kernelModules.all validModuleName && allDistinct h.kernelModules

def persistPathSafe (p : String) : Bool :=
  cleanAbsPath p && !pathInsideRoot p "/leanos/store"

def persistPathsSafe (h : HostConfig) : Bool :=
  h.persistPaths.all persistPathSafe && allDistinct h.persistPaths

def HostValid (h : HostConfig) : Bool :=
  mountsDisjoint h &&
  portsUnique h &&
  servicesAcyclic h &&
  mutablePathsSafe h &&
  cellsIsolated h &&
  adaptersClean h &&
  kernelModulesValid h &&
  persistPathsSafe h

theorem hostValid_implies_mountsDisjoint {h : HostConfig} (hv : HostValid h = true) :
    mountsDisjoint h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.1.1.1.1.1

theorem hostValid_implies_portsUnique {h : HostConfig} (hv : HostValid h = true) :
    portsUnique h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.1.1.1.1.2

theorem hostValid_implies_acyclic {h : HostConfig} (hv : HostValid h = true) :
    servicesAcyclic h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.1.1.1.2

theorem hostValid_implies_mutableSafe {h : HostConfig} (hv : HostValid h = true) :
    mutablePathsSafe h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.1.1.2

theorem hostValid_implies_cellsIsolated {h : HostConfig} (hv : HostValid h = true) :
    cellsIsolated h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.1.2

theorem hostValid_implies_adaptersClean {h : HostConfig} (hv : HostValid h = true) :
    adaptersClean h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.1.2

theorem hostValid_implies_kernelModulesValid {h : HostConfig} (hv : HostValid h = true) :
    kernelModulesValid h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.1.2

theorem hostValid_implies_persistPathsSafe {h : HostConfig} (hv : HostValid h = true) :
    persistPathsSafe h = true := by
  simp only [HostValid, Bool.and_eq_true] at hv
  exact hv.2

theorem portsUnique_iff (h : HostConfig) :
    portsUnique h = true ↔ (∀ p ∈ allPorts h.services, 0 < p ∧ p ≤ 65535) ∧ (allPorts h.services).Nodup := by
  simp only [portsUnique, Bool.and_eq_true, List.all_eq_true, validPort, decide_eq_true_eq, allDistinct_iff_nodup, gt_iff_lt]

theorem hostValid_ports {h : HostConfig} (hv : HostValid h = true) :
    (∀ p ∈ allPorts h.services, 0 < p ∧ p ≤ 65535) ∧ (allPorts h.services).Nodup :=
  (portsUnique_iff h).mp (hostValid_implies_portsUnique hv)

theorem hostValid_order {h : HostConfig} (hv : HostValid h = true) :
    depsExist h.services = true ∧ ∃ cand, List.Perm cand h.services ∧ respectsDepsPrefix [] cand :=
  (topoSort_iff_exists_valid_order _).mp (hostValid_implies_acyclic hv)

theorem listPrefix_iff [DecidableEq α] : ∀ (a b : List α), listPrefix a b = true ↔ a <+: b
  | [], _ => by simp [listPrefix]
  | _ :: _, [] => by simp [listPrefix]
  | x :: xs, y :: ys => by simp [listPrefix, listPrefix_iff xs ys, List.cons_prefix_cons]

theorem listContains_iff [DecidableEq α] (a : List α) : ∀ b : List α, listContains a b = true ↔ a <:+: b
  | [] => by simp [listContains]
  | y :: ys => by simp [listContains, listPrefix_iff, listContains_iff a ys, List.infix_cons_iff]

def adapterTexts : SourceAdapter → List String
  | .url uri _ => [uri]
  | .git repo rev _ => [repo, rev]
  | .steamDepot .. => []
  | .magnet infoHash _ => [infoHash]

theorem hostValid_no_secret {h : HostConfig} (hv : HostValid h = true) {p : Package} (known : p ∈ h.packages) {text : String}
    (used : text ∈ adapterTexts p.source) {mark : String} (secret : mark ∈ ["password=", "token=", "guard="]) :
    ¬ mark.toList <:+: text.toList.map asciiLower := by
  have clean := List.all_eq_true.mp (hostValid_implies_adaptersClean hv) p known
  have none' : hasSecretMarker text = false := by
    revert clean used
    cases p.source <;> simp only [adapterTexts, adapterClean, List.mem_cons, List.not_mem_nil, or_false, false_implies,
      Bool.and_eq_true, Bool.not_eq_true']
    · rintro rfl h; exact h.2
    · rintro (rfl | rfl) h
      · exact h.1.2
      · exact h.2
    · rintro rfl h; exact h.2
  simp only [hasSecretMarker, Bool.or_eq_false_iff] at none'
  intro there
  simp only [List.mem_cons, List.not_mem_nil, or_false] at secret
  rcases secret with rfl | rfl | rfl <;> rw [(listContains_iff _ _).mpr there] at none' <;> simp at none'

end LeanOS
