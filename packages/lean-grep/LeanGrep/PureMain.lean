import LeanGrep.Spec
import LeanGrep.Engine
import LeanGrep.Plan
import LeanGrep.PureSwar

namespace LeanGrep.PureMain

open LeanGrep
open LeanGrep.PureSwar

structure Config where
  count : Bool := false
  lineNum : Bool := false
  listFiles : Bool := false
  quiet : Bool := false
  ignoreCase : Bool := false
  hidden : Bool := false
  recursive : Bool := false
  withFilename : Option Bool := none
  threads : Nat := 32
  pats : Array String := #[]
  paths : Array String := #[]

private structure PatPlan where
  bytes : ByteArray
  m : USize
  a1 : USize
  a2 : USize
  b1 : UInt8
  b2 : UInt8
  b1Alt : UInt8
  b2Alt : UInt8
  single : Bool

private structure ChunkResult where
  hits : Nat := 0
  newlines : Nat := 0
  out : ByteArray := ByteArray.emptyWithCapacity 0
  lines : Array (Nat × Nat × Nat) := #[]
  deriving Inhabited

@[inline] private def asciiLower (b : UInt8) : UInt8 :=
  if b >= 65 && b <= 90 then b + 32 else b

@[inline] private def asciiUpper (b : UInt8) : UInt8 :=
  if b >= 97 && b <= 122 then b - 32 else b

private def mkPatPlan (p : ByteArray) (hp : 0 < p.size) (ci : Bool) : PatPlan :=
  let pl := choosePlan p hp
  let a1 := pl.a1
  let a2 := pl.a2
  let b1raw := p.get! a1
  let b2raw := p.get! a2
  let b1 := if ci then asciiLower b1raw else b1raw
  let b2 := if ci then asciiLower b2raw else b2raw
  { bytes := if ci then Id.run do
      let mut out := ByteArray.emptyWithCapacity p.size
      for i in [0:p.size] do
        out := out.push (asciiLower (p.get! i))
      return out
    else p
    m := p.size.toUSize
    a1 := a1.toUSize
    a2 := a2.toUSize
    b1 := b1
    b2 := b2
    b1Alt := if ci then asciiUpper b1 else b1
    b2Alt := if ci then asciiUpper b2 else b2
    single := p.size == 1 }

private theorem usize_size_eq : USize.size = 2 ^ System.Platform.numBits := rfl

private theorem uadd_lt {i : USize} {k : Nat} {n : Nat}
    (h1 : i.toNat + k < n) (h2 : n < USize.size) :
    (i + k.toUSize).toNat < n := by
  have hsz := usize_size_eq
  have hk : k < USize.size := by omega
  have hkt : k.toUSize.toNat = k := by
    change (USize.ofNat k).toNat = k
    exact USize.toNat_ofNat_of_lt' hk
  rw [USize.toNat_add, hkt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem usize_add_toNat_eq {a b : USize} {n : Nat}
    (h1 : a.toNat + b.toNat < n) (h2 : n < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hsz := usize_size_eq
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem usize_sub_toNat_eq {a b : USize} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hlt := a.toNat_lt_size
  have hblt := b.toNat_lt_size
  rw [USize.toNat_sub]
  have hsz := usize_size_eq
  rw [hsz] at hlt hblt
  rw [show 2 ^ System.Platform.numBits - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ System.Platform.numBits by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_8_toNat : (8 : USize).toNat = 8 := by
  have hge : 8 < USize.size := by
    have hsz := usize_size_eq
    have hnb := System.Platform.numBits_eq
    rcases hnb with h | h <;> rw [h] at hsz <;> omega
  exact USize.toNat_ofNat_of_lt' hge

@[inline] private def loadU64 (buf : ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ buf.size) (hw : buf.size < USize.size) : UInt64 :=
  let b0 := (buf.uget i (by omega)).toUInt64
  let b1 := (buf.uget (i + (1 : Nat).toUSize) (uadd_lt (k := 1) (by omega) hw)).toUInt64
  let b2 := (buf.uget (i + (2 : Nat).toUSize) (uadd_lt (k := 2) (by omega) hw)).toUInt64
  let b3 := (buf.uget (i + (3 : Nat).toUSize) (uadd_lt (k := 3) (by omega) hw)).toUInt64
  let b4 := (buf.uget (i + (4 : Nat).toUSize) (uadd_lt (k := 4) (by omega) hw)).toUInt64
  let b5 := (buf.uget (i + (5 : Nat).toUSize) (uadd_lt (k := 5) (by omega) hw)).toUInt64
  let b6 := (buf.uget (i + (6 : Nat).toUSize) (uadd_lt (k := 6) (by omega) hw)).toUInt64
  let b7 := (buf.uget (i + (7 : Nat).toUSize) (uadd_lt (k := 7) (by omega) hw)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

@[inline] private def laneHit (mask : UInt64) (k : UInt64) : Bool :=
  (mask &&& ((0x80 : UInt64) <<< (k <<< 3))) != 0

@[inline] private def appendSlice (dst src : ByteArray) (s e : Nat) : ByteArray :=
  if e > s then src.copySlice s dst dst.size (e - s) false else dst

@[inline] private def appendNat (dst : ByteArray) (n : Nat) : ByteArray :=
  let b := (toString n).toUTF8
  b.copySlice 0 dst dst.size b.size false

@[inline] private def appendPrefix (dst pfx : ByteArray) (hasPfx : Bool) : ByteArray :=
  if hasPfx then
    (pfx.copySlice 0 dst dst.size pfx.size false).push 58
  else
    dst

@[inline] private def matchByteCI (w : UInt64) (lo hi : UInt8) : UInt64 :=
  if lo == hi then matchByte64 w lo else matchByte64 w lo ||| matchByte64 w hi

@[inline] private def eqByte (a b : UInt8) (ci : Bool) : Bool :=
  if ci then asciiLower a == b else a == b

@[inline] private def eqAnchor (a lo hi : UInt8) : Bool :=
  a == lo || a == hi

private partial def matchAtLoop (buf pat : ByteArray) (pos j m : USize) (ci : Bool) : Bool :=
  if j >= m then true
  else
    let a := buf.get! (pos + j).toNat
    let b := pat.get! j.toNat
    if eqByte a b ci then matchAtLoop buf pat pos (j + 1) m ci else false

private partial def matchAtCSLoop (buf pat : ByteArray) (pos j m : USize) : Bool :=
  if j >= m then true
  else if h1 : (pos + j).toNat < buf.size then
    if h2 : j.toNat < pat.size then
      if buf.uget (pos + j) h1 == pat.uget j h2 then matchAtCSLoop buf pat pos (j + 1) m else false
    else false
  else false

@[inline] private def matchAt (buf : ByteArray) (pos : USize) (pp : PatPlan) (ci : Bool) : Bool :=
  if pp.single then
    eqAnchor (buf.get! pos.toNat) pp.b1 pp.b1Alt
  else if !ci then
    matchAtCSLoop buf pp.bytes pos 0 pp.m
  else
    matchAtLoop buf pp.bytes pos 0 pp.m ci

private partial def findLineEndTail (buf : ByteArray) (i cEnd : USize) : USize :=
  if i < cEnd then
    if h : i.toNat < buf.size then
      if buf.uget i h == 10 then i else findLineEndTail buf (i + 1) cEnd
    else cEnd
  else cEnd

private partial def findLineEndLanes (buf : ByteArray) (i : USize) (mask : UInt64) (k : Nat)
    (h : i.toNat + 8 ≤ buf.size) (hw : buf.size < USize.size) : Option USize :=
  if hk : k < 8 then
    if laneHit mask k.toUInt64 then
      let idx := i + k.toUSize
      if buf.uget idx (uadd_lt (by omega) hw) == 10 then some idx
      else findLineEndLanes buf i mask (k + 1) h hw
    else findLineEndLanes buf i mask (k + 1) h hw
  else none

private partial def findLineEndLoop (buf : ByteArray) (i fastEnd cEnd : USize)
    (hfe : fastEnd.toNat + 7 ≤ buf.size) (hw : buf.size < USize.size) : USize :=
  if h : i < fastEnd then
    have hi : i.toNat + 8 ≤ buf.size := by
      have : i.toNat < fastEnd.toNat := h
      omega
    let w := loadU64 buf i hi hw
    let m := matchByte64 w 10
    if m == 0 then
      findLineEndLoop buf (i + 8) fastEnd cEnd hfe hw
    else
      match findLineEndLanes buf i m 0 hi hw with
      | some idx => idx
      | none => findLineEndLoop buf (i + 8) fastEnd cEnd hfe hw
  else
    findLineEndTail buf i cEnd

private theorem usize_7_toNat : (7 : USize).toNat = 7 := by
  have hge : 7 < USize.size := by
    have hsz := usize_size_eq
    have hnb := System.Platform.numBits_eq
    rcases hnb with h | h <;> rw [h] at hsz <;> omega
  exact USize.toNat_ofNat_of_lt' hge

@[inline] private def findLineEnd (buf : ByteArray) (i cEnd : USize)
    (hc : cEnd.toNat ≤ buf.size) (hw : buf.size < USize.size) : USize :=
  if h : cEnd.toNat ≥ 8 then
    let fastEnd := cEnd - 7
    have hfe : fastEnd.toNat + 7 ≤ buf.size := by
      have h7 := usize_7_toNat
      have hsub := usize_sub_toNat_eq (a := cEnd) (b := 7) (by rw [h7]; omega)
      rw [h7] at hsub
      change (cEnd - 7).toNat + 7 ≤ buf.size
      omega
    findLineEndLoop buf i fastEnd cEnd hfe hw
  else
    findLineEndTail buf i cEnd

private partial def findLineStartTail (buf : ByteArray) (cStart i : USize) : USize :=
  if i > cStart then
    let p := i - 1
    if buf.get! p.toNat == 10 then i else findLineStartTail buf cStart p
  else cStart

private partial def findLineStartLanes (buf : ByteArray) (s : USize) (mask : UInt64) (k : Nat)
    (h : s.toNat + 8 ≤ buf.size) (hw : buf.size < USize.size) : Option USize :=
  if hk : k < 8 then
    if laneHit mask k.toUInt64 then
      let idx := s + k.toUSize
      if buf.uget idx (uadd_lt (by omega) hw) == 10 then some (idx + 1)
      else if k == 0 then none else findLineStartLanes buf s mask (k - 1) h hw
    else if k == 0 then none else findLineStartLanes buf s mask (k - 1) h hw
  else none

private partial def findLineStartLoop (buf : ByteArray) (cStart fastStart i : USize)
    (hci : i.toNat ≤ buf.size) (hw : buf.size < USize.size) : USize :=
  if fastStart < i then
    if i.toNat ≤ buf.size then
      if hg : i.toNat ≥ 8 then
        let s := i - 8
        have hs : s.toNat + 8 ≤ buf.size := by
          have hsub := usize_sub_toNat_eq (a := i) (b := 8) (by rw [usize_8_toNat]; omega)
          rw [usize_8_toNat] at hsub
          change (i - 8).toNat + 8 ≤ buf.size
          omega
        let w := loadU64 buf s hs hw
        let m := matchByte64 w 10
        if m == 0 then
          findLineStartLoop buf cStart fastStart s (by omega) hw
        else
          match findLineStartLanes buf s m 7 hs hw with
          | some ls => ls
          | none => findLineStartLoop buf cStart fastStart s (by omega) hw
      else findLineStartTail buf cStart i
    else findLineStartTail buf cStart i
  else findLineStartTail buf cStart i

@[inline] private def findLineStart (buf : ByteArray) (cStart i : USize)
    (hw : buf.size < USize.size) : USize :=
  if hi : i.toNat ≤ buf.size then
    if _ : cStart.toNat + 7 < buf.size then
      findLineStartLoop buf cStart (cStart + 7) i hi hw
    else findLineStartTail buf cStart i
  else findLineStartTail buf cStart i

private partial def countNLLanes (buf : ByteArray) (i : USize) (mask : UInt64) (k : Nat) (acc : Nat)
    (h : i.toNat + 8 ≤ buf.size) (hw : buf.size < USize.size) : Nat :=
  if hk : k < 8 then
    let acc' :=
      if laneHit mask k.toUInt64 then
        if buf.uget (i + k.toUSize) (uadd_lt (by omega) hw) == 10 then acc + 1 else acc
      else acc
    countNLLanes buf i mask (k + 1) acc' h hw
  else acc

private partial def countNLTail (buf : ByteArray) (i stop : USize) (acc : Nat) : Nat :=
  if i < stop then
    if h : i.toNat < buf.size then
      let acc' := if buf.uget i h == 10 then acc + 1 else acc
      countNLTail buf (i + 1) stop acc'
    else acc
  else acc

private partial def countNL (buf : ByteArray) (i stop : USize) (acc : Nat)
    (hw : buf.size < USize.size) : Nat :=
  if h : i.toNat + 8 ≤ stop.toNat then
    if hs : stop.toNat ≤ buf.size then
      let w := loadU64 buf i (by omega) hw
      let m := matchByte64 w 10
      let acc' := if m == 0 then acc else countNLLanes buf i m 0 acc (by omega) hw
      countNL buf (i + 8) stop acc' hw
    else countNLTail buf i stop acc
  else
    countNLTail buf i stop acc

private partial def firstMatchingLane (buf : ByteArray) (pos : USize) (pp : PatPlan) (ci : Bool)
    (hit : UInt64) (k : Nat) : Option USize :=
  if k < 8 then
    if laneHit hit k.toUInt64 then
      let cand := pos + k.toUSize
      if matchAt buf cand pp ci then some cand
      else firstMatchingLane buf pos pp ci hit (k + 1)
    else firstMatchingLane buf pos pp ci hit (k + 1)
  else none

private partial def scanSingleTail (buf : ByteArray) (cStart cEnd pos lastPos : USize)
    (pp : PatPlan) (ci countOnly listOnly lineNum : Bool) (pfx : ByteArray) (hasPfx : Bool)
    (prevPos : USize) (curLine hits : Nat) (out : ByteArray) (lines : Array (Nat × Nat × Nat))
    (hc : cEnd.toNat ≤ buf.size) (hw : buf.size < USize.size) : ChunkResult :=
  if pos > lastPos then
    let nls := if lineNum then curLine - 1 + countNL buf prevPos cEnd 0 hw else 0
    { hits := hits, newlines := nls, out := out, lines := lines }
  else
    let ok :=
      if pp.single then
        eqAnchor (buf.get! pos.toNat) pp.b1 pp.b1Alt
      else
        eqAnchor (buf.get! (pos + pp.a1).toNat) pp.b1 pp.b1Alt &&
        eqAnchor (buf.get! (pos + pp.a2).toNat) pp.b2 pp.b2Alt &&
        matchAt buf pos pp ci
    if ok then
      if listOnly then
        { hits := 1 }
      else
        let le := findLineEnd buf (pos + pp.m) cEnd hc hw
        let hits' := hits + 1
        let nextPos := if le < cEnd then le + 1 else cEnd
        if countOnly then
          scanSingleTail buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits' out lines hc hw
        else
          let ls := findLineStart buf cStart pos hw
          if lineNum then
            let ln := curLine + countNL buf prevPos ls 0 hw
            let nextLine := if le < cEnd then ln + 1 else ln
            let lines' := lines.push (ln - 1, ls.toNat, le.toNat)
            scanSingleTail buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx nextPos nextLine hits' out lines' hc hw
          else
            let out' := (appendSlice (appendPrefix out pfx hasPfx) buf ls.toNat le.toNat).push 10
            scanSingleTail buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits' out' lines hc hw
    else
      scanSingleTail buf cStart cEnd (pos + 1) lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw

private partial def scanFastCS (buf : ByteArray) (cStart cEnd pos fastEnd lastPos : USize)
    (a1 a2 m : USize) (b1 b2 : UInt8) (pat : ByteArray) (single : Bool)
    (countOnly listOnly : Bool) (pfx : ByteArray) (hasPfx : Bool)
    (hits : Nat) (out : ByteArray)
    (h1 : fastEnd.toNat + a1.toNat + 8 ≤ buf.size)
    (h2 : fastEnd.toNat + a2.toNat + 8 ≤ buf.size)
    (hc : cEnd.toNat ≤ buf.size) (hw : buf.size < USize.size) : ChunkResult :=
  if h : pos < fastEnd then
    have hpt : pos.toNat < fastEnd.toNat := h
    let i1 := pos + a1
    have hi1 : i1.toNat + 8 ≤ buf.size := by
      have heq := usize_add_toNat_eq (a := pos) (b := a1) (n := buf.size) (by omega) hw
      change (pos + a1).toNat + 8 ≤ buf.size
      omega
    let w1 := loadU64 buf i1 hi1 hw
    let m1 := matchByte64 w1 b1
    if m1 == 0 then
      scanFastCS buf cStart cEnd (pos + 8) fastEnd lastPos a1 a2 m b1 b2 pat single countOnly listOnly pfx hasPfx hits out h1 h2 hc hw
    else
      let hit :=
        if single then m1
        else
          let i2 := pos + a2
          have hi2 : i2.toNat + 8 ≤ buf.size := by
            have heq := usize_add_toNat_eq (a := pos) (b := a2) (n := buf.size) (by omega) hw
            change (pos + a2).toNat + 8 ≤ buf.size
            omega
          let w2 := loadU64 buf i2 hi2 hw
          m1 &&& matchByte64 w2 b2
      if hit == 0 then
        scanFastCS buf cStart cEnd (pos + 8) fastEnd lastPos a1 a2 m b1 b2 pat single countOnly listOnly pfx hasPfx hits out h1 h2 hc hw
      else
        let pp : PatPlan := { bytes := pat, m := m, a1 := a1, a2 := a2, b1 := b1, b2 := b2, b1Alt := b1, b2Alt := b2, single := single }
        match firstMatchingLane buf pos pp false hit 0 with
        | none =>
          scanFastCS buf cStart cEnd (pos + 8) fastEnd lastPos a1 a2 m b1 b2 pat single countOnly listOnly pfx hasPfx hits out h1 h2 hc hw
        | some mp =>
          if listOnly then { hits := 1 }
          else
            let le := findLineEnd buf (mp + m) cEnd hc hw
            let hits' := hits + 1
            let nextPos := if le < cEnd then le + 1 else cEnd
            if countOnly then
              scanFastCS buf cStart cEnd nextPos fastEnd lastPos a1 a2 m b1 b2 pat single countOnly listOnly pfx hasPfx hits' out h1 h2 hc hw
            else
              let ls := findLineStart buf cStart mp hw
              let out' := (appendSlice (appendPrefix out pfx hasPfx) buf ls.toNat le.toNat).push 10
              scanFastCS buf cStart cEnd nextPos fastEnd lastPos a1 a2 m b1 b2 pat single countOnly listOnly pfx hasPfx hits' out' h1 h2 hc hw
  else
    let pp : PatPlan := { bytes := pat, m := m, a1 := a1, a2 := a2, b1 := b1, b2 := b2, b1Alt := b1, b2Alt := b2, single := single }
    scanSingleTail buf cStart cEnd pos lastPos pp false countOnly listOnly false pfx hasPfx pos 1 hits out #[] hc hw

private partial def scanSingleFast (buf : ByteArray) (cStart cEnd pos lastPos : USize)
    (pp : PatPlan) (ci countOnly listOnly lineNum : Bool) (pfx : ByteArray) (hasPfx : Bool)
    (prevPos : USize) (curLine hits : Nat) (out : ByteArray) (lines : Array (Nat × Nat × Nat))
    (hc : cEnd.toNat ≤ buf.size) (hw : buf.size < USize.size) : ChunkResult :=
  if pos.toNat + 7 ≤ lastPos.toNat then
    if h1 : pos.toNat + pp.a1.toNat + 8 ≤ buf.size then
      if h2 : pos.toNat + pp.a2.toNat + 8 ≤ buf.size then
        let i1 := pos + pp.a1
        have hi1 : i1.toNat + 8 ≤ buf.size := by
          have heq := usize_add_toNat_eq (a := pos) (b := pp.a1) (n := buf.size) (by omega) hw
          change (pos + pp.a1).toNat + 8 ≤ buf.size
          omega
        let w1 := loadU64 buf i1 hi1 hw
        let m1 := if ci then matchByteCI w1 pp.b1 pp.b1Alt else matchByte64 w1 pp.b1
        if m1 == 0 then
          scanSingleFast buf cStart cEnd (pos + 8) lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw
        else
          let hit :=
            if pp.single then m1
            else
              let i2 := pos + pp.a2
              have hi2 : i2.toNat + 8 ≤ buf.size := by
                have heq := usize_add_toNat_eq (a := pos) (b := pp.a2) (n := buf.size) (by omega) hw
                change (pos + pp.a2).toNat + 8 ≤ buf.size
                omega
              let w2 := loadU64 buf i2 hi2 hw
              let m2 := if ci then matchByteCI w2 pp.b2 pp.b2Alt else matchByte64 w2 pp.b2
              m1 &&& m2
          if hit == 0 then
            scanSingleFast buf cStart cEnd (pos + 8) lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw
          else
            match firstMatchingLane buf pos pp ci hit 0 with
            | none =>
              scanSingleFast buf cStart cEnd (pos + 8) lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw
            | some mp =>
              if listOnly then
                { hits := 1 }
              else
                let le := findLineEnd buf (mp + pp.m) cEnd hc hw
                let hits' := hits + 1
                let nextPos := if le < cEnd then le + 1 else cEnd
                if countOnly then
                  scanSingleFast buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits' out lines hc hw
                else
                  let ls := findLineStart buf cStart mp hw
                  if lineNum then
                    let ln := curLine + countNL buf prevPos ls 0 hw
                    let nextLine := if le < cEnd then ln + 1 else ln
                    let lines' := lines.push (ln - 1, ls.toNat, le.toNat)
                    scanSingleFast buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx nextPos nextLine hits' out lines' hc hw
                  else
                    let out' := (appendSlice (appendPrefix out pfx hasPfx) buf ls.toNat le.toNat).push 10
                    scanSingleFast buf cStart cEnd nextPos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits' out' lines hc hw
      else scanSingleTail buf cStart cEnd pos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw
    else scanSingleTail buf cStart cEnd pos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw
  else
    scanSingleTail buf cStart cEnd pos lastPos pp ci countOnly listOnly lineNum pfx hasPfx prevPos curLine hits out lines hc hw

private partial def lineHasPattern (buf : ByteArray) (ls le : USize) (pp : PatPlan) (ci : Bool) : Bool :=
  let len := le.toNat - ls.toNat
  if len < pp.m.toNat then false
  else
    let last := le - pp.m
    let rec go (p : USize) : Bool :=
      if p > last then false
      else
        let ok :=
          if pp.single then eqAnchor (buf.get! p.toNat) pp.b1 pp.b1Alt
          else
            eqAnchor (buf.get! (p + pp.a1).toNat) pp.b1 pp.b1Alt &&
            eqAnchor (buf.get! (p + pp.a2).toNat) pp.b2 pp.b2Alt &&
            matchAt buf p pp ci
        if ok then true else go (p + 1)
    go ls

private partial def lineHasAny (buf : ByteArray) (ls le : USize) (plans : Array PatPlan) (ci : Bool) (idx : Nat) : Bool :=
  if h : idx < plans.size then
    if lineHasPattern buf ls le plans[idx] ci then true
    else lineHasAny buf ls le plans ci (idx + 1)
  else false

private partial def scanMulti (buf : ByteArray) (cEnd pos : USize) (plans : Array PatPlan)
    (ci countOnly listOnly lineNum : Bool) (pfx : ByteArray) (hasPfx : Bool)
    (curLine hits : Nat) (out : ByteArray) (lines : Array (Nat × Nat × Nat))
    (hc : cEnd.toNat ≤ buf.size) (hw : buf.size < USize.size) : ChunkResult :=
  if pos >= cEnd then
    { hits := hits, newlines := curLine - 1, out := out, lines := lines }
  else
    let le := findLineEnd buf pos cEnd hc hw
    let nextPos := if le < cEnd then le + 1 else cEnd
    let nextLine := if le < cEnd then curLine + 1 else curLine
    if lineHasAny buf pos le plans ci 0 then
      if listOnly then { hits := 1 }
      else
        let hits' := hits + 1
        if countOnly then
          scanMulti buf cEnd nextPos plans ci countOnly listOnly lineNum pfx hasPfx nextLine hits' out lines hc hw
        else if lineNum then
          let lines' := lines.push (curLine - 1, pos.toNat, le.toNat)
          scanMulti buf cEnd nextPos plans ci countOnly listOnly lineNum pfx hasPfx nextLine hits' out lines' hc hw
        else
          let out' := (appendSlice (appendPrefix out pfx hasPfx) buf pos.toNat le.toNat).push 10
          scanMulti buf cEnd nextPos plans ci countOnly listOnly lineNum pfx hasPfx nextLine hits' out' lines hc hw
    else
      scanMulti buf cEnd nextPos plans ci countOnly listOnly lineNum pfx hasPfx nextLine hits out lines hc hw

private def scanChunk (buf : ByteArray) (cStart cEnd : Nat) (plans : Array PatPlan)
    (cfg : Config) (pfx : ByteArray) (hasPfx : Bool) : ChunkResult :=
  if hce : cEnd ≤ buf.size then
    if hws : buf.size < USize.size then
      let cs := cStart.toUSize
      let ce := cEnd.toUSize
      have hcet : ce.toNat = cEnd := USize.toNat_ofNat_of_lt' (by omega)
      have hc : ce.toNat ≤ buf.size := by omega
      let countOnly := cfg.count || cfg.quiet
      let listOnly := cfg.listFiles || cfg.quiet
      let wantLineNum := cfg.lineNum && !countOnly && !listOnly
      if hp1 : plans.size = 1 then
        let pp := plans[0]'(by omega)
        let mn := pp.m.toNat
        if cEnd - cStart < mn then
          let nls := if wantLineNum then countNL buf cs ce 0 hws else 0
          { newlines := nls }
        else
          let lastPos := (cEnd - mn).toUSize
          if !cfg.ignoreCase && !wantLineNum then
            let fastEndNat := if cEnd - mn >= 7 then cEnd - mn - 7 else 0
            if hf1 : fastEndNat + pp.a1.toNat + 8 ≤ buf.size then
              if hf2 : fastEndNat + pp.a2.toNat + 8 ≤ buf.size then
                let fe := fastEndNat.toUSize
                have hfet : fe.toNat = fastEndNat := USize.toNat_ofNat_of_lt' (by omega)
                scanFastCS buf cs ce cs fe lastPos pp.a1 pp.a2 pp.m pp.b1 pp.b2 pp.bytes pp.single
                  countOnly listOnly pfx hasPfx 0 (ByteArray.emptyWithCapacity 0)
                  (by omega) (by omega) hc hws
              else
                scanSingleFast buf cs ce cs lastPos pp false countOnly listOnly false pfx hasPfx cs 1 0
                  (ByteArray.emptyWithCapacity 0) #[] hc hws
            else
              scanSingleFast buf cs ce cs lastPos pp false countOnly listOnly false pfx hasPfx cs 1 0
                (ByteArray.emptyWithCapacity 0) #[] hc hws
          else
            scanSingleFast buf cs ce cs lastPos pp cfg.ignoreCase countOnly listOnly
              wantLineNum pfx hasPfx cs 1 0
              (ByteArray.emptyWithCapacity 0) #[] hc hws
      else
        scanMulti buf ce cs plans cfg.ignoreCase countOnly listOnly
          wantLineNum pfx hasPfx 1 0
          (ByteArray.emptyWithCapacity 0) #[] hc hws
    else {}
  else {}

private def makeChunks (buf : ByteArray) (maxChunks : Nat) : Array (Nat × Nat) :=
  let n := buf.size
  if n < 2097152 || maxChunks <= 1 then #[(0, n)]
  else Id.run do
    if hw : n < USize.size then
      let nc := min maxChunks (max 1 (n / 1048576))
      let mut cuts : Array (Nat × Nat) := Array.emptyWithCapacity nc
      let mut prev := 0
      let ce := n.toUSize
      have hcet : ce.toNat = n := USize.toNat_ofNat_of_lt' hw
      have hce : ce.toNat ≤ buf.size := by omega
      for k in [1:nc] do
        let raw := k * n / nc
        if raw > prev && raw < n then
          let nl := findLineEnd buf raw.toUSize ce hce hw
          let cut := if nl.toNat < n then nl.toNat + 1 else n
          if cut > prev then
            cuts := cuts.push (prev, cut)
            prev := cut
      if prev < n then
        cuts := cuts.push (prev, n)
      return cuts
    else return #[(0, n)]

private def formatLines (buf : ByteArray) (lines : Array (Nat × Nat × Nat)) (baseLine : Nat)
    (pfx : ByteArray) (hasPfx : Bool) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (lines.size * 64)
    for (rel, s, e) in lines do
      out := appendPrefix out pfx hasPfx
      out := appendNat out (baseLine + rel)
      out := out.push 58
      out := appendSlice out buf s e
      out := out.push 10
    return out

private def searchBuffer (buf : ByteArray) (displayName : String) (plans : Array PatPlan)
    (cfg : Config) (withName : Bool) (allowParallel : Bool) : IO (Nat × ByteArray) := do
  let pfx := displayName.toUTF8
  let chunks := if allowParallel then makeChunks buf cfg.threads else #[(0, buf.size)]
  let results : Array ChunkResult ←
    if chunks.size <= 1 then
      pure #[scanChunk buf 0 buf.size plans cfg pfx withName]
    else do
      let mut tasks := Array.emptyWithCapacity chunks.size
      for (s, e) in chunks do
        let t ← IO.asTask (IO.lazyPure fun _ => scanChunk buf s e plans cfg pfx withName) .dedicated
        tasks := tasks.push t
      let mut rs := Array.emptyWithCapacity tasks.size
      for t in tasks do
        match t.get with
        | .ok r => rs := rs.push r
        | .error e => throw e
      pure rs
  let mut totalHits := 0
  for r in results do
    totalHits := totalHits + r.hits
  if cfg.quiet then
    return (totalHits, ByteArray.emptyWithCapacity 0)
  if cfg.listFiles then
    if totalHits > 0 then
      return (1, pfx.push 10)
    else
      return (0, ByteArray.emptyWithCapacity 0)
  if cfg.count then
    let mut out := ByteArray.emptyWithCapacity 32
    out := appendPrefix out pfx withName
    out := appendNat out totalHits
    out := out.push 10
    return (totalHits, out)
  if cfg.lineNum then
    let mut out := ByteArray.emptyWithCapacity 0
    let mut baseLine := 1
    for r in results do
      if !r.lines.isEmpty then
        let part := formatLines buf r.lines baseLine pfx withName
        out := appendSlice out part 0 part.size
      baseLine := baseLine + r.newlines
    return (totalHits, out)
  else
    let mut totalBytes := 0
    for r in results do
      totalBytes := totalBytes + r.out.size
    let mut out := ByteArray.emptyWithCapacity totalBytes
    for r in results do
      if r.out.size > 0 then
        out := appendSlice out r.out 0 r.out.size
    return (totalHits, out)

def searchFile (path : String) (plans : Array PatPlan) (cfg : Config)
    (withName : Bool) (allowParallel : Bool) : IO (Nat × ByteArray) := do
  let buf ← IO.FS.readBinFile path
  searchBuffer buf path plans cfg withName allowParallel

def searchStdin (plans : Array PatPlan) (cfg : Config) (withName : Bool) : IO (Nat × ByteArray) := do
  let stdin ← IO.getStdin
  let buf ← stdin.readBinToEnd
  searchBuffer buf "(standard input)" plans cfg withName true

private def isHiddenName (name : String) : Bool :=
  name.startsWith "."

partial def collectFiles (dir : System.FilePath) (hidden : Bool) : IO (Array String) := do
  let entries ← dir.readDir
  let mut files : Array String := #[]
  let mut subdirs : Array System.FilePath := #[]
  for e in entries do
    let nm := e.fileName
    if nm == "." || nm == ".." then continue
    if !hidden && isHiddenName nm then continue
    let p := e.path
    let md ← try some <$> p.metadata catch _ => pure none
    match md with
    | some m =>
      match m.type with
      | .dir => subdirs := subdirs.push p
      | .file => files := files.push p.toString
      | _ => continue
    | none => continue
  if subdirs.size <= 1 then
    for sd in subdirs do
      let sub ← try collectFiles sd hidden catch _ => pure #[]
      files := files ++ sub
    return files
  else
    let mut tasks := Array.emptyWithCapacity subdirs.size
    for sd in subdirs do
      let t ← IO.asTask (collectFiles sd hidden) .dedicated
      tasks := tasks.push t
    for t in tasks do
      match t.get with
      | .ok sub => files := files ++ sub
      | .error _ => continue
    return files

private def searchFileBatch (files : Array String) (start stop : Nat)
    (plans : Array PatPlan) (cfg : Config) (withName : Bool) : IO (Nat × ByteArray) := do
  let mut hits := 0
  let mut out := ByteArray.emptyWithCapacity 0
  for i in [start:stop] do
    if h : i < files.size then
      let (fh, bs) ← try searchFile files[i] plans cfg withName false catch _ => pure (0, ByteArray.emptyWithCapacity 0)
      hits := hits + fh
      if bs.size > 0 then
        out := appendSlice out bs 0 bs.size
  return (hits, out)

def searchAllFiles (allFiles : Array String) (plans : Array PatPlan) (cfg : Config)
    (withName : Bool) (stdout : IO.FS.Stream) : IO Nat := do
  let nw := max 1 (min cfg.threads 16)
  let total := allFiles.size
  if total == 0 then
    return 0
  if total <= 4 || nw <= 1 then
    let (h, bs) ← searchFileBatch allFiles 0 total plans cfg withName
    if bs.size > 0 then stdout.write bs
    return h
  let batchCount := min nw total
  let mut tasks := Array.emptyWithCapacity batchCount
  for b in [0:batchCount] do
    let s := b * total / batchCount
    let e := (b + 1) * total / batchCount
    let t ← IO.asTask (searchFileBatch allFiles s e plans cfg withName) .dedicated
    tasks := tasks.push t
  let mut hits := 0
  for t in tasks do
    match t.get with
    | .ok (h, bs) =>
      hits := hits + h
      if bs.size > 0 then stdout.write bs
    | .error _ => continue
  return hits

private partial def parseShortFlags (chars : List Char) (rest : List String) (cfg : Config)
    (sawE : Bool) : Except String (Config × Bool × List String) := do
  match chars with
  | [] => return (cfg, sawE, rest)
  | c :: cs =>
    match c with
    | 'F' | 'a' => parseShortFlags cs rest cfg sawE
    | 'c' => parseShortFlags cs rest { cfg with count := true } sawE
    | 'n' => parseShortFlags cs rest { cfg with lineNum := true } sawE
    | 'l' => parseShortFlags cs rest { cfg with listFiles := true } sawE
    | 'q' => parseShortFlags cs rest { cfg with quiet := true } sawE
    | 'i' => parseShortFlags cs rest { cfg with ignoreCase := true } sawE
    | 'H' => parseShortFlags cs rest { cfg with withFilename := some true } sawE
    | 'h' => parseShortFlags cs rest { cfg with withFilename := some false } sawE
    | 'r' | 'R' => parseShortFlags cs rest { cfg with recursive := true } sawE
    | 'e' =>
      if !cs.isEmpty then
        let pat := String.ofList cs
        return ({ cfg with pats := cfg.pats.push pat }, true, rest)
      else
        match rest with
        | pat :: rest' => return ({ cfg with pats := cfg.pats.push pat }, true, rest')
        | [] => throw "lean-grep-pure: option requires an argument -- 'e'"
    | 'j' =>
      let valStr? :=
        if !cs.isEmpty then some (String.ofList cs, rest)
        else match rest with
          | v :: r => some (v, r)
          | [] => none
      match valStr? with
      | some (v, r) =>
        match v.toNat? with
        | some n => return ({ cfg with threads := max 1 (min 256 n) }, sawE, r)
        | none => throw s!"lean-grep-pure: invalid thread count '{v}'"
      | none => throw "lean-grep-pure: option requires an argument -- 'j'"
    | _ => throw s!"lean-grep-pure: unknown option -{c}"

partial def parseArgsLoop (args : List String) (cfg : Config)
    (endOpts sawE : Bool) : Except String (Config × Bool) := do
  match args with
  | [] => return (cfg, sawE)
  | a :: rest =>
    if !endOpts && a.startsWith "-" && a.length > 1 then
      if a == "--" then parseArgsLoop rest cfg true sawE
      else if a == "--no-ignore" || a == "--fixed-strings" || a == "--text" then
        parseArgsLoop rest cfg false sawE
      else if a == "--hidden" then parseArgsLoop rest { cfg with hidden := true } false sawE
      else if a == "--count" then parseArgsLoop rest { cfg with count := true } false sawE
      else if a == "--line-number" then parseArgsLoop rest { cfg with lineNum := true } false sawE
      else if a == "--files-with-matches" then parseArgsLoop rest { cfg with listFiles := true } false sawE
      else if a == "--with-filename" then parseArgsLoop rest { cfg with withFilename := some true } false sawE
      else if a == "--no-filename" then parseArgsLoop rest { cfg with withFilename := some false } false sawE
      else if a == "--recursive" then parseArgsLoop rest { cfg with recursive := true } false sawE
      else if a == "--ignore-case" then parseArgsLoop rest { cfg with ignoreCase := true } false sawE
      else if a == "--quiet" then parseArgsLoop rest { cfg with quiet := true } false sawE
      else if a == "--threads" then
        match rest with
        | v :: rest' =>
          match v.toNat? with
          | some n => parseArgsLoop rest' { cfg with threads := max 1 (min 256 n) } false sawE
          | none => throw s!"lean-grep-pure: invalid thread count '{v}'"
        | [] => throw "lean-grep-pure: option requires an argument -- '--threads'"
      else if a == "--regexp" then
        match rest with
        | pat :: rest' => parseArgsLoop rest' { cfg with pats := cfg.pats.push pat } false true
        | [] => throw "lean-grep-pure: option requires an argument -- '--regexp'"
      else if a.startsWith "--" then
        throw s!"lean-grep-pure: unknown option {a}"
      else
        let (cfg', sawE', rest') ← parseShortFlags (a.toList.drop 1) rest cfg sawE
        parseArgsLoop rest' cfg' false sawE'
    else if !sawE && cfg.pats.isEmpty then
      parseArgsLoop rest { cfg with pats := cfg.pats.push a } endOpts false
    else
      parseArgsLoop rest { cfg with paths := cfg.paths.push a } endOpts sawE

def buildPlans (pats : Array String) (ci : Bool) : Except String (Array PatPlan) := do
  let mut plans := Array.emptyWithCapacity pats.size
  for pStr in pats do
    let pb := pStr.toUTF8
    if hp : 0 < pb.size then
      if pb.data.any (· == 10) then
        throw "lean-grep-pure: pattern must be newline-free"
      plans := plans.push (mkPatPlan pb hp ci)
    else
      throw "lean-grep-pure: pattern must be non-empty"
  return plans

end LeanGrep.PureMain

def main (args : List String) : IO UInt32 := do
  match LeanGrep.PureMain.parseArgsLoop args {} false false with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok (cfg0, _) =>
    if cfg0.pats.isEmpty then
      IO.eprintln "usage: lean-grep-pure [-F] [-c] [-n] [-l] [-H] [-h] [-r] [-i] [-e PAT] [--no-ignore] [--hidden] [-a] [-j N] [--] PATTERN [PATH...]"
      return 2
    match LeanGrep.PureMain.buildPlans cfg0.pats cfg0.ignoreCase with
    | .error msg =>
      IO.eprintln msg
      return 2
    | .ok plans =>
      let stdout ← IO.getStdout
      let paths := if cfg0.paths.isEmpty then #["-"] else cfg0.paths
      let mut anyDir := cfg0.recursive
      if !anyDir then
        for p in paths do
          if p != "-" then
            if ← (System.FilePath.mk p).isDir then
              anyDir := true
      let withName := cfg0.withFilename.getD (anyDir || paths.size > 1)
      let mut totalHits := 0
      if !anyDir then
        for p in paths do
          let (h, bs) ←
            if p == "-" then
              LeanGrep.PureMain.searchStdin plans cfg0 withName
            else
              LeanGrep.PureMain.searchFile p plans cfg0 withName true
          totalHits := totalHits + h
          if bs.size > 0 then
            stdout.write bs
      else
        let mut allFiles : Array String := #[]
        for p in paths do
          if p == "-" then
            let (h, bs) ← LeanGrep.PureMain.searchStdin plans cfg0 withName
            totalHits := totalHits + h
            if bs.size > 0 then
              stdout.write bs
          else
            let fp := System.FilePath.mk p
            if ← fp.isDir then
              let fs ← LeanGrep.PureMain.collectFiles fp cfg0.hidden
              allFiles := allFiles ++ fs
            else
              allFiles := allFiles.push p
        let h ← LeanGrep.PureMain.searchAllFiles allFiles plans cfg0 withName stdout
        totalHits := totalHits + h
      return (if totalHits > 0 then 0 else 1)
