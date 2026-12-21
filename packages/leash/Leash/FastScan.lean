namespace Leash.FastScan

def specCount (target : UInt8) : List UInt8 → Nat
  | [] => 0
  | b :: bs => (if b == target then 1 else 0) + specCount target bs

theorem specCount_eq_filter_length (target : UInt8) (bs : List UInt8) :
    specCount target bs = (bs.filter (· == target)).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [specCount, List.filter]
    cases h : (b == target)
    · simp [ih]
    · simp [ih, Nat.add_comm]

theorem specCount_drop_eq (target : UInt8) (l : List UInt8) (i : Nat) (h : i < l.length) :
    specCount target (l.drop i) =
      (if l[i] == target then 1 else 0) + specCount target (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem usize_add_one_toNat {a : USize} (h : a.toNat + 1 < USize.size) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt h

theorem usize_add_toNat {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem usize_sub_toNat {a b : USize} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  USize.toNat_sub_of_le a b (USize.le_iff_toNat_le.mpr h)

theorem usize_eq_of_toNat {a b : USize} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      congr
      exact BitVec.eq_of_toNat_eq h

theorem usize_pos_of_ne_zero {a : USize} (h : (a == 0) = false) : 0 < a.toNat := by
  cases Nat.eq_zero_or_pos a.toNat with
  | inl hzero =>
    have ha : a = 0 := usize_eq_of_toNat (by simpa [USize.toNat_zero] using hzero)
    subst ha
    simp at h
  | inr hpos => exact hpos

def countByteLoop (buf : ByteArray) (target : UInt8) (idx len acc : USize)
    (_h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size) : USize :=
  if hlt : idx < len then
    let b := buf.uget idx (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlt) hlen)
    let acc' := if b == target then acc + 1 else acc
    countByteLoop buf target (idx + 1) len acc' (by
      have h1 : idx.toNat < len.toNat := USize.lt_iff_toNat_lt.mp hlt
      have hb : len.toNat < USize.size := len.toFin.isLt
      have h2 := usize_add_one_toNat (a := idx) (by omega)
      omega) hlen
  else
    acc
termination_by len.toNat - idx.toNat
decreasing_by
  have h1 : idx.toNat < len.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hb : len.toNat < USize.size := len.toFin.isLt
  have h2 := usize_add_one_toNat (a := idx) (by omega)
  omega

theorem countByteLoop_spec (buf : ByteArray) (target : UInt8) (idx len acc : USize)
    (h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size)
    (hacc : acc.toNat + (len.toNat - idx.toNat) < USize.size) :
    (countByteLoop buf target idx len acc h hlen).toNat =
      acc.toNat + specCount target ((buf.data.toList.take len.toNat).drop idx.toNat) := by
  induction hn : len.toNat - idx.toNat generalizing idx acc with
  | zero =>
    rw [countByteLoop]
    have hnot : ¬(idx < len) := by
      intro hlt
      have := USize.lt_iff_toNat_lt.mp hlt
      omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have hlen_list : len.toNat ≤ buf.data.toList.length := by
      cases buf
      exact hlen
    have hlen_take : (buf.data.toList.take len.toNat).length = len.toNat := by
      rw [List.length_take, Nat.min_eq_left hlen_list]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    rw [countByteLoop]
    have hlt_nat : idx.toNat < len.toNat := by omega
    have hlt : idx < len := USize.lt_iff_toNat_lt.mpr hlt_nat
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    have hb : len.toNat < USize.size := len.toFin.isLt
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := usize_add_one_toNat (by omega)
    have hlen_list : len.toNat ≤ buf.data.toList.length := by
      cases buf
      exact hlen
    have htake_len : (buf.data.toList.take len.toNat).length = len.toNat := by
      rw [List.length_take, Nat.min_eq_left hlen_list]
    have hidx_take : idx.toNat < (buf.data.toList.take len.toNat).length := by omega
    have hget : buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) =
        (buf.data.toList.take len.toNat)[idx.toNat]'hidx_take := by
      cases buf with
      | mk data =>
        simp [ByteArray.uget, List.getElem_take]
    rw [specCount_drop_eq target (buf.data.toList.take len.toNat) idx.toNat hidx_take]
    rw [← hget]
    by_cases hbeq : (buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq), ite_eq_left_of_eq_true _ _ (eq_true hbeq)]
      have hacc1 : (acc + 1).toNat = acc.toNat + 1 := usize_add_one_toNat (by omega)
      have hrec := ih (idx + 1) (acc + 1) (by omega) (by omega) (by omega)
      rw [hrec, hacc1, hidx1]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq), ite_eq_right_of_eq_false _ _ (eq_false hbeq)]
      have hrec := ih (idx + 1) acc (by omega) (by omega) (by omega)
      rw [hrec, hidx1]
      omega

def countByte (buf : ByteArray) (target : UInt8) : USize :=
  let len := buf.usize
  have hle : len.toNat ≤ buf.size := by
    change buf.size % USize.size ≤ buf.size
    exact Nat.mod_le _ _
  countByteLoop buf target 0 len 0 (Nat.zero_le _) hle

theorem countByte_spec (buf : ByteArray) (target : UInt8) (h : buf.size < USize.size) :
    (countByte buf target).toNat = specCount target buf.data.toList := by
  unfold countByte
  have hloop := countByteLoop_spec buf target 0 buf.usize 0 (Nat.zero_le _) (Nat.mod_le _ _) (by
    have hlt : buf.usize.toNat < USize.size := buf.usize.toFin.isLt
    simpa using hlt)
  have husize : buf.usize.toNat = buf.size := by
    change buf.size % USize.size = buf.size
    exact Nat.mod_eq_of_lt h
  have hlen : buf.data.toList.length = buf.size := by
    cases buf
    rfl
  rw [hloop, husize, ← hlen, List.take_length]
  simp

def countNewlines (buf : ByteArray) : USize :=
  countByte buf 10

theorem countNewlines_spec (buf : ByteArray) (h : buf.size < USize.size) :
    (countNewlines buf).toNat = specCount 10 buf.data.toList :=
  countByte_spec buf 10 h

theorem countNewlines_eq_filter_length (buf : ByteArray) (h : buf.size < USize.size) :
    (countNewlines buf).toNat = (buf.data.toList.filter (· == 10)).length := by
  rw [countNewlines_spec buf h, specCount_eq_filter_length]

def findByteLoop (buf : ByteArray) (target : UInt8) (idx len : USize)
    (_h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size) : USize :=
  if hlt : idx < len then
    let b := buf.uget idx (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlt) hlen)
    if b == target then
      idx
    else
      findByteLoop buf target (idx + 1) len (by
        have h1 : idx.toNat < len.toNat := USize.lt_iff_toNat_lt.mp hlt
        have hb : len.toNat < USize.size := len.toFin.isLt
        have h2 := usize_add_one_toNat (a := idx) (by omega)
        omega) hlen
  else
    len
termination_by len.toNat - idx.toNat
decreasing_by
  have h1 : idx.toNat < len.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hb : len.toNat < USize.size := len.toFin.isLt
  have h2 := usize_add_one_toNat (a := idx) (by omega)
  omega

theorem findByteLoop_bounds (buf : ByteArray) (target : UInt8) (idx len : USize)
    (h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size) :
    idx.toNat ≤ (findByteLoop buf target idx len h hlen).toNat ∧
    (findByteLoop buf target idx len h hlen).toNat ≤ len.toNat := by
  induction hn : len.toNat - idx.toNat generalizing idx with
  | zero =>
    rw [findByteLoop]
    have hnot : ¬(idx < len) := by
      intro hlt
      have := USize.lt_iff_toNat_lt.mp hlt
      omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    omega
  | succ k ih =>
    rw [findByteLoop]
    have hlt_nat : idx.toNat < len.toNat := by omega
    have hlt : idx < len := USize.lt_iff_toNat_lt.mpr hlt_nat
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    by_cases hbeq : (buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq)]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq)]
      have hb : len.toNat < USize.size := len.toFin.isLt
      have hidx1 : (idx + 1).toNat = idx.toNat + 1 := usize_add_one_toNat (by omega)
      have hrec := ih (idx + 1) (by omega) (by omega)
      omega

theorem findByteLoop_sound (buf : ByteArray) (target : UInt8) (idx len : USize)
    (h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size)
    (hfound : (findByteLoop buf target idx len h hlen).toNat < len.toNat) :
    buf.uget (findByteLoop buf target idx len h hlen) (Nat.lt_of_lt_of_le hfound hlen) = target := by
  induction hn : len.toNat - idx.toNat generalizing idx with
  | zero =>
    rw [findByteLoop] at hfound
    have hnot : ¬(idx < len) := by
      intro hlt
      have := USize.lt_iff_toNat_lt.mp hlt
      omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)] at hfound
    omega
  | succ k ih =>
    have hlt_nat : idx.toNat < len.toNat := by omega
    have hlt : idx < len := USize.lt_iff_toNat_lt.mpr hlt_nat
    have hunfold : findByteLoop buf target idx len h hlen =
        if buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target then idx
        else findByteLoop buf target (idx + 1) len (by
          have hb : len.toNat < USize.size := len.toFin.isLt
          have h2 := usize_add_one_toNat (a := idx) (by omega)
          omega) hlen := by
      rw [findByteLoop, dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases hbeq : (buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target) = true
    · have heq : findByteLoop buf target idx len h hlen = idx := by
        rw [hunfold, ite_eq_left_of_eq_true _ _ (eq_true hbeq)]
      simp only [heq]
      exact beq_iff_eq.mp hbeq
    · have hb : len.toNat < USize.size := len.toFin.isLt
      have hidx1 : (idx + 1).toNat = idx.toNat + 1 := usize_add_one_toNat (by omega)
      have heq : findByteLoop buf target idx len h hlen =
          findByteLoop buf target (idx + 1) len (by omega) hlen := by
        rw [hunfold, ite_eq_right_of_eq_false _ _ (eq_false hbeq)]
      have hfound' : (findByteLoop buf target (idx + 1) len (by omega) hlen).toNat < len.toNat := by
        simpa [heq] using hfound
      have hrec := ih (idx + 1) (by omega) hfound' (by omega)
      simpa [heq] using hrec

theorem findByteLoop_minimal (buf : ByteArray) (target : UInt8) (idx len : USize)
    (h : idx.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size)
    (k : USize) (hk1 : idx.toNat ≤ k.toNat)
    (hk2 : k.toNat < (findByteLoop buf target idx len h hlen).toNat) :
    buf.uget k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk2 (findByteLoop_bounds buf target idx len h hlen).2) hlen) ≠ target := by
  induction hn : len.toNat - idx.toNat generalizing idx with
  | zero =>
    have hbnd := (findByteLoop_bounds buf target idx len h hlen).2
    omega
  | succ m ih =>
    have hlt_nat : idx.toNat < len.toNat := by omega
    have hlt : idx < len := USize.lt_iff_toNat_lt.mpr hlt_nat
    have hunfold : findByteLoop buf target idx len h hlen =
        if buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target then idx
        else findByteLoop buf target (idx + 1) len (by
          have hb : len.toNat < USize.size := len.toFin.isLt
          have h2 := usize_add_one_toNat (a := idx) (by omega)
          omega) hlen := by
      rw [findByteLoop, dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases hbeq : (buf.uget idx (Nat.lt_of_lt_of_le hlt_nat hlen) == target) = true
    · rw [hunfold, ite_eq_left_of_eq_true _ _ (eq_true hbeq)] at hk2
      omega
    · have hb : len.toNat < USize.size := len.toFin.isLt
      have hidx1 : (idx + 1).toNat = idx.toNat + 1 := usize_add_one_toNat (by omega)
      have heq : findByteLoop buf target idx len h hlen =
          findByteLoop buf target (idx + 1) len (by omega) hlen := by
        rw [hunfold, ite_eq_right_of_eq_false _ _ (eq_false hbeq)]
      by_cases hkeq : k.toNat = idx.toNat
      · have hku : k = idx := usize_eq_of_toNat hkeq
        subst hku
        intro heq_t
        have htrue : (buf.uget k (Nat.lt_of_lt_of_le hlt_nat hlen) == target) = true :=
          beq_iff_eq.mpr heq_t
        exact hbeq htrue
      · have hk2' : k.toNat < (findByteLoop buf target (idx + 1) len (by omega) hlen).toNat := by
          simpa [heq] using hk2
        exact ih (idx + 1) (by omega) (by omega) hk2' (by omega)

def matchAtLoop (buf pat : ByteArray) (pos i plen : USize)
    (hsum : pos.toNat + plen.toNat < USize.size)
    (hpos : pos.toNat + plen.toNat ≤ buf.size)
    (_hi : i.toNat ≤ plen.toNat) (hplen : plen.toNat ≤ pat.size) : Bool :=
  if hlt : i < plen then
    have hi_lt : i.toNat < plen.toNat := USize.lt_iff_toNat_lt.mp hlt
    have hpi : (pos + i).toNat = pos.toNat + i.toNat := usize_add_toNat (by omega)
    let b1 := buf.uget (pos + i) (by omega)
    let b2 := pat.uget i (Nat.lt_of_lt_of_le hi_lt hplen)
    if b1 == b2 then
      matchAtLoop buf pat pos (i + 1) plen hsum hpos (by
        have : plen.toNat < USize.size := plen.toFin.isLt
        have h2 := usize_add_one_toNat (a := i) (by omega)
        omega) hplen
    else
      false
  else
    true
termination_by plen.toNat - i.toNat
decreasing_by
  have _hi_lt : i.toNat < plen.toNat := USize.lt_iff_toNat_lt.mp hlt
  have _hp : plen.toNat < USize.size := plen.toFin.isLt
  have h2 := usize_add_one_toNat (a := i) (by omega)
  omega

def lineHasNeedleLoop (buf pat : ByteArray) (first : UInt8) (pos limit plen : USize)
    (hpos : pos.toNat ≤ limit.toNat)
    (hlim : limit.toNat + plen.toNat ≤ USize.size)
    (hbuf : limit.toNat + plen.toNat ≤ buf.size + 1)
    (hplen : plen.toNat ≤ pat.size) (hplen_pos : 0 < plen.toNat) : Bool :=
  if hlt : pos < limit then
    have hlim_buf : limit.toNat ≤ buf.size := by omega
    let hit := findByteLoop buf first pos limit hpos hlim_buf
    have hbnd : pos.toNat ≤ hit.toNat ∧ hit.toNat ≤ limit.toNat :=
      findByteLoop_bounds buf first pos limit hpos hlim_buf
    if hhit : hit < limit then
      have hhit_lt : hit.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hhit
      have hone : (1 : USize).toNat = 1 := USize.toNat_one
      if matchAtLoop buf pat hit 1 plen (by omega) (by omega) (by omega) hplen then
        true
      else
        have hl : limit.toNat < USize.size := limit.toFin.isLt
        have h2 := usize_add_one_toNat (a := hit) (by omega)
        lineHasNeedleLoop buf pat first (hit + 1) limit plen (by omega) hlim hbuf hplen hplen_pos
    else
      false
  else
    false
termination_by limit.toNat - pos.toNat
decreasing_by
  change limit.toNat - (hit + 1).toNat < limit.toNat - pos.toNat
  omega

def lineHasNeedle (buf pat : ByteArray) (lineStart lineEnd : USize)
    (hle : lineStart.toNat ≤ lineEnd.toNat) (hend : lineEnd.toNat ≤ buf.size) : Bool :=
  let plen := pat.usize
  if hp0 : plen == 0 then
    true
  else
    have hplen_le : plen.toNat ≤ pat.size := by
      change pat.size % USize.size ≤ pat.size
      exact Nat.mod_le _ _
    have hplen_pos : 0 < plen.toNat := usize_pos_of_ne_zero (by simpa using hp0)
    let lineLen := lineEnd - lineStart
    if hfit : lineLen < plen then
      false
    else
      have hdiff : lineLen.toNat = lineEnd.toNat - lineStart.toNat := usize_sub_toNat hle
      have hge : plen.toNat ≤ lineEnd.toNat - lineStart.toNat := by
        have hnot := hfit
        rw [USize.lt_iff_toNat_lt] at hnot
        omega
      have hz0 : (0 : USize).toNat = 0 := USize.toNat_zero
      let first := pat.uget 0 (by omega)
      let limit := lineEnd - plen + 1
      have hsub : (lineEnd - plen).toNat = lineEnd.toNat - plen.toNat := usize_sub_toNat (by omega)
      have he : lineEnd.toNat < USize.size := lineEnd.toFin.isLt
      have hlim_nat : limit.toNat = lineEnd.toNat - plen.toNat + 1 := by
        have h1 := usize_add_one_toNat (a := lineEnd - plen) (by omega)
        change (lineEnd - plen + 1).toNat = lineEnd.toNat - plen.toNat + 1
        omega
      if hpos_lim : lineStart.toNat ≤ limit.toNat ∧ limit.toNat + plen.toNat ≤ USize.size ∧ limit.toNat + plen.toNat ≤ buf.size + 1 then
        lineHasNeedleLoop buf pat first lineStart limit plen hpos_lim.1 hpos_lim.2.1 hpos_lim.2.2 hplen_le hplen_pos
      else
        matchAtLoop buf pat lineStart 0 plen (by omega) (by omega) (Nat.zero_le _) hplen_le

def grepCountLoop (buf pat : ByteArray) (first : UInt8) (pos len plen acc : USize)
    (hpos : pos.toNat ≤ len.toNat) (hlen : len.toNat ≤ buf.size)
    (hplen : plen.toNat ≤ pat.size) (hplen_pos : 0 < plen.toNat) : USize :=
  if hlt : pos < len then
    let nl := findByteLoop buf 10 pos len hpos hlen
    have hbnd : pos.toNat ≤ nl.toNat ∧ nl.toNat ≤ len.toNat :=
      findByteLoop_bounds buf 10 pos len hpos hlen
    let matched := lineHasNeedle buf pat pos nl hbnd.1 (Nat.le_trans hbnd.2 hlen)
    let acc' := if matched then acc + 1 else acc
    if hnl : nl < len then
      have hnl_lt : nl.toNat < len.toNat := USize.lt_iff_toNat_lt.mp hnl
      have hl : len.toNat < USize.size := len.toFin.isLt
      have hnext : (nl + 1).toNat = nl.toNat + 1 := usize_add_one_toNat (by omega)
      grepCountLoop buf pat first (nl + 1) len plen acc' (by omega) hlen hplen hplen_pos
    else
      acc'
  else
    acc
termination_by len.toNat - pos.toNat
decreasing_by
  change len.toNat - (nl + 1).toNat < len.toNat - pos.toNat
  omega

def grepCountBytes (buf pat : ByteArray) : USize :=
  let len := buf.usize
  let plen := pat.usize
  have hlen : len.toNat ≤ buf.size := by
    change buf.size % USize.size ≤ buf.size
    exact Nat.mod_le _ _
  have hplen : plen.toNat ≤ pat.size := by
    change pat.size % USize.size ≤ pat.size
    exact Nat.mod_le _ _
  if hp0 : plen == 0 then
    countNewlines buf
  else
    have hplen_pos : 0 < plen.toNat := usize_pos_of_ne_zero (by simpa using hp0)
    have hz0 : (0 : USize).toNat = 0 := USize.toNat_zero
    let first := pat.uget 0 (by omega)
    grepCountLoop buf pat first 0 len plen 0 (Nat.zero_le _) hlen hplen hplen_pos

def findLineStartLoop (buf : ByteArray) (idx : USize) (h : idx.toNat ≤ buf.size) : USize :=
  if hz : idx == 0 then
    0
  else
    have hpos : 0 < idx.toNat := usize_pos_of_ne_zero (by simpa using hz)
    have hone : (1 : USize).toNat = 1 := USize.toNat_one
    have hprev : (idx - 1).toNat = idx.toNat - 1 := by
      have := usize_sub_toNat (a := idx) (b := 1) (by omega)
      omega
    let b := buf.uget (idx - 1) (by omega)
    if b == 10 then
      idx
    else
      findLineStartLoop buf (idx - 1) (by omega)
termination_by idx.toNat
decreasing_by
  omega

def grepFastCountLoop (buf pat : ByteArray) (first : UInt8) (pos limit len plen acc : USize)
    (hpos : pos.toNat ≤ limit.toNat)
    (hlim_len : limit.toNat ≤ len.toNat)
    (hlim_sum : limit.toNat + plen.toNat ≤ USize.size)
    (hlim_buf : limit.toNat + plen.toNat ≤ buf.size + 1)
    (hlen : len.toNat ≤ buf.size)
    (hplen : plen.toNat ≤ pat.size) (hplen_pos : 0 < plen.toNat) : USize :=
  if hlt : pos < limit then
    have hlim_le : limit.toNat ≤ buf.size := by omega
    let hit := findByteLoop buf first pos limit hpos hlim_le
    have hbnd : pos.toNat ≤ hit.toNat ∧ hit.toNat ≤ limit.toNat :=
      findByteLoop_bounds buf first pos limit hpos hlim_le
    if hhit : hit < limit then
      have hhit_lt : hit.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hhit
      have hone : (1 : USize).toNat = 1 := USize.toNat_one
      if matchAtLoop buf pat hit 1 plen (by omega) (by omega) (by omega) hplen then
        let nl := findByteLoop buf 10 hit len (by omega) hlen
        have hnl_bnd : hit.toNat ≤ nl.toNat ∧ nl.toNat ≤ len.toNat :=
          findByteLoop_bounds buf 10 hit len (by omega) hlen
        if hnl_lt : nl < limit then
          have hnl_nat : nl.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hnl_lt
          have hl : limit.toNat < USize.size := limit.toFin.isLt
          have hnext : (nl + 1).toNat = nl.toNat + 1 := usize_add_one_toNat (by omega)
          grepFastCountLoop buf pat first (nl + 1) limit len plen (acc + 1) (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos
        else
          acc + 1
      else
        have hl : limit.toNat < USize.size := limit.toFin.isLt
        have hnext : (hit + 1).toNat = hit.toNat + 1 := usize_add_one_toNat (by omega)
        grepFastCountLoop buf pat first (hit + 1) limit len plen acc (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos
    else
      acc
  else
    acc
termination_by limit.toNat - pos.toNat
decreasing_by
  · change limit.toNat - (nl + 1).toNat < limit.toNat - pos.toNat
    omega
  · change limit.toNat - (hit + 1).toNat < limit.toNat - pos.toNat
    omega

def grepFastCount (buf pat : ByteArray) : USize :=
  let len := buf.usize
  let plen := pat.usize
  have hlen : len.toNat ≤ buf.size := by
    change buf.size % USize.size ≤ buf.size
    exact Nat.mod_le _ _
  have hplen : plen.toNat ≤ pat.size := by
    change pat.size % USize.size ≤ pat.size
    exact Nat.mod_le _ _
  if hp0 : plen == 0 then
    countNewlines buf
  else if hlt : len < plen then
    0
  else
    have hplen_pos : 0 < plen.toNat := usize_pos_of_ne_zero (by simpa using hp0)
    have hz0 : (0 : USize).toNat = 0 := USize.toNat_zero
    let limit := len - plen + 1
    let first := pat.uget 0 (by omega)
    if hok : limit.toNat ≤ len.toNat ∧ limit.toNat + plen.toNat ≤ USize.size ∧ limit.toNat + plen.toNat ≤ buf.size + 1 then
      grepFastCountLoop buf pat first 0 limit len plen 0 (Nat.zero_le _) hok.1 hok.2.1 hok.2.2 hlen hplen hplen_pos
    else
      grepCountBytes buf pat

def grepFastEmitLoop (buf pat : ByteArray) (first : UInt8) (pos limit len plen : USize)
    (lineNum : Bool) (curLine : USize) (lastLinePos : USize)
    (hpos : pos.toNat ≤ limit.toNat)
    (hlim_len : limit.toNat ≤ len.toNat)
    (hlim_sum : limit.toNat + plen.toNat ≤ USize.size)
    (hlim_buf : limit.toNat + plen.toNat ≤ buf.size + 1)
    (hlen : len.toNat ≤ buf.size)
    (hplen : plen.toNat ≤ pat.size) (hplen_pos : 0 < plen.toNat)
    (hlast : lastLinePos.toNat ≤ pos.toNat)
    (out : IO.FS.Stream) (matches_ : USize) : IO USize := do
  if hlt : pos < limit then
    have hlim_le : limit.toNat ≤ buf.size := by omega
    let hit := findByteLoop buf first pos limit hpos hlim_le
    have hbnd : pos.toNat ≤ hit.toNat ∧ hit.toNat ≤ limit.toNat :=
      findByteLoop_bounds buf first pos limit hpos hlim_le
    if hhit : hit < limit then
      have hhit_lt : hit.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hhit
      have hone : (1 : USize).toNat = 1 := USize.toNat_one
      if matchAtLoop buf pat hit 1 plen (by omega) (by omega) (by omega) hplen then
        let lstart := findLineStartLoop buf hit (by omega)
        let nl := findByteLoop buf 10 hit len (by omega) hlen
        have hnl_bnd : hit.toNat ≤ nl.toNat ∧ nl.toNat ≤ len.toNat :=
          findByteLoop_bounds buf 10 hit len (by omega) hlen
        let lineNo :=
          if lineNum then
            let addLines :=
              if hlp : lastLinePos.toNat ≤ lstart.toNat ∧ lstart.toNat ≤ buf.size then
                countByteLoop buf 10 lastLinePos lstart 0 hlp.1 hlp.2
              else 0
            curLine + addLines
          else curLine
        let slice := buf.extract lstart.toNat nl.toNat
        let lineStr := String.fromUTF8! slice
        if lineNum then
          out.putStr s!"{lineNo}:{lineStr}\n"
        else
          out.putStr s!"{lineStr}\n"
        if hnl_lt : nl < limit then
          have hnl_nat : nl.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hnl_lt
          have hl : limit.toNat < USize.size := limit.toFin.isLt
          have hnext : (nl + 1).toNat = nl.toNat + 1 := usize_add_one_toNat (by omega)
          grepFastEmitLoop buf pat first (nl + 1) limit len plen lineNum (lineNo + 1) (nl + 1)
            (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos (Nat.le_refl _) out (matches_ + 1)
        else
          return matches_ + 1
      else
        have hl : limit.toNat < USize.size := limit.toFin.isLt
        have hnext : (hit + 1).toNat = hit.toNat + 1 := usize_add_one_toNat (by omega)
        grepFastEmitLoop buf pat first (hit + 1) limit len plen lineNum curLine lastLinePos
          (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos (by omega) out matches_
    else
      return matches_
  else
    return matches_
termination_by limit.toNat - pos.toNat
decreasing_by
  · change limit.toNat - (nl + 1).toNat < limit.toNat - pos.toNat
    omega
  · change limit.toNat - (hit + 1).toNat < limit.toNat - pos.toNat
    omega

def grepFastEmit (buf pat : ByteArray) (lineNum : Bool) (out : IO.FS.Stream) : IO USize := do
  let len := buf.usize
  let plen := pat.usize
  have hlen : len.toNat ≤ buf.size := by
    change buf.size % USize.size ≤ buf.size
    exact Nat.mod_le _ _
  have hplen : plen.toNat ≤ pat.size := by
    change pat.size % USize.size ≤ pat.size
    exact Nat.mod_le _ _
  if hp0 : plen == 0 then
    return 0
  else if hlt : len < plen then
    return 0
  else
    have hplen_pos : 0 < plen.toNat := usize_pos_of_ne_zero (by simpa using hp0)
    have hz0 : (0 : USize).toNat = 0 := USize.toNat_zero
    let limit := len - plen + 1
    let first := pat.uget 0 (by omega)
    if hok : limit.toNat ≤ len.toNat ∧ limit.toNat + plen.toNat ≤ USize.size ∧ limit.toNat + plen.toNat ≤ buf.size + 1 then
      grepFastEmitLoop buf pat first 0 limit len plen lineNum 1 0 (Nat.zero_le _) hok.1 hok.2.1 hok.2.2 hlen hplen hplen_pos (Nat.zero_le _) out 0
    else
      return 0

def grepFastLinesLoop (buf pat : ByteArray) (first : UInt8) (pos limit len plen : USize)
    (lineNum : Bool) (curLine : USize) (lastLinePos : USize)
    (hpos : pos.toNat ≤ limit.toNat)
    (hlim_len : limit.toNat ≤ len.toNat)
    (hlim_sum : limit.toNat + plen.toNat ≤ USize.size)
    (hlim_buf : limit.toNat + plen.toNat ≤ buf.size + 1)
    (hlen : len.toNat ≤ buf.size)
    (hplen : plen.toNat ≤ pat.size) (hplen_pos : 0 < plen.toNat)
    (hlast : lastLinePos.toNat ≤ pos.toNat)
    (accStr : String) (matches_ : USize) : String × USize :=
  if hlt : pos < limit then
    have hlim_le : limit.toNat ≤ buf.size := by omega
    let hit := findByteLoop buf first pos limit hpos hlim_le
    have hbnd : pos.toNat ≤ hit.toNat ∧ hit.toNat ≤ limit.toNat :=
      findByteLoop_bounds buf first pos limit hpos hlim_le
    if hhit : hit < limit then
      have hhit_lt : hit.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hhit
      have hone : (1 : USize).toNat = 1 := USize.toNat_one
      if matchAtLoop buf pat hit 1 plen (by omega) (by omega) (by omega) hplen then
        let lstart := findLineStartLoop buf hit (by omega)
        let nl := findByteLoop buf 10 hit len (by omega) hlen
        have hnl_bnd : hit.toNat ≤ nl.toNat ∧ nl.toNat ≤ len.toNat :=
          findByteLoop_bounds buf 10 hit len (by omega) hlen
        let lineNo :=
          if lineNum then
            let addLines :=
              if hlp : lastLinePos.toNat ≤ lstart.toNat ∧ lstart.toNat ≤ buf.size then
                countByteLoop buf 10 lastLinePos lstart 0 hlp.1 hlp.2
              else 0
            curLine + addLines
          else curLine
        let slice := buf.extract lstart.toNat nl.toNat
        let lineStr := String.fromUTF8! slice
        let accStr' :=
          if lineNum then accStr ++ s!"{lineNo}:{lineStr}
"
          else accStr ++ lineStr ++ "
"
        if hnl_lt : nl < limit then
          have hnl_nat : nl.toNat < limit.toNat := USize.lt_iff_toNat_lt.mp hnl_lt
          have hl : limit.toNat < USize.size := limit.toFin.isLt
          have hnext : (nl + 1).toNat = nl.toNat + 1 := usize_add_one_toNat (by omega)
          grepFastLinesLoop buf pat first (nl + 1) limit len plen lineNum (lineNo + 1) (nl + 1)
            (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos (Nat.le_refl _) accStr' (matches_ + 1)
        else
          (accStr', matches_ + 1)
      else
        have hl : limit.toNat < USize.size := limit.toFin.isLt
        have hnext : (hit + 1).toNat = hit.toNat + 1 := usize_add_one_toNat (by omega)
        grepFastLinesLoop buf pat first (hit + 1) limit len plen lineNum curLine lastLinePos
          (by omega) hlim_len hlim_sum hlim_buf hlen hplen hplen_pos (by omega) accStr matches_
    else
      (accStr, matches_)
  else
    (accStr, matches_)
termination_by limit.toNat - pos.toNat
decreasing_by
  · change limit.toNat - (nl + 1).toNat < limit.toNat - pos.toNat
    omega
  · change limit.toNat - (hit + 1).toNat < limit.toNat - pos.toNat
    omega

def grepFastLines (buf pat : ByteArray) (lineNum : Bool) : String × USize :=
  let len := buf.usize
  let plen := pat.usize
  have hlen : len.toNat ≤ buf.size := by
    change buf.size % USize.size ≤ buf.size
    exact Nat.mod_le _ _
  have hplen : plen.toNat ≤ pat.size := by
    change pat.size % USize.size ≤ pat.size
    exact Nat.mod_le _ _
  if hp0 : plen == 0 then
    ("", 0)
  else if hlt : len < plen then
    ("", 0)
  else
    have hplen_pos : 0 < plen.toNat := usize_pos_of_ne_zero (by simpa using hp0)
    have hz0 : (0 : USize).toNat = 0 := USize.toNat_zero
    let limit := len - plen + 1
    let first := pat.uget 0 (by omega)
    if hok : limit.toNat ≤ len.toNat ∧ limit.toNat + plen.toNat ≤ USize.size ∧ limit.toNat + plen.toNat ≤ buf.size + 1 then
      grepFastLinesLoop buf pat first 0 limit len plen lineNum 1 0 (Nat.zero_le _) hok.1 hok.2.1 hok.2.2 hlen hplen hplen_pos (Nat.zero_le _) "" 0
    else
      ("", 0)

end Leash.FastScan
