@[extern "syscall"] opaque Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize
@[extern "load8"] opaque Posix.load8 (addr : USize) : BaseIO UInt64
@[extern "load16"] opaque Posix.load16 (addr : USize) : BaseIO UInt64
@[extern "load32"] opaque Posix.load32 (addr : USize) : BaseIO UInt64
@[extern "load64"] opaque Posix.load64 (addr : USize) : BaseIO UInt64
@[extern "store8"] opaque Posix.store8 (addr : USize) (value : UInt64) : BaseIO Unit
@[extern "store16"] opaque Posix.store16 (addr : USize) (value : UInt64) : BaseIO Unit
@[extern "store32"] opaque Posix.store32 (addr : USize) (value : UInt64) : BaseIO Unit
@[extern "store64"] opaque Posix.store64 (addr : USize) (value : UInt64) : BaseIO Unit

inductive Width where
  | w1 | w2 | w4 | w8

def Width.bytes : Width → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4
  | .w8 => 8

def widths : List Width := [.w1, .w2, .w4, .w8]

def load (at_ : USize) : Width → BaseIO UInt64
  | .w1 => Posix.load8 at_
  | .w2 => Posix.load16 at_
  | .w4 => Posix.load32 at_
  | .w8 => Posix.load64 at_

def store (at_ : USize) (v : UInt64) : Width → BaseIO Unit
  | .w1 => Posix.store8 at_ v
  | .w2 => Posix.store16 at_ v
  | .w4 => Posix.store32 at_ v
  | .w8 => Posix.store64 at_ v

def size : Nat := 48

def pattern (i : Nat) : UInt8 := UInt8.ofNat (0x81 + 5 * i)

def little (byte : Nat → UInt8) (off n : Nat) : UInt64 :=
  (List.range n).foldl (fun v i => v ||| ((byte (off + i)).toUInt64 <<< UInt64.ofNat (8 * i))) 0

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def fromKernel (at_ : USize) : IO Nat := do
  let mut got := 0
  for _ in [0:size] do
    if got < size then
      let n ← Posix.syscall6 0 0 (at_ + USize.ofNat got) (USize.ofNat (size - got)) 0 0 0
      if n == 0 || n.toNat > size then break
      got := got + n.toNat
  if got != size then return 1
  let mut bad := 0
  for w in widths do
    for off in [0:size - w.bytes + 1] do
      if (← load (at_ + USize.ofNat off) w) != little pattern off w.bytes then bad := bad + 1
  pure bad

def againstModel (at_ : USize) (rounds : Nat) : IO Nat := do
  let mut s : UInt64 := 88172645463325252
  let mut model : Array UInt8 := Array.replicate size 0
  for i in [0:size] do
    model := model.set! i (pattern i)
  let mut bad := 0
  for r in [0:rounds] do
    s := next s
    let v := if r % 7 == 0 then 0xffffffffffffffff else if r % 11 == 0 then 0x8000000080008080 else s
    let w := widths[(s >>> 20).toNat % 4]?.getD .w1
    let off := (s >>> 40).toNat % (size - w.bytes + 1)
    store (at_ + USize.ofNat off) v w
    for i in [0:w.bytes] do
      model := model.set! (off + i) (v >>> UInt64.ofNat (8 * i)).toUInt8
    for i in [0:size] do
      if (← Posix.load8 (at_ + USize.ofNat i)) != (model[i]!).toUInt64 then bad := bad + 1
    if (← load (at_ + USize.ofNat off) w) != little (model[·]!) off w.bytes then bad := bad + 1
  pure bad

def asValues (at_ : USize) : IO Nat := do
  for (f, i) in [Posix.store8 at_, fun v => Posix.store8 (at_ + 1) v].zipIdx do
    f (UInt64.ofNat (0xaaf0 + i))
  let seen ← ([Posix.load8].mapM fun f => f (at_ + 1) : BaseIO _)
  let both ← ([at_].mapM Posix.load16 : BaseIO _)
  pure (if seen == [0xf1] && both == [0xf1f0] then 0 else 1)

def tearing (at_ : USize) (w : Width) (ones : UInt64) (rounds : Nat) : IO Nat := do
  Posix.store64 at_ 0
  Posix.store64 (at_ + 64) 0
  let writer ← IO.asTask (prio := .dedicated) do
    for _ in [0:2 ^ 40] do
      store at_ ones w
      store at_ 0 w
      if (← Posix.load64 (at_ + 64)) != 0 then return
  let mut bad := 0
  let mut high := 0
  let mut low := 0
  let mut reads := 0
  for _ in [0:4 * rounds] do
    let v ← load at_ w
    reads := reads + 1
    if v == ones then high := high + 1
    else if v == 0 then low := low + 1
    else bad := bad + 1
    if reads ≥ rounds && high ≥ 100 && low ≥ 100 then break
  Posix.store64 (at_ + 64) 1
  let _ ← IO.wait writer
  pure (if high < 100 || low < 100 then bad + 1 else bad)

def handover (at_ : USize) (rounds : Nat) : IO Nat := do
  let data := at_ + 256
  Posix.store64 at_ 0
  Posix.store64 (at_ + 64) 0
  let producer ← IO.asTask (prio := .dedicated) do
    for i in [1:rounds + 1] do
      for k in [0:4] do
        Posix.store64 (data + USize.ofNat (64 * k)) (UInt64.ofNat (i * 1000 + k))
      Posix.store16 at_ (UInt64.ofNat (i % 65536))
      for _ in [0:2 ^ 40] do
        if (← Posix.load16 (at_ + 64)) == UInt64.ofNat (i % 65536) then break
  let mut bad := 0
  for i in [1:rounds + 1] do
    for _ in [0:2 ^ 40] do
      if (← Posix.load16 at_) == UInt64.ofNat (i % 65536) then break
    for k in [0:4] do
      if (← Posix.load64 (data + USize.ofNat (64 * k))) != UInt64.ofNat (i * 1000 + k) then bad := bad + 1
    Posix.store16 (at_ + 64) (UInt64.ofNat (i % 65536))
  let _ ← IO.wait producer
  pure bad

def atTheEdge : IO Nat := do
  let m ← Posix.syscall6 9 0 8192 3 0x22 (0 - 1) 0
  if m == 0 - 1 then return 1
  if (← Posix.syscall6 10 (m + 4096) 4096 0 0 0 0) != 0 then return 1
  let mut bad := 0
  for w in widths do
    let last := m + USize.ofNat (4096 - w.bytes)
    store last 0xa5a5a5a5a5a5a5a5 w
    if (← load last w) != little (fun _ => 0xa5) 0 w.bytes then bad := bad + 1
  pure bad

def side (at_ mine theirs : USize) (w : Width) (mask : UInt64) (rounds : Nat) : IO Nat := do
  Posix.store8 mine 1
  for _ in [0:2 ^ 40] do
    if (← Posix.load8 theirs) != 0 then break
  let mut bad := 0
  for i in [0:rounds] do
    let v := UInt64.ofNat i &&& mask
    store at_ v w
    if (← load at_ w) != v then bad := bad + 1
  pure bad

def neighbours (at_ : USize) (w : Width) (mask : UInt64) (rounds : Nat) : IO Nat := do
  Posix.store64 at_ 0
  Posix.store64 (at_ + 8) 0
  Posix.store8 (at_ + 64) 0
  Posix.store8 (at_ + 128) 0
  let other ← IO.asTask (prio := .dedicated)
    (side (at_ + USize.ofNat w.bytes) (at_ + 128) (at_ + 64) w mask rounds)
  let mine ← side at_ (at_ + 64) (at_ + 128) w mask rounds
  pure (mine + (← IO.ofExcept other.get))

def peakKiB : IO Nat := do
  let status ← IO.FS.Handle.mk "/proc/self/status" .read
  let text := String.fromUTF8! (← status.read 4096)
  for line in text.splitOn "\n" do
    if line.startsWith "VmHWM:" then
      return (String.ofList (line.toList.filter Char.isDigit)).toNat?.getD 0
  pure 0

def toKernel (at_ : USize) : IO Unit := do
  for i in [0:size] do
    Posix.store8 (at_ + USize.ofNat i) 0x2e
  Posix.store64 (at_ + 1) 0x3736353433323130
  Posix.store32 (at_ + 11) 0x64636261
  Posix.store16 (at_ + 17) 0x4645
  Posix.store8 (at_ + 21) 0x5a
  let _ ← Posix.syscall6 1 1 at_ 24 0 0 0
  (← IO.getStdout).putStr "\n"

def main : IO UInt32 := do
  let at_ ← Posix.syscall6 9 0 8192 3 0x22 (0 - 1) 0
  if at_ == 0 - 1 then return 2
  let mut bad := 0
  let checks : List (String × IO Nat) := [
    ("loads of bytes the kernel wrote, every width at every offset", fromKernel at_),
    ("stores against a model, every byte after each", againstModel at_ 100000),
    ("primitives passed as values", asValues at_),
    ("an access ending on the last mapped byte reads and writes nothing past it", atTheEdge),
    ("a 1 byte store leaves its neighbour alone", neighbours (at_ + 4096) .w1 0xff 5000000),
    ("a 2 byte store leaves its neighbour alone", neighbours (at_ + 4096) .w2 0xffff 5000000),
    ("a 4 byte store leaves its neighbour alone", neighbours (at_ + 4096) .w4 0xffffffff 5000000),
    ("2 bytes are never torn", tearing (at_ + 4096) .w2 0xffff 5000000),
    ("4 bytes are never torn", tearing (at_ + 4096) .w4 0xffffffff 5000000),
    ("8 bytes are never torn", tearing (at_ + 4096) .w8 0xffffffffffffffff 5000000),
    ("data is seen before the flag that follows it", handover (at_ + 4096) 500000)]
  for (name, check) in checks do
    let n ← check
    IO.println s!"{if n == 0 then "ok" else "FAIL"} {name}: {n} wrong"
    bad := bad + n
  toKernel at_
  IO.println s!"peak {← peakKiB} KiB"
  return if bad == 0 then 0 else 1
