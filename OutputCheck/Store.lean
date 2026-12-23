namespace OutputCheck

def forceNat (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k + 1

def wmask : Nat → Nat
  | 1 => 255
  | 2 => 65535
  | 4 => 4294967295
  | 8 => 18446744073709551615
  | _ => 0

def bmask : Nat → Nat
  | 1 => 1
  | 2 => 3
  | 4 => 15
  | 8 => 255
  | _ => 0

inductive FileTree where
  | empty
  | leaf (packed : Nat)
  | node (a b c d : FileTree)

def fileLeaf (off : Nat) (t : FileTree) : Nat :=
  match t with
  | .leaf packed => (packed >>> (8 * (off &&& 4095))) &&& 0xff
  | _ => 0

def fileNode (off : Nat) (t : FileTree) : Nat :=
  match t with
  | .node a b c d =>
    match (off >>> 12) &&& 3 with
    | 0 => fileLeaf off a
    | 1 => fileLeaf off b
    | 2 => fileLeaf off c
    | _ => fileLeaf off d
  | _ => 0

def fileGet (off : Nat) (t : FileTree) : Nat :=
  if off >>> 16 = 0 then
    match t with
    | .node a b c d =>
      match (off >>> 14) &&& 3 with
      | 0 => fileNode off a
      | 1 => fileNode off b
      | 2 => fileNode off c
      | _ => fileNode off d
    | _ => 0
  else 0

def fileBytes (size : Nat) (t : FileTree) : List Nat :=
  (List.range size).map (fun i => fileGet i t)

structure Page where
  key : Nat
  vals : Nat
  mask : Nat

abbrev Mem := List Page

def pageFind : Mem → Nat → Nat × Nat
  | [], _ => (0, 0)
  | p :: rest, key =>
    if key == p.key then (p.vals, p.mask) else pageFind rest key

def pageAlter : Mem → Nat → Nat → Nat → Nat → Mem
  | [], key, off, w, v =>
    [{ key := forceNat key, vals := forceNat ((v &&& wmask w) <<< (8 * off)),
       mask := forceNat (bmask w <<< off) }]
  | p :: rest, key, off, w, v =>
    if key == p.key then
      let wx := wmask w
      let old := (p.vals >>> (8 * off)) &&& wx
      let vals' := forceNat (p.vals ^^^ ((old ^^^ (v &&& wx)) <<< (8 * off)))
      let mask' := forceNat (p.mask ||| (bmask w <<< off))
      { key := forceNat key, vals := vals', mask := mask' } :: rest
    else
      p :: pageAlter rest key off w v

def memGet (m : Mem) (addr : Nat) : Nat :=
  let page := pageFind m (addr >>> 10)
  let off := addr &&& 1023
  if (page.2 >>> off) &&& 1 == 0 then 256
  else (page.1 >>> (8 * off)) &&& 0xff

def memGetWord (m : Mem) (addr w : Nat) : Option Nat :=
  let off := addr &&& 1023
  let wx := wmask w
  if wx == 0 then none
  else if off + w ≤ 1024 then
    let page := pageFind m (addr >>> 10)
    let pres := (page.2 >>> off) &&& bmask w
    if pres == bmask w then some ((page.1 >>> (8 * off)) &&& wx) else none
  else none

def memWriteWord (m : Mem) (addr w v : Nat) : Option Mem :=
  let off := addr &&& 1023
  if wmask w == 0 then none
  else if off + w ≤ 1024 then some (pageAlter m (addr >>> 10) off w v)
  else none

end OutputCheck
