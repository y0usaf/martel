namespace Tsp

namespace Sha256

def root (k n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | bit + 1, lo =>
    let at_ := lo + 2 ^ bit
    root k n bit (if at_ ^ k ≤ n then at_ else lo)

def primes (count : Nat) : List Nat :=
  ((List.range 312).filter fun p => p > 1 && (List.range p).all fun d => d < 2 || p % d != 0).take count

def fraction (k p : Nat) : UInt32 := UInt32.ofNat (root k (p * 2 ^ (32 * k)) 38 0)

def rounds : Array UInt32 := ((primes 64).map (fraction 3)).toArray

def initial : Array UInt32 := ((primes 8).map (fraction 2)).toArray

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def padded (m : ByteArray) : ByteArray :=
  let fill := (119 - m.size % 64) % 64
  let zeroed := (List.range fill).foldl (fun b _ => b.push 0) (m.push 0x80)
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat ((m.size * 8) >>> (8 * (7 - i))))) zeroed

def word (b : ByteArray) (i : Nat) : UInt32 :=
  ((b.get! i).toUInt32 <<< 24) ||| ((b.get! (i + 1)).toUInt32 <<< 16) |||
    ((b.get! (i + 2)).toUInt32 <<< 8) ||| (b.get! (i + 3)).toUInt32

def schedule (b : ByteArray) (at_ : Nat) : Array UInt32 :=
  let first := (List.range 16).foldl (fun w i => w.push (word b (at_ + 4 * i))) (Array.mkEmpty 64)
  (List.range 48).foldl (fun w i =>
    let x := w[i + 1]!
    let y := w[i + 14]!
    w.push (w[i]! + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w[i + 9]! +
      (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)))) first

structure Regs where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def step (r : Regs) (k w : UInt32) : Regs :=
  let t := r.h + (rotr r.e 6 ^^^ rotr r.e 11 ^^^ rotr r.e 25) +
    ((r.e &&& r.f) ^^^ ((r.e ^^^ 0xFFFFFFFF) &&& r.g)) + k + w
  let u := (rotr r.a 2 ^^^ rotr r.a 13 ^^^ rotr r.a 22) +
    ((r.a &&& r.b) ^^^ (r.a &&& r.c) ^^^ (r.b &&& r.c))
  { a := t + u, b := r.a, c := r.b, d := r.c, e := r.d + t, f := r.e, g := r.f, h := r.g }

def block (ks : Array UInt32) (b : ByteArray) (h : Array UInt32) (i : Nat) : Array UInt32 :=
  let w := schedule b (64 * i)
  let start : Regs := ⟨h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!⟩
  let r := (List.range 64).foldl (fun r i => step r ks[i]! w[i]!) start
  #[h[0]! + r.a, h[1]! + r.b, h[2]! + r.c, h[3]! + r.d,
    h[4]! + r.e, h[5]! + r.f, h[6]! + r.g, h[7]! + r.h]

def hexWord (n : UInt32) : String :=
  String.ofList ((List.range 8).map fun i => Nat.digitChar ((n.toNat >>> (4 * (7 - i))) % 16))

def hash (m : ByteArray) : String :=
  let b := padded m
  let ks := rounds
  String.join (((List.range (b.size / 64)).foldl (block ks b) initial).toList.map hexWord)

end Sha256

def base64Digit (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (71 + n)
  else if n < 62 then Char.ofNat (n - 4)
  else if n == 62 then '+' else '/'

def base64 (b : ByteArray) : String :=
  (List.range ((b.size + 2) / 3)).foldl (fun out i =>
    let byte := fun (k : Nat) => if 3 * i + k < b.size then (b.get! (3 * i + k)).toNat else 0
    let n := byte 0 * 65536 + byte 1 * 256 + byte 2
    let left := b.size - 3 * i
    let digit := fun (shift need : Nat) =>
      if left ≥ need then base64Digit (n / 2 ^ shift % 64) else '='
    (((out.push (digit 18 1)).push (digit 12 1)).push (digit 6 2)).push (digit 0 3)) ""

inductive Mime where
  | png
  | jpeg
  | webp

def Mime.word : Mime → String
  | png => "image/png"
  | jpeg => "image/jpeg"
  | webp => "image/webp"

structure Blob where
  private mk ::
  id : String
  mime : Mime
  data : ByteArray

def Blob.ofBytes (mime : Mime) (data : ByteArray) : Blob := ⟨Sha256.hash data, mime, data⟩

end Tsp
