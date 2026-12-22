structure Gen where
  state : UInt64

abbrev G := StateM Gen

def next : G UInt64 := do
  let a : UInt64 := (← get).state + 0x9E3779B97F4A7C15
  set ({ state := a } : Gen)
  let b : UInt64 := (a ^^^ (a >>> 30)) * 0xBF58476D1CE4E5B9
  let c : UInt64 := (b ^^^ (b >>> 27)) * 0x94D049BB133111EB
  return c ^^^ (c >>> 31)

def below (n : Nat) : G Nat := return (← next).toNat % n

def pick (xs : Array String) : G String := return xs[← below xs.size]!

def edges : Array Int := #[0, 1, 2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63]

def number (nonzero : Bool) : G Int := do
  let n ← match ← below 4 with
    | 0 => return (← below 9) + 1
    | 1 => pure (Int.ofNat ((← next).toNat >>> (← below 64)))
    | _ => pure (edges[← below edges.size]! + (← below 5) - 2)
  let n := min n (2 ^ 63 - 1)
  let n := if (← below 2) == 0 then -n else n
  let n := if (← below 24) == 0 then -2 ^ 63 else n
  return if nonzero && n == 0 then -1 else n

def names : Array String := #["a", "b", "c"]

def atom (nonzero : Bool) : G String := do
  if !nonzero && (← below 2) == 0 then
    if (← below 16) == 0 then return "d" else pick names
  else
    let n ← number nonzero
    return if n < 0 && (← below 2) == 0 then s!"({n})" else toString n

def expr : Nat → G String
  | 0 => atom false
  | f + 1 => do
    let gap ← pick #["", " ", " "]
    match ← below 20 with
    | 0 | 1 => atom false
    | 2 | 3 => return s!"-{gap}{← expr f}"
    | 4 | 5 => return s!"({← expr f})"
    | 6 => return s!"({← pick names} {← pick #["+=", "-=", "*="]} {← expr f})"
    | 7 => return s!"({← pick names}{gap}{← pick #["/=", "%="]}{← divisor f})"
    | 8 =>
      let skipped ← pick #["1/0", "7%0", "(a/=0)", "(b%=0)", "(c+=1/0)", "-(5/(1-1))"]
      match ← below 4 with
      | 0 => return s!"(0 && {skipped})"
      | 1 => return s!"(1 || {skipped})"
      | 2 => return s!"(1 ? {← expr f} : {skipped})"
      | _ => return s!"(0 ? {skipped} : {← expr f})"
    | 9 | 10 | 11 | 12 => return s!"{← expr f}{gap}{← pick #["/", "%"]}{gap}{← divisor f}"
    | _ => return s!"{← expr f}{gap}{← pick #["+", "-", "*"]}{gap}{← expr f}"
where
  divisor (f : Nat) : G String := do
    match ← below 30 with
    | 0 => return "0"
    | 1 => return s!"({← expr f})"
    | 2 | 3 | 4 => pick names
    | _ => atom true

def line (n : Nat) : G String := do
  let given (v : String) : G String := return s!"{v}={← number false}"
  let vars := s!"{← given "a"};{← given "b"};{← given "c"};d='{← pick #["a-3", "b*2", "-c", "7%3"]}'"
  let e ← if (← below 5) == 0 then
      return s!"{vars}\n{← pick names}={← number false};(({← pick names}{← pick #["+=", "-=", "*=", "/=", "%="]}{← expr 3})); echo \"{n} $? $a $b $c\"\n"
    else expr 4
  match ← below 4 with
  | 0 => return s!"{vars}\n(({e})); echo \"{n} $? $a $b $c\"\n"
  | 1 => return s!"{vars}\nlet '{e}'; echo \"{n} $? $a $b $c\"\n"
  | 2 => return s!"{vars};r=\nr=$(({e}))\necho \"{n} $? $r $a $b $c\"\n"
  | _ => return s!"{vars}\necho $(({e}))\necho \"{n} $? $a $b $c\"\n"

def failing : G String := do
  let bad ← pick #["1/0", "7%0", "(b/=0)", "2**-1", "08", "3#9", "(c=3,1/0)", "(a=6)/0", "-(b=4)%0", "(1?a=8)", ""]
  match ← below 4 with
  | 0 => return s!"({← expr 1})+{bad}"
  | 1 => return s!"{← pick names}={← expr 1},{bad}"
  | 2 => return s!"{← pick names}{← pick #["+=", "=", "*="]}({← pick names}={← expr 1})+{bad}"
  | _ => return s!"{← pick names}++,{← pick names}={← expr 1},{bad}"

def places : Array (String × (String → String → String)) := #[
  ("$(( ))", fun e _ => s!"echo $(({e}))"),
  ("(( ))", fun e _ => s!"(({e}))"),
  ("let", fun e e2 => s!"let '{e}' '{e2}'"),
  ("subscript read", fun e _ => "echo ${v[(" ++ e ++ ")%5]}"),
  ("subscript read, quoted", fun e _ => "echo \"x${v[(" ++ e ++ ")%5]:-y}\""),
  ("subscript length", fun e _ => "echo ${#v[(" ++ e ++ ")%5]}"),
  ("subscript assign", fun e _ => s!"v[({e})%5]=7"),
  ("subscript append", fun e _ => s!"v[({e})%5]+=7"),
  ("subscript in a list", fun e e2 => s!"v=([({e})%5]=7 8 [({e2})%5]=9)"),
  ("subscript in an added list", fun e e2 => s!"v+=([({e})%5]=7 8 [({e2})%5]=9)"),
  ("subscript in an expression", fun e e2 => s!"((v[({e})&3]={e2}))"),
  ("subscript with +=", fun e e2 => s!"((v[({e})&3]+={e2}))"),
  ("subscript with ++", fun e e2 => s!"((v[({e})&3]++ + ++v[({e2})&3]))"),
  ("substring", fun e _ => "echo ${s:(" ++ e ++ ")%9}"),
  ("substring with length", fun e e2 => "echo \"${s:(" ++ e ++ ")%9:(" ++ e2 ++ ")%5}\""),
  ("array slice", fun e e2 => "echo ${v[@]:(" ++ e ++ ")%9:(" ++ e2 ++ ")%5}"),
  ("quoted array slice", fun e e2 => "echo \"${v[@]:(" ++ e ++ ")%9:(" ++ e2 ++ ")%5}\""),
  ("parameter slice", fun e e2 => "echo \"${@:((" ++ e ++ ")&3)+1:(" ++ e2 ++ ")%5}\""),
  ("substring of an element", fun e e2 => "echo ${v[(" ++ e ++ ")%5]:(" ++ e2 ++ ")%5}"),
  ("substring of an unset name", fun e e2 => "echo ${nope:" ++ e ++ ":" ++ e2 ++ "}${none[@]:" ++ e ++ "}"),
  ("for start", fun e _ => s!"for (({e}; 1; 1)); do break; done"),
  ("for test", fun e _ => s!"for ((; {e}; 1)); do break; done"),
  ("for step", fun e _ => s!"n=0; for ((; n < 2; {e})); do n=$((n+1)); done"),
  ("declare -i", fun e _ => s!"declare -i i='{e}'"),
  ("declare -i later", fun e _ => s!"declare -i i=3; i='{e}'"),
  ("declare -i +=", fun e _ => s!"declare -i i=3; i+='{e}'"),
  ("declare -i before a command", fun e _ => s!"declare -i i=3; i+='{e}' true"),
  ("declare -i list", fun e e2 => s!"declare -ai w; w=(1 '{e}' '{e2}'); i=$\{w[*]}"),
  ("declare -i element", fun e e2 => s!"declare -ai v; v[({e})%5]+='{e2}'"),
  ("export", fun e _ => s!"declare -i i; export i='{e}'"),
  ("export +=", fun e _ => s!"declare -i i=3; export i+='{e}'"),
  ("read", fun e e2 => s!"declare -i i; IFS=@ read i i <<< '{e}@{e2}'"),
  ("local -i", fun e _ => s!"f() \{ local -i i='{e}'; echo $i; }; f"),
  ("assigning default", fun e _ => "unset i; declare -i i; echo ${i:=" ++ e ++ "}"),
  ("[[ -eq ]]", fun e e2 => s!"[[ '{e}' -eq '{e2}' ]]"),
  ("[[ -v ]]", fun e _ => s!"[[ -v 'v[({e})%5]' ]]"),
  ("test -v", fun e _ => s!"test -v 'v[({e})%5]'"),
  ("[ ! -v ]", fun e _ => s!"[ ! -v 'v[({e})%5]' ]"),
  ("unset", fun e e2 => s!"unset 'v[({e})%5]' 'v[({e2})%5]'"),
  ("printf -v subscript", fun e _ => s!"printf -v 'v[({e})%5]' x"),
  ("printf -v value", fun e _ => s!"declare -i i; printf -v i %s '{e}'"),
  ("nested", fun e e2 => s!"x='{e}'; echo $((x + ({e2})))"),
  ("nested twice", fun e e2 => s!"x='{e2},y'; y='{e}'; (({e2},x))"),
  ("nested subscript", fun e _ => s!"x='({e})%5'; echo $\{v[x]}"),
  ("readonly", fun e e2 => s!"f() \{ local -r r=2; (({e}, r={e2}, a=9)); }; f"),
  ("readonly bump", fun e _ => s!"f() \{ local -r r=2; echo $(({e}, r++, a=9)); }; f"),
  ("readonly element", fun e e2 => s!"f() \{ local -ar r=(2); ((r[({e})&3]={e2}, a=9)); }; f"),
  ("local", fun e _ => s!"f() \{ local a=3; (({e})); echo $a; }; f"),
  ("bad token", fun e _ => s!"((a={e} @))"),
  ("assignment to a value", fun e e2 => s!"((a=5=({e}), c={e2}))"),
  ("assignment after a sign", fun e e2 => s!"((b={e}, a=-c=({e2})))"),
  ("step after a step", fun e e2 => s!"((c={e}, a=--b--({e2})))"),
  ("assignment after a step", fun e e2 => s!"((c={e}, a=++b*=({e2})))"),
  ("bad token after a name", fun e _ => s!"x='{e}'; ((a=7,x 08))"),
  ("subshell", fun e _ => s!"(echo $(({e})); echo $a)"),
  ("command substitution", fun e _ => s!"i=$( (({e})); echo $a)"),
  ("background", fun e _ => s!"echo $(({e})) & wait"),
  ("pipeline", fun e _ => s!"(({e})) | cat"),
  ("eval", fun e _ => s!"eval '(({e}))'"),
  ("default word", fun e _ => "echo ${nope:-$((" ++ e ++ "))}"),
  ("assignment", fun e e2 => s!"i=$(({e})) x=$(({e2}))"),
  ("before a command", fun e e2 => s!"i=$(({e})) true $(({e2}))"),
  ("case", fun e _ => s!"case $(({e})) in *) ;; esac"),
  ("and or", fun e e2 => s!"(({e})) && ((a++)) || (({e2}))")]

def placeCase (n : Nat) (place : String → String → String) : G String := do
  let some_ : G String := do if (← below 3) == 0 then expr 2 else failing
  let tight (e : String) := e.replace " " ""
  let given : G String := return toString ((← below 9) : Nat)
  let (e, e2) := (tight (← some_), tight (← some_))
  return "unset i w x y; unset v; v=(1 2 3); s=hello; set -- p q r; d='c=7,b*2'\n" ++
    s!"a={← given}; b={← given}; c={← given}\n{place e e2}\n" ++
    "echo \"" ++ toString n ++ " $? $a $b $c [$i] [${v[*]}] [${!v[*]}]\"\n"

def comparePlaces (shell other : String) (dir : System.FilePath) (total : Nat) (seed : Gen) : IO UInt32 := do
  let runCase (sh text : String) : IO String := do
    IO.FS.writeFile (dir / "place.sh") text
    let out ← IO.Process.output { cmd := sh, args := #[(dir / "place.sh").toString] }
    return s!"{out.stdout}status {out.exitCode}"
  let mut gen := seed
  let mut differ := 0
  for (name, place) in places do
    let mut cases := #[]
    for n in [0 : total] do
      let (text, g) := (placeCase n place).run gen
      gen := g
      cases := cases.push text
    let all := String.join cases.toList
    let mut bad := 0
    if (← runCase shell all) != (← runCase other all) then
      for text in cases do
        let (x, y) := (← runCase shell text, ← runCase other text)
        if x != y then
          if bad == 0 then IO.println s!"{name}: [{x}] against [{y}]:\n{text}"
          bad := bad + 1
      if bad == 0 then
        IO.println s!"{name}: differs only when all cases run together"
        bad := 1
    IO.println s!"{name}: {bad} of {total} differ"
    differ := differ + bad
  IO.println s!"{places.size} places, {places.size * total} cases: {differ} differ"
  return if differ == 0 then 0 else 1

def run (shell : String) (script : System.FilePath) : IO (Array String × String × UInt32) := do
  let out ← IO.Process.output { cmd := shell, args := #[script.toString] }
  return ((out.stdout.splitOn "\n").toArray, out.stderr, out.exitCode)

def numberAndStatus (l : String) : List String := (l.splitOn " ").take 2

def onlyUndone (shell other : String) (script : System.FilePath) (case_ : String) : IO Bool := do
  IO.FS.writeFile script case_
  let (x, xe, _) ← run shell script
  let (y, ye, _) ← run other script
  let one := x.back?.isSome && x.size == y.size && (x.toList.map numberAndStatus) == (y.toList.map numberAndStatus)
  return one && !xe.isEmpty && !ye.isEmpty

def main (args : List String) : IO UInt32 := do
  let shell :: other :: dir :: count :: rest := args
    | IO.eprintln "usage: ArithCompare SHELL OTHER WORKDIR COUNT [SEED [places]]"
      return 2
  let some total := count.toNat? | return 2
  let batch := 5000
  let mut gen : Gen := ⟨((rest.head?.bind (·.toNat?)).getD 1).toUInt64⟩
  if rest[1]? == some "places" then return ← comparePlaces shell other dir total gen
  let mut wrong := 0
  let mut undone := 0
  let script := System.FilePath.mk dir / "arith.sh"
  let single := System.FilePath.mk dir / "single.sh"
  for b in [0 : (total + batch - 1) / batch] do
    let mut cases := #[]
    for i in [b * batch : min total ((b + 1) * batch)] do
      let (l, g) := (line i).run gen
      gen := g
      cases := cases.push l
    IO.FS.writeFile script (String.join cases.toList)
    let (x, _, xc) ← run shell script
    let (y, _, yc) ← run other script
    if x.size != y.size || xc != yc || x.size ≤ cases.size then
      IO.println s!"batch {b}: {x.size} lines and status {xc} against {y.size} lines and status {yc}"
      wrong := wrong + 1
    for (p, q) in x.zip y do
      if p != q then
        let case_ := cases[((p.splitOn " ").head?.bind (·.toNat?)).getD 0 - b * batch]?.getD ""
        if ← onlyUndone shell other single case_ then
          if undone < 3 then IO.println s!"after an error, [{p}] against [{q}]:\n{case_}"
          undone := undone + 1
        else
          if wrong < 20 then IO.println s!"[{p}] against [{q}]:\n{case_}"
          wrong := wrong + 1
  IO.println s!"{total} expressions: {wrong} with another value or status, {undone} that fail in both shells but leave other variables"
  return if wrong + undone == 0 then 0 else 1
