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

def value : G String := do
  let mut out := ""
  for _ in [0 : ← below 5] do
    out := out ++ (← pick #["a", "b", "-v", " ", " ", "  ", ":", ":", "\n", "\t"])
  return out

def joined (piece : G String) (most : Nat) : G String := do
  let mut out := ""
  for _ in [0 : ← below (most + 1)] do
    out := out ++ (← piece)
  return out

def name : G String := pick #["x", "e", "v", "w", "1", "2", "a[0]", "a[1]", "a[n+=1]", "@", "*", "a[@]", "a[*]"]

def operand : G String :=
  joined (pick #["a", "b", "?", "*", "[ab]", "-v", " ", ":", "\"*\"", "'b'", "$v", "\"$w\"", "\\*", "$((n+=1))", "~"]) 2

def replacement : G String :=
  joined (pick #["X", "<&>", "\"&\"", "\\&", "y z", ":", "$w", "\"$v\"", "$((n+=1))", "'q r'", "~/r"]) 2

def operated : G String := do
  let on ← pick #["@", "@", "*", "*", "a[@]", "a[@]", "a[*]", "a[*]", "m[@]", "m[*]", "m[k]", "a[1]", "a[n+=1]", "v", "x", "e", "1"]
  match ← below 5 with
  | 0 | 1 => return s!"$\{{on}{← pick #["%", "%%", "#", "##", "^", "^^", ",", ",,"]}{← operand}}"
  | 2 | 3 => return s!"$\{{on}{← pick #["/", "//", "/#", "/%"]}{← operand}/{← replacement}}"
  | _ => return s!"$\{{on}@{← pick #["Q", "U", "L", "u", "E", "P", "A", "a"]}}"

def plain : G String := do
  match ← below 14 with
  | 0 => return "$x"
  | 1 => return "$e"
  | 2 => pick #["$1", "${a[1]}", "${v%b}", "${#v}"]
  | 3 => pick #["$@", "${a[@]}", "${@:2}", "${a[@]:1}", "${!a[@]}"]
  | 4 => pick #["$*", "${a[*]}"]
  | 5 => pick #["$(printf ' b ')", "$(printf 'c d\n\n')", "$(printf :)", "$(printf '%s' \"$v\")", "$(printf '%s ' \"$@\")"]
  | 6 => return "$((n+=1))"
  | 7 | 8 | 9 => operated
  | 10 => pick #["${*:2}", "${a[*]:1}", "${*:1:1}", "${!a[*]}", "${#a[@]}", "${#a[*]}", "${!n@}", "${!n*}"]
  | _ => pick #["$v", "$w", "${v}"]

mutual
def other (inQuotes : Bool) : Nat → G String
  | 0 => plain
  | f + 1 => do
    let op ← pick #[":-", "-", ":+", "+"]
    let start ← if !inQuotes && (← below 8) == 0 then pick #["~", "~/", "~/c d", "~root", "~root/x", "~nosuchuser", "~+", "a:~/x"] else pure ""
    return s!"$\{{← name}{op}{start}{← joined (if inQuotes then inside f else within f) 3}}"

def inside : Nat → G String
  | 0 => pick #["k", " ", ":", "l m", "$v", "$@"]
  | f + 1 => do
    match ← below 6 with
    | 0 | 1 => pick #["k", " ", ":", "l m", "'q r'", "\\a"]
    | 2 | 3 | 4 => plain
    | _ => other true f

def quote (f : Nat) : G String := do
  match ← below 6 with
  | 0 => pick #["\"\"", "''"]
  | 1 => pick #["'q r'", "':'", "\\ ", "\\:"]
  | 2 => pick #["\"$@\"", "\"${a[@]}\"", "\"$*\"", "\"${a[*]}\"", "\"$e\"", "\"$v\""]
  | _ => return s!"\"{← joined (inside f) 3}\""

def within : Nat → G String
  | 0 => pick #["g", " ", ":", "h i", " j", "$v", "\"$@\"", "\"o p\""]
  | f + 1 => do
    match ← below 8 with
    | 0 | 1 => pick #["g", " ", ":", "h i", " j"]
    | 2 | 3 | 4 => quote f
    | 5 | 6 => plain
    | _ => other false f
end

def piece : G String := do
  match ← below 10 with
  | 9 => pick #["~/x", "c:~/d", ":~root", "~nosuchuser:", "k=~/x", "~+"]
  | 0 | 1 => pick #["c", "s:t", "-u"]
  | 2 | 3 => quote 3
  | 4 | 5 | 6 => plain
  | _ => other false 3

def ifsValues : Array String := #["' \t\n'", "':'", "' :'", "': '", "''", "b", "$'\\n'"]

def line (all : Bool) : G String := do
  let given : G String := return s!"'{← value}'"
  let list : G String := joined (return s!" {← given}") 3
  let ifs ← if (← below 2) == 0 then pure "unset IFS" else pure s!"IFS={← pick (if all then ifsValues else ifsValues.take 1)}"
  let start := s!"unset IFS x m; HOME=/h; declare -A m; m[k]={← given}; e=; n=0; v={← given}; w={← given}; a=({← list}); set --{← list}; {ifs}"
  let word ← joined piece 3
  let use := match ← below 4 with
    | 0 => s!"show {word}"
    | 1 => s!"r=(); for i in {word}; do r+=(\"$i\"); done; show \"$\{r[@]}\""
    | 2 => s!"y={word}; show \"$y\""
    | _ => s!"r=({word}); show \"$\{r[@]}\""
  return s!"{start}\n{use}\nprintf ' n=%s \\036' \"$n\"\n"

def run (shell : String) (script : System.FilePath) : IO (Array String) := do
  let out ← IO.Process.output { cmd := shell, args := #[script.toString] }
  return (out.stdout.splitOn "\x1e").toArray

def main (args : List String) : IO UInt32 := do
  let shell :: other :: dir :: count :: rest := args
    | IO.eprintln "usage: WordCompare SHELL OTHER WORKDIR COUNT [SEED] [blanks]"
      return 2
  let some total := count.toNat? | return 2
  let batch := 2000
  let mut gen : Gen := ⟨((rest.head?.bind (·.toNat?)).getD 1).toUInt64⟩
  let mut wrong := 0
  let script := System.FilePath.mk dir / "words.sh"
  for b in [0 : (total + batch - 1) / batch] do
    let mut cases := #[]
    for _ in [b * batch : min total ((b + 1) * batch)] do
      let (l, g) := (line (!rest.contains "blanks")).run gen
      gen := g
      cases := cases.push l
    IO.FS.writeFile script ("show() { printf '%s|' \"$#\"; printf '[%s]' \"$@\"; }\n" ++ String.join cases.toList)
    let x ← run shell script
    let y ← run other script
    if x.size != cases.size + 1 || y.size != cases.size + 1 then
      IO.println s!"batch {b}: {x.size} and {y.size} answers to {cases.size} words"
      wrong := wrong + 1
    for ((p, q), c) in (x.zip y).zip cases do
      if p != q then
        if wrong < 2000 then IO.println s!"[{p}]\nagainst [{q}]:\n{c}\x1e"
        wrong := wrong + 1
  IO.println s!"{total} words: {wrong} with other arguments"
  return if wrong == 0 then 0 else 1
