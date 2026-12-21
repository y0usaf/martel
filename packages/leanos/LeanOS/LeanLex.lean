namespace LeanOS.LeanLex

structure Finding where
  line : Nat
  kind : String
  deriving Inhabited

structure Scan where
  findings : Array Finding := #[]
  idents : Array (Nat × String) := #[]

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || c == '.'

def lineAt (cs : Array Char) (i : Nat) : Nat :=
  (cs.extract 0 i).foldl (fun n c => if c == '\n' then n + 1 else n) 1

def at? (cs : Array Char) (i : Nat) (c : Char) : Bool := cs[i]? == some c

def countHashes (cs : Array Char) (i k : Nat) : Nat :=
  if h : i + k < cs.size then
    if cs[i + k] == '#' then countHashes cs i (k + 1) else k
  else k
termination_by cs.size - (i + k)

def scanTo (cs : Array Char) (k : Nat) (stopc : Char) : Nat :=
  if h : k < cs.size then
    if cs[k] == stopc then k + 1 else scanTo cs (k + 1) stopc
  else k + 1
termination_by cs.size - k

def identStop (cs : Array Char) (k : Nat) : Nat :=
  if h : k < cs.size then
    if isIdentChar cs[k] then identStop cs (k + 1) else k
  else k
termination_by cs.size - k

def skipRaw (cs : Array Char) (i hashes : Nat) : Nat :=
  if h : i < cs.size then
    if cs[i] == '"' && (List.range hashes).all (fun k => at? cs (i + 1 + k) '#') then i + 1 + hashes
    else skipRaw cs (i + 1) hashes
  else i
termination_by cs.size - i

mutual
def skipString (cs : Array Char) (fuel : Nat) (i : Nat) (interp : Bool) (acc : Scan) : Nat × Scan :=
  match fuel with
  | 0 => (i, acc)
  | fuel + 1 =>
    if i ≥ cs.size then (i, acc)
    else
      let c := cs[i]!
      if c == '\\' then skipString cs fuel (i + 2) interp acc
      else if c == '"' then (i + 1, acc)
      else if interp && c == '{' then
        let (j, acc') := code cs fuel (i + 1) 1 acc
        skipString cs fuel j interp acc'
      else skipString cs fuel (i + 1) interp acc

def code (cs : Array Char) (fuel : Nat) (i : Nat) (depth : Nat) (acc : Scan) : Nat × Scan :=
  match fuel with
  | 0 => (i, acc)
  | fuel + 1 =>
    if i ≥ cs.size then (i, acc)
    else
      let c := cs[i]!
      let prevIdent := i > 0 && isIdentChar cs[i - 1]!
      if c == '-' && at? cs (i + 1) '-' then
        code cs fuel (i + 2) depth { acc with findings := acc.findings.push ⟨lineAt cs i, "line comment --"⟩ }
      else if c == '/' && at? cs (i + 1) '-' then
        code cs fuel (i + 2) depth { acc with findings := acc.findings.push ⟨lineAt cs i, "block comment /-"⟩ }
      else if c == '"' then
        let interp := i ≥ 2 && cs[i - 1]! == '!' && (cs[i - 2]! == 's' || cs[i - 2]! == 'm' || cs[i - 2]! == 'f')
        let (j, acc') := skipString cs fuel (i + 1) interp acc
        code cs fuel j depth acc'
      else if c == 'r' && !prevIdent && (at? cs (i + 1) '"' || at? cs (i + 1) '#') then
        let h := countHashes cs (i + 1) 0
        if at? cs (i + 1 + h) '"' then code cs fuel (skipRaw cs (i + 2 + h) h) depth acc
        else code cs fuel (i + 1) depth acc
      else if c == '\'' && !prevIdent then
        if at? cs (i + 1) '\\' then
          code cs fuel (scanTo cs (i + 3) '\'') depth acc
        else if at? cs (i + 2) '\'' then code cs fuel (i + 3) depth acc
        else code cs fuel (i + 1) depth acc
      else if c == '«' then
        code cs fuel (scanTo cs (i + 1) '»') depth acc
      else if c == '{' then code cs fuel (i + 1) (depth + 1) acc
      else if c == '}' then
        if depth == 1 then (i + 1, acc) else code cs fuel (i + 1) (if depth == 0 then 0 else depth - 1) acc
      else if (c.isAlpha || c == '_') && !prevIdent then
        let j := identStop cs i
        let tok := String.ofList (cs.extract i j).toList
        code cs fuel j depth { acc with idents := acc.idents.push (i, tok) }
      else code cs fuel (i + 1) depth acc
end

def forbiddenWords : List String := ["sorry", "admit", "native_decide", "axiom", "unsafe", "dbg_trace"]

def scanSource (src : String) : Scan :=
  let cs := src.toList.toArray
  let (_, acc) := code cs (cs.size + 1) 0 0 {}
  let forb := acc.idents.filterMap fun (pos, tok) =>
    if (tok.splitOn ".").any (fun part => forbiddenWords.contains part) then
      some (⟨lineAt cs pos, s!"forbidden token {tok}"⟩ : Finding)
    else none
  { acc with findings := acc.findings ++ forb }

end LeanOS.LeanLex
