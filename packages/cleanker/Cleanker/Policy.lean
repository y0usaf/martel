import Cleanker.Core
import Cleanker.Arr

namespace Cleanker.Policy

open Cleanker.Core

def b (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)

def str (op cl : String) (esc : String := "") (dbl : Bool := false) (multi : Bool := false) : StrSpec :=
  { op := b op, cl := b cl, esc := b esc, dbl := dbl, multi := multi }

def blk (op cl : String) (nested : Bool := false) : BlockSpec := { op := b op, cl := b cl, nested := nested }

def im (cl : String) (opens : List (String × Nat)) (esc : Bool := true) (lits : List (String × Nat) := [])
    (ob : UInt8 := 123) (cb : UInt8 := 125) (multi : Bool := true) : IM :=
  { cl := b cl, esc := esc, lits := lits.map (fun (x, n) => (b x, n)), opens := opens.map (fun (x, n) => (b x, n)),
    ob := ob, cb := cb, multi := multi }

def ist (op : String) (m : IM) (word : Nat := 0) : ISpec := { op := b op, m := m, word := word }

def bs : String := "\\"
def dollarBrace : List (String × Nat) := [("${", 2)]
def hashBrace : List (String × Nat) := [("#{", 2)]
def tripleAndDouble (opens : List (String × Nat)) (word : Nat := 0) (tripleEsc : Bool := true) : List ISpec :=
  [ist "\"\"\"" (im "\"\"\"" opens tripleEsc) word, ist "\"" (im "\"" opens) word]

def lSl : List Bytes := [b "//"]
def lHs : List Bytes := [b "#"]
def lDs : List Bytes := [b "--"]
def bC : List BlockSpec := [blk "/*" "*/"]
def bCN : List BlockSpec := [blk "/*" "*/" true]
def sDQ : StrSpec := str "\"" "\"" bs
def sSQ : StrSpec := str "'" "'" bs
def sDQM : StrSpec := str "\"" "\"" bs false true
def sSQM : StrSpec := str "'" "'" bs false true
def sTDQ : StrSpec := str "\"\"\"" "\"\"\"" bs false true
def sTSQ : StrSpec := str "'''" "'''" bs false true
def sQ : List StrSpec := [sDQ, sSQ]
def sQM : List StrSpec := [sDQM, sSQM]
def sTDQR : StrSpec := str "\"\"\"" "\"\"\"" "" false true
def sBQ : StrSpec := str "`" "`" bs false true
def sSQD : StrSpec := str "'" "'" "" true true
def bHtml : List BlockSpec := [blk "<!--" "-->"]

@[noinline] def mkSX (line : List Bytes) (blocks : List BlockSpec) (strs : List StrSpec) (fl : UInt32)
    (tag : UInt8) (xs : List Bytes) (ps : List (Bytes × Bytes)) (istrs : List ISpec := []) : Spec :=
  let bit (k : UInt32) : Bool := (fl &&& ((1 : UInt32) <<< k)) != 0
  { line := line, blocks := blocks, strs := strs,
    chars := if tag == 0 then xs else [], lineStrs := if tag == 1 then xs else [],
    escape := if tag == 2 then xs.headD [] else [], here := if tag == 3 then ps else [],
    cdata := if tag == 4 then ps else [], heredoc := bit 0, longBracket := bit 1, dollar := bit 2,
    url := bit 3, tabsRecipe := bit 4, lineStartOnly := bit 5, hashWord := bit 6, shebang := true,
    charLit := bit 7, charIdent := bit 8, rawStr := bit 9, cppRaw := bit 10, lineCont := bit 11,
    regex := bit 12, hsDash := bit 13, yaml := bit 14, php := bit 15, qmark := bit 16, sigils := bit 17,
    rubyDoc := bit 18, hashNoBracket := bit 19, istrs := istrs }

@[noinline] def mkSI (line : List Bytes) (blocks : List BlockSpec) (strs : List StrSpec) (fl : UInt32) (istrs : List ISpec) : Spec :=
  mkSX line blocks strs fl 9 [] [] istrs

@[noinline] def mkS (line : List Bytes) (blocks : List BlockSpec) (strs : List StrSpec) (fl : UInt32) : Spec :=
  mkSX line blocks strs fl 9 [] [] []

def lispSpec : Spec := mkSX [b ";"] [blk "#|" "|#" true] [sDQM] 0 0 [b "#\\"] []
def zshSpec : Spec := mkS lHs [] [str "$'" "'" bs false true, sDQM, str "'" "'" "" false true] 65
def bashSpec : Spec := mkSI lHs [] [str "$'" "'" bs false true, sDQM, str "'" "'" "" false true] 65 [ist "\"" (im "\"" [("$(", 2)] (ob := 40) (cb := 41))]
def pythonSpec : Spec :=
  let o := [("{", 1)]
  let l := [("{{", 0), ("}}", 0)]
  mkSI lHs [] [sTDQ, sTSQ, sDQ, sSQ] 0
    [ist "\"\"\"" (im "\"\"\"" o true l) 1, ist "'''" (im "'''" o true l) 1,
      ist "\"" (im "\"" o true l (multi := false)) 1, ist "'" (im "'" o true l (multi := false)) 1]
def rustSpec : Spec := mkS lSl bCN [sDQM] 640
def jsSpec : Spec := mkSI lSl bC sQ 4096 [ist "`" (im "`" dollarBrace)]
def nixSpec : Spec :=
  mkSI lHs bC [] 0 [ist "''" (im "''" dollarBrace false [("'''", 0), ("''$", 0), ("''\\", 1)]), ist "\"" (im "\"" dollarBrace)]
def cSpec : Spec := mkS lSl bC sQ 2048
def cssSpec : Spec := mkS [] bC sQ 0
def leanSpec : Spec := mkS lDs [blk "/-" "-/" true] [sDQM] 896

def extLangTbl : String :=
  " py:Python pyi:Python rs:Rust ts:TypeScript tsx:Tsx js:JavaScript jsx:JavaScript mjs:JavaScript cjs:JavaScript go:Go nix:Nix lua:Lua c:C h:C cpp:Cpp cc:Cpp hpp:Cpp cxx:Cpp cs:CSharp zig:Zig sh:Bash bash:Bash rb:Ruby swift:Swift kt:Kotlin java:Java scala:Scala ex:Elixir exs:Elixir hs:Haskell php:Php dart:Dart css:Css html:Html htm:Html yml:Yaml yaml:Yaml luin:Lisp clj:Lisp cljs:Lisp el:Lisp lisp:CommonLisp lsp:CommonLisp scm:CommonLisp luau:Luau toml:Toml glsl:Glsl vert:Glsl frag:Glsl comp:Glsl geom:Glsl tesc:Glsl tese:Glsl wgsl:Wgsl ps1:PowerShell psm1:PowerShell psd1:PowerShell sql:Sql zsh:Zsh fish:Fish scss:Scss xml:Xml proto:Proto mk:Makefile dockerfile:Dockerfile tf:Hcl hcl:Hcl jsonc:Jsonc lean:Lean "

def langOfExt (e : String) : Option String := Arr.lookupWord extLangTbl e

def specOf : String → Spec
  | "Lisp" => lispSpec
  | "CommonLisp" => mkSX [b ";"] [blk "#|" "|#" true] [sDQM, str "|" "|" bs false true] 0 0 [b "#\\"] []
  | "Luau" => mkS lDs [] [sDQM, sSQM, sBQ] 2
  | "Toml" => mkS lHs [] [sTDQ, str "'''" "'''" "" false true, sDQ, str "'" "'"] 0
  | "Glsl" | "Jsonc" => mkS lSl bC [sDQ] 0
  | "Wgsl" => mkS lSl bCN [sDQ] 0
  | "PowerShell" => mkSX lHs [blk "<#" "#>"] [str "\"" "\"" "`" false true, sSQD] 0 3 [] [(b "@'", b "'@"), (b "@\"", b "\"@")]
  | "Sql" => mkS lDs bC [sSQD, str "\"" "\"" "" true true] 4
  | "Zsh" => zshSpec
  | "Fish" => mkS lHs [] sQM 65
  | "Scss" => mkS lSl bC sQM 8
  | "Xml" => mkSX [] bHtml [] 0 4 [] [(b "<![CDATA[", b "]]>")]
  | "Proto" => mkS lSl bC sQ 0
  | "Makefile" => mkSX lHs [] sQ 16 2 [b bs] []
  | "Dockerfile" => mkS lHs [] [] 32
  | "Hcl" => mkS [b "#", b "//"] bC [sDQ] 1
  | "Zig" => mkSX lSl [] sQM 0 1 [b "\\\\"] []
  | "Python" => pythonSpec
  | "Rust" => rustSpec
  | "TypeScript" | "Tsx" | "JavaScript" => jsSpec
  | "Go" => mkS lSl bC [str "`" "`" "" false true, sDQ, sSQ] 0
  | "Nix" => nixSpec
  | "Lua" => mkS lDs [] sQ 2
  | "C" => cSpec
  | "Cpp" => mkS lSl bC sQ 3072
  | "CSharp" =>
    let o := [("{", 1)]
    let l := [("{{", 0), ("}}", 0)]
    mkSI lSl bC [sTDQR, str "$@\"" "\"" "" true true, str "@$\"" "\"" "" true true,
        str "@\"" "\"" "" true true, str "$\"" "\"" bs, sDQ, sSQ] 0
      [ist "$@\"" (im "\"" o false (("\"\"", 0) :: l)), ist "@$\"" (im "\"" o false (("\"\"", 0) :: l)), ist "$\"" (im "\"" o true l)]
  | "Bash" => bashSpec
  | "Ruby" => mkSI lHs [] [sDQM, sSQM, sBQ] 262144 [ist "\"" (im "\"" hashBrace), ist "`" (im "`" hashBrace)]
  | "Swift" => mkSI lSl bCN [str "#\"\"\"" "\"\"\"#" "" false true, str "#\"" "\"#" "" false true, sTDQ, sDQ] 0
      [ist "\"\"\"" (im "\"\"\"" [("\\(", 2)] (ob := 40) (cb := 41)), ist "\"" (im "\"" [("\\(", 2)] (ob := 40) (cb := 41))]
  | "Kotlin" => mkSI lSl bCN [sTDQR, sDQ, sSQ] 0 (tripleAndDouble dollarBrace 0 false)
  | "Java" => mkS lSl bC [sTDQ, sDQ, sSQ] 0
  | "Scala" => mkSI lSl bCN [sTDQR, sDQ] 128 (tripleAndDouble dollarBrace 2 false)
  | "Elixir" => mkSI lHs [] [sTDQ, sTSQ, sDQM, sSQM] 196608 (tripleAndDouble hashBrace)
  | "Haskell" => mkS lDs [blk "{-" "-}" true] [str "{-#" "#-}" "" false true, sDQ] 8576
  | "Php" => mkSI [b "//", b "#"] bC [sSQM, sDQM] 557056 [ist "\"" (im "\"" [("{$", 1), ("${", 2)])]
  | "Dart" => mkSI lSl bCN [sTDQ, sTSQ, sDQ, sSQ] 0
      [ist "\"\"\"" (im "\"\"\"" dollarBrace) 3, ist "'''" (im "'''" dollarBrace) 3, ist "\"" (im "\"" dollarBrace) 3, ist "'" (im "'" dollarBrace) 3]
  | "Css" => cssSpec
  | "Html" => mkSX [] bHtml [] 0 4 [] [(b "<script", b "</script"), (b "<style", b "</style")]
  | "Yaml" => mkS lHs [] [sSQD, sDQM] 16384
  | "Lean" => leanSpec
  | _ => {}

def lowerStr (s : String) : String := String.ofList (s.toList.map Char.toLower)

def baseName (p : String) : String := String.ofList ((p.toList.reverse.takeWhile (· != '/')).reverse)

def extOf (rel : String) : String :=
  let base := (baseName rel).toList
  if base.contains '.' then lowerStr (String.ofList ((base.reverse.takeWhile (· != '.')).reverse)) else ""

def stemOf (rel : String) : String :=
  let base := (baseName rel).toList
  if base.contains '.' then String.ofList ((base.reverse.dropWhile (· != '.')).drop 1).reverse else String.ofList base

def langOf (rel : String) : Option String :=
  match lowerStr (baseName rel) with
  | "makefile" => some "Makefile"
  | "dockerfile" => some "Dockerfile"
  | _ => langOfExt (extOf rel)

def skipDirs : String :=
  " .git node_modules target dist build result .direnv vendor ref corpus third_party uv-cache .venv venv .cache .dioxus engine-reference subprojects "


def splitOn (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: xs, acc => if x == c then String.ofList acc.reverse :: go xs [] else go xs (x :: acc)
  go s.toList []

def inSkip (rel : String) : Bool := (splitOn '/' rel).any (Arr.inWords skipDirs ·)

def startsWithL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, x :: xs => a == x && startsWithL as xs

def baseChars (p : List Char) : List Char := (p.reverse.takeWhile (· != '/')).reverse

def isAllowedMarkdown (path : List Char) : Bool :=
  let base := baseChars path
  (startsWithL "README".toList base && (base.length == 6 || (base.drop 6).head? == some (Char.ofNat 46)))
    || base == "AGENTS.md".toList

def isLegalMarkdown (path : List Char) : Bool :=
  let base := baseChars path
  ["LICENSE", "LICENCE", "NOTICE", "PROVENANCE", "THIRD_PARTY"].any (fun p => startsWithL p.toList base)

def mdPolicy (rel : String) : String :=
  if isAllowedMarkdown rel.toList then "keep" else if isLegalMarkdown rel.toList then "legal" else "drop"

def isMd (rel : String) : Bool :=
  let cs := (lowerStr rel).toList.reverse
  cs.take 3 == ['d', 'm', '.'] || cs.take 4 == ['x', 'd', 'm', '.']

end Cleanker.Policy
