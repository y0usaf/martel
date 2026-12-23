namespace Leash.ShellAst

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'
def isSpecialParamChar (c : Char) : Bool :=
  c == '?' || c == '$' || c == '!' || c == '#' || c == '@' || c == '*' || c == '-' || c.isDigit

inductive WordPart where
  | lit (s : String)
  | sgl (s : String)
  | var (name : String)
  | lastExit

abbrev Word := List WordPart

inductive RedirKind where
  | outTrunc
  | outAppend
  | inp
  | errToOut

structure Redir where
  kind : RedirKind
  target : Word

structure SimpleCmd where
  assigns : List (String × Word)
  argv : List Word
  redirs : List Redir

abbrev Pipeline := List SimpleCmd

inductive ListOp where
  | seq
  | andOp
  | orOp

abbrev ShellList := List (ListOp × Pipeline)

structure ParseErr where
  col : Nat
  msg : String

inductive SPart where
  | lit (s : String)
  | sq (s : String)
  | dq (ps : List SPart)
  | param (name : String) (op : String) (arg : List SPart)
  | arrElem (name : String) (idx : List SPart) (op : String) (arg : List SPart)
  | arrLen (name : String) (idx : List SPart)
  | arrKeys (name idx : String)
  | each (target : SPart) (op : String) (arg rep : List SPart)
  | substr (name : String) (spec : List SPart)
  | cmdSub (src : String)
  | procSubIn (src : String)
  | procSubOut (src : String)
  | arith (ps : List SPart)
  | tilde (user : String)
  | keyed (idx : List SPart) (val : List SPart) (append : Bool := false)
  | through (p : SPart)
  deriving Inhabited

abbrev SWord := List SPart

inductive SRedirOp where
  | outT
  | outForce
  | outA
  | inp
  | dupOut (n : Nat)
  | dupIn (n : Nat)
  | dup (out move : Bool)
  | closeFd
  | heredoc (id : Nat) (body : String) (expand : Bool)
  | herestr
  | bothT
  | bothA
  | inout

structure SRedir where
  fd : Nat
  op : SRedirOp
  target : SWord
  into : Option SPart := none

inductive CondExpr where
  | and (l r : CondExpr)
  | or (l r : CondExpr)
  | not (e : CondExpr)
  | group (e : CondExpr)
  | unary (op : String) (w : SWord)
  | binary (op : String) (l r : SWord)
  | word (w : SWord)

inductive SCmd where
  | simple (assigns : List (String × SWord)) (args : List SWord) (redirs : List SRedir)
  | pipe (neg : Bool) (cmds : List SCmd)
  | andOr (first : SCmd) (rest : List (Bool × SCmd))
  | seq (cmds : List SCmd)
  | bg (c : SCmd) (src : String := "")
  | subshell (body : SCmd)
  | group (body : SCmd)
  | timed (posix : Bool) (body : SCmd)
  | ifC (branches : List (SCmd × SCmd)) (els : Option SCmd)
  | forC (var : String) (words : Option (List SWord)) (body : SCmd)
  | forArith (init cond step : List SPart) (body : SCmd)
  | whileC (isUntil : Bool) (cond body : SCmd)
  | caseC (w : SWord) (arms : List (List SWord × SCmd))
  | arithC (ps : List SPart)
  | condC (e : CondExpr)
  | arrAssign (name : String) (append : Bool) (elems : List SWord)
  | arrElemAssign (name : String) (idx : List SPart) (val : SWord) (append : Bool := false)
  | declArr (cmd : String) (flags : List String) (items : List (String × Bool × Option (List SWord)))
  | funDef (name : String) (src : String)
  | redir (c : SCmd) (rs : List SRedir)
  | at (line : Nat) (text : String) (c : SCmd)

structure SynErr where
  pos : Nat
  msg : String
  incomplete : Bool

end Leash.ShellAst
