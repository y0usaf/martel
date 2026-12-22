def cases : List (String × String) :=
  [ ("external to file", "cat in.bin > out"),
    ("external pipe", "cat in.bin | cat > out"),
    ("function to file", "f() { cat in.bin; }; f > out"),
    ("function to pipe", "f() { cat in.bin; }; f | cat > out"),
    ("function with timeout", "g() { timeout 2 \"$@\"; }; g cat in.bin > out"),
    ("group to file", "{ cat in.bin; } > out"),
    ("subshell to file", "( cat in.bin ) > out"),
    ("loop to file", "for i in 1; do cat in.bin; done > out"),
    ("function stdin from file", "f() { cat; }; f < in.bin > out"),
    ("function stdin from pipe", "f() { cat; }; cat in.bin | f > out"),
    ("printf to file", "printf '\\377\\376\\000\\200abc\\n' > out"),
    ("printf to pipe", "printf '\\377\\376\\000\\200abc\\n' | cat > out"),
    ("command substitution", "x=$(cat nonul.bin); printf '%s\\n' \"$x\""),
    ("read builtin", "IFS= read -r x < nonul.bin; printf '%s\\n' \"$x\""),
    ("builtin cat", "cat nonul.bin"),
    ("builtin cat nul", "cat in.bin"),
    ("builtin head and tail", "head -n 1 in.bin; tail -n 1 in.bin; wc -c in.bin; grep -c abc nonul.bin"),
    ("nul dropped by substitution", "x=$(cat in.bin); printf '%s' \"$x\"; echo ${#x}"),
    ("invalid variable", "x=$(cat nonul.bin); y=$x$x; echo \"$y\"; echo ${#y}"),
    ("invalid argument", "x=$(cat nonul.bin); printf '%s|' \"$x\" a; sh -c 'printf %s \"$1\"' _ \"$x\""),
    ("invalid environment", "export X=$(cat nonul.bin); sh -c 'printf %s \"$X\"'"),
    ("ansi-c quote", "x=$'\\xff\\376z'; echo \"$x\" ${#x}; printf %s \"$x\""),
    ("heredoc", "x=$(cat nonul.bin); cat <<E\n$x\nE\n"),
    ("here-string", "x=$(cat nonul.bin); cat <<< \"$x\"; read -r y <<< \"$x\"; echo \"$y\""),
    ("mapfile", "mapfile -t a < nonul.bin; printf '%s\\n' \"${a[@]}\"; echo ${#a[@]}"),
    ("pipe input despite file operand", "echo x > 1; printf 'y\\n' | head -n 1; printf 'y\\n' | tail -n 1; printf 'lines\\n' | grep lines; printf 'z\\n' | grep three"),
    ("mapfile nul", "printf 'a\\000b\\nc\\n' | { mapfile -t m; printf '%s|' \"${m[@]}\"; }"),
    ("mapfile count", "printf 'a\\nb\\nc\\n' | { mapfile -t -n 1 a; echo \"${a[0]}\"; cat; }"),
    ("read -n", "printf '\\377\\376abc' | { read -r -n 2 x; echo \"$x\" ${#x}; cat; }"),
    ("read -N", "printf 'ab\\ncd' | { read -r -N 4 x; echo \"$x\"; cat; }"),
    ("read -d", "printf 'a\\377:b:c' | { read -r -d : x; echo \"$x\"; cat; }"),
    ("read -d nul", "printf 'a\\000b\\000' | while read -r -d '' x; do echo \"<$x>\"; done"),
    ("read continuation", "printf 'a\\\\\\nb c\\n' | { read x y; echo \"$x+$y\"; }"),
    ("read without newline", "printf 'abc' | { read -r x; echo \"$? $x\"; }"),
    ("read array", "read -r -a a <<< 'p q r'; echo ${a[2]} ${#a[@]}"),
    ("read leaves rest", "printf '1\\n2\\n3\\n' | { read -r a; echo \"first $a\"; cat; }"),
    ("read leaves rest of file", "{ read -r a; echo \"first $a\"; cat; } < three"),
    ("while read file", "while read -r a; do echo \"$a\"; done < lines"),
    ("while read fd", "while read -r a <&3; do echo \"$a\"; done 3< lines"),
    ("while read -u", "while read -r -u 3 a; do echo \"$a\"; done 3< lines"),
    ("while read pipe", "printf 'a\\nb\\n' | while read -r a; do echo \"$a\"; done"),
    ("while read heredoc", "while read -r a; do echo \"$a\"; done <<E\na\nb\nE\n"),
    ("while read procsub", "n=0; while read -r a; do n=$((n+1)); echo \"$a\"; done < <(printf 'a\\nb\\n'); echo $n"),
    ("exec 3<", "exec 3< lines; read -r a <&3; read -r b <&3; echo $a$b; read -r c <&3; echo $?; exec 3<&-; read -r d <&3; echo $?"),
    ("exec > file", "exec 4>&1; exec > out; echo in; exec >&4; echo back; cat out"),
    ("nested loops", "while read -r a <&3; do while read -r b <&4; do echo $a$b; done 4< lines; done 3< three"),
    ("body eats stdin", "while read -r a; do echo \"got $a\"; cat; done < three"),
    ("body external head", "while read -r a; do echo \"got $a\"; head -n 1; done < three"),
    ("function shares stdin", "f() { read -r x; echo \"f:$x\"; }; { f; f; cat; } < three"),
    ("loop redirect for", "for i in 1 2; do read -r x; echo $i$x; done < three"),
    ("if and case share stdin", "{ if read -r a; then echo $a; fi; case z in z) read -r b; echo $b;; esac; (read -r c; echo $c); } < three"),
    ("subshell shares offset", "{ (read -r a; echo s$a); read -r b; echo p$b; } < three"),
    ("substitution reads stdin", "{ x=$(head -n 1); echo \"x=$x\"; cat; } < three"),
    ("redirect only substitution", "x=$(< lines); echo \"$x\""),
    ("yes head", "yes | head -1"),
    ("function producer", "f() { yes; }; f | head -1; echo ${PIPESTATUS[*]}"),
    ("builtin producer", "f() { while :; do echo y; done; }; f | head -2"),
    ("group producer", "{ echo a; yes; } | head -n 2"),
    ("loop consumer pipeline", "yes | while read -r a; do echo $a; break; done"),
    ("pipeline status", "set -o pipefail; false | true; echo $?; ! true | false; echo $?"),
    ("pipeline isolates state", "x=1; echo 2 | read x; echo $x"),
    ("subshell isolates fds", "(exec > out; echo a); echo b"),
    ("stderr bytes", "x=$(cat nonul.bin); echo \"$x\" >&2"),
    ("stderr merged", "f() { echo \"$(cat nonul.bin)\" >&2; echo o; }; f 2>&1"),
    ("redirect order", "f() { echo o; echo e >&2; }; f 2>&1 >out; echo; f >out 2>&1; cat out"),
    ("closed stdout", "echo gone >&-; echo here"),
    ("tee", "cat in.bin | tee out2 > out; cat out2"),
    ("tee through function", "f() { tee out2; }; f < in.bin | cat > out; cat out2"),
    ("process substitution in", "cat <(cat in.bin) > out"),
    ("process substitution out", "printf 'p\\n' > >(cat > out); sleep 0.3"),
    ("multibyte text", "x='héllo→'; echo ${#x} ${x:1:2}; printf '%s\\n' \"$x\" > out; read -r y < out; echo \"$y\" ${#y}"),
    ("multibyte substitution", "x=$(printf 'h\\303\\251'); echo ${#x} \"$x\""),
    ("private use codepoint", "x=$(printf '\\364\\217\\274\\200'); printf '%s' \"$x\""),
    ("expansion precedes redirect", "x=$(cat) < lines; echo \"[$x]\""),
    ("read with prefix IFS", "IFS=: read -r a b <<< x:y:z; echo \"$a|$b\""),
    ("read array with IFS", "IFS=: read -r -a p <<< a:b::c; echo ${#p[@]} \"${p[3]}\""),
    ("large substitution", "x=$(head -c 300000 /dev/zero | tr '\\0' y); echo ${#x}"),
    ("many redirects", "i=0; while [ $i -lt 1500 ]; do echo $i > out; read -r v < out; cat <<< $v >/dev/null; x=$(echo $v); i=$((i+1)); done; echo $x"),
    ("many pipelines", "i=0; while [ $i -lt 200 ]; do echo a | read -r x; i=$((i+1)); done; echo $i"),
    ("large round trip", "head -c 100000000 /dev/urandom > big; f() { cat; }; { f; } < big | ( cat ) > out; sha256sum < big > a; sha256sum < out > b; diff a b && echo same; rm big out") ]

def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile (dir / "in.bin") (ByteArray.mk #[0xFF, 0xFE, 0, 0x80, 97, 98, 99, 10])
  IO.FS.writeBinFile (dir / "nonul.bin") (ByteArray.mk #[0xFF, 0xFE, 0x80, 97, 98, 99, 10])
  IO.FS.writeFile (dir / "lines") "a\nb\n"
  IO.FS.writeFile (dir / "three") "1\n2\n3\n"

def runner : String :=
  "cd \"$1\" && { timeout -k 1 15 env --default-signal=PIPE LC_ALL=C.UTF-8 \"$2\" -c \"$3\" 2>err </dev/null; echo $? >rc; } | head -c 4000000 >stdout"

def observe (base : System.FilePath) (shell script : String) : IO (ByteArray × String × ByteArray) := do
  let dir := base / "w"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  fixtures dir
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", runner, "_", dir.toString, shell, script] }
  let _ ← child.wait
  let out ← IO.FS.readBinFile (dir / "stdout")
  let rc ← IO.FS.readFile (dir / "rc")
  let file ← if ← (dir / "out").pathExists then IO.FS.readBinFile (dir / "out") else pure ByteArray.empty
  pure (out, rc.trimAscii.toString, file)

def peakRss (shell : String) (base : System.FilePath) : IO Nat := do
  let script := "head -c 100000000 /dev/zero | tr '\\0' 'x' > big; f() { cat; }; f < big | cat > out; { cat big; } > out; grep VmHWM /proc/$$/status; rm big out"
  let (out, _, _) ← observe base shell script
  let text := (String.fromUTF8? out).getD ""
  match ((text.splitOn ":").getD 1 "").trimAscii.toString.splitOn " " with
  | n :: _ => pure (n.toNat?.getD 1000000000)
  | [] => pure 1000000000

def jsonCheck (shell : String) (base : System.FilePath) : IO Bool := do
  let script := "printf '%s\\n' '{\"code\":\"printf \\\"a\\\\377b\\\"; echo e >&2\"}' | \"$2\" --repl --json"
  let child ← IO.Process.spawn {
    cmd := "sh", args := #["-c", script, "_", base.toString, shell], stdout := .piped }
  let out ← child.stdout.readBinToEnd
  let _ ← child.wait
  match String.fromUTF8? out with
  | some text => pure ((text.splitOn "\"stdout\":\"a\uFFFDb\"").length == 2 && (text.splitOn "\"stderr\":\"e\\n\"").length == 2)
  | none => pure false

def loopCases : List (String × String) :=
  [ ("while past the old round limit", "i=0; while [ $i -lt 150000 ]; do i=$((i+1)); done; echo \"rc=$? i=$i\""),
    ("until past the old round limit", "i=0; until [ $i -ge 150000 ]; do i=$((i+1)); done; echo \"rc=$? i=$i\""),
    ("for past the old round limit", "for ((i=0;i<150000;i++)); do :; done; echo \"rc=$? i=$i\""),
    ("nested loops past the old round limit", "n=0; for ((i=0;i<3;i++)); do for ((j=0;j<110000;j++)); do n=$((n+1)); done; done; echo $n $i $j"),
    ("while read past the old round limit", "n=0; seq 1 120000 | { while read -r l; do n=$((n+1)); done; echo $n $l; }"),
    ("continue past the old round limit", "i=0; while :; do i=$((i+1)); [ $i -lt 120000 ] && continue; break; done; echo $i"),
    ("timeout stops an endless while", "timeout 1 /proc/$$/exe -c 'while :; do :; done'; echo $?"),
    ("timeout stops an endless for", "timeout 1 /proc/$$/exe -c 'for ((;;)); do :; done'; echo $?"),
    ("sequence past the old brace limit", "echo {1..5000} | wc -w; echo {1..3}{1..500} | wc -w"),
    ("recursion past the old depth", "f() { if [ $1 -gt 0 ]; then f $(($1-1)); else echo bottom; fi; }; f 2000; echo $?") ]

def arithCases : List (String × String) :=
  [ ("remainder of negatives", "echo $((-7%3)) $((-9%4)) $((7%-3)) $((-7%-3)) $((-6%3))"),
    ("division truncates", "echo $((-7/3)) $((-7/2)) $((7/-2)) $((-7/-2))"),
    ("literals wrap", "echo $((18446744073709551615)) $((9223372036854775808)) $((99999999999999999999999)) $((0xffffffffffffffffff))"),
    ("sums and products wrap", "echo $((9223372036854775807+1)) $((-9223372036854775807-2)) $((3037000500*3037000500)) $((-9223372036854775807-1))"),
    ("shift counts wrap", "echo $((1<<64)) $((1<<63)) $((1<<65)) $((-1>>70)) $((1<<-1))"),
    ("unary binds before power", "echo $((-5**2)) $((-2**3)) $((!2**2)) $((2**3**2)) $((3**50)) $((2**64))"),
    ("minimum divided by minus one", "x=-9223372036854775808; echo $((x/-1)) $((x%-1)) $((-x))"),
    ("division by zero fails", "((1/0)); echo $?; ((1%0)); echo $?; let 'x=1/0'; echo $?; echo $((0&&1/0)) $((1||1/0))"),
    ("assignment operators wrap", "x=9223372036854775807; ((x++)); echo $x; ((x/=-1)); echo $x; x=-7; ((x%=4)); echo $x; ((x<<=65)); echo $x; ((x>>=1)); echo $x"),
    ("let", "let 'x=-7/2' 'y=x*2'; echo $x $y $?; let 0; echo $?; let x+=9223372036854775807; echo $x"),
    ("for header arithmetic", "for ((i=-7;i/3<0;i++)); do echo $i $((i%3)); done; for ((i=1;i!=0;i<<=16)); do echo $i; done"),
    ("array subscripts", "a=(1 2 3 4); echo ${a[-7/2]} ${a[-7%3]} ${a[1<<64]}; a[-9%4]=z; echo ${a[*]}; ((a[-7/3]+=5)); echo ${a[*]}"),
    ("substring arithmetic", "x=abcdefgh; echo ${x: -7/2} ${x: -7%3} ${x:1<<64:-7/2} ${x:7/2:-7%3}"),
    ("integer variables", "declare -i n; n=-7/2; echo $n; n=-7%3; echo $n; n=9223372036854775807+1; echo $n"),
    ("test rejects integers out of range", "[ 9223372036854775807 -gt 1 ]; echo $?; [ 9223372036854775808 -gt 1 ]; echo $?; [ x -eq 1 ]; echo $?; test -5 -lt 3; echo $?"),
    ("wait without arguments", "(exit 14) & wait; echo $?"),
    ("wait -n", "(exit 14) & wait -n; echo $?; wait -n; echo $?") ]

def loopText : String :=
  "i=0; while [ $i -lt 1000000 ]; do i=$((i+1)); done; echo \"while rc=$? i=$i\"\n\
i=0; while [ $i -lt 150000 ]; do i=$((i+1)); done; echo \"while rc=$? i=$i\"\n\
for ((j=0;j<150000;j++)); do :; done; echo \"for rc=$? j=$j\"\n"

def deepText : String := "k=5; f() { f; }; f\necho \"k=$k rc=$?\"\n"

def loopWant : List String := ["while rc=0 i=1000000", "while rc=0 i=150000", "for rc=0 j=150000"]

def deepWant : List String := ["maximum nesting depth exceeded", "k=5 rc=1"]

def onTerminal (env input : String) : String :=
  "{ sleep 1; cat " ++ input ++ "; echo exit; sleep 1; } | " ++ env ++ " script -qec '\"$LEASH\" -i' /dev/null"

def sessionModes : List (String × String × List String) :=
  [ ("loops with -c", "\"$2\" -c '. ./loops' </dev/null", loopWant),
    ("loops with --repl", "\"$2\" --repl <loops", loopWant),
    ("loops on a terminal", onTerminal "env -u NO_COLOR" "loops", loopWant),
    ("loops on a terminal without color", onTerminal "NO_COLOR=1" "loops", loopWant),
    ("endless recursion with -c", "\"$2\" -c 'f() { f; }; f || echo k=5; echo no'; [ $? = 1 ] && echo 'k=5 rc=1'", deepWant),
    ("endless recursion in a substitution", "\"$2\" -c 'f() { f; }; echo no >bad$(f)'; [ $? = 1 ] && [ ! -e bad ] && echo 'k=5 rc=1'", deepWant),
    ("endless recursion on a terminal", onTerminal "env -u NO_COLOR" "deep", deepWant),
    ("endless recursion on a terminal without color", onTerminal "NO_COLOR=1" "deep", deepWant) ]

def sessionCheck (shell : String) (base : System.FilePath) (run : String) (want : List String) : IO Bool := do
  let dir := base / "s"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "loops") loopText
  IO.FS.writeFile (dir / "deep") deepText
  let script := "cd \"$1\" && export HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && { " ++ run ++ "; } >log 2>&1"
  let child ← IO.Process.spawn {
    cmd := "timeout", args := #["-k", "1", "120", "sh", "-c", script, "_", dir.toString, shell] }
  let _ ← child.wait
  let log := (String.fromUTF8? (← IO.FS.readBinFile (dir / "log"))).getD ""
  pure (want.all (fun w => (log.splitOn w).length == 2))

def orphans : String :=
  "for i in 1 2 3 4 5 6 7 8 9 10; do setsid sh -c 'sleep 0.2 & exit 0'; done\n\
sh -c 'i=0; while [ $i -lt 200 ]; do (true &); i=$((i+1)); done; sleep 1; ps --ppid $1 -o stat= | grep -c Z >>count' _ $$\n\
sleep 1\n\
ps --ppid $$ -o stat= | grep -c Z >>count\n"

def reapModes : List (String × String × Nat) :=
  [ ("-c", "\"$2\" -c '. ./orphans' </dev/null", 1),
    ("--repl", "cat orphans orphans | \"$2\" --repl", 2),
    ("-c on a terminal", "script -qec '\"$LEASH\" -c \". ./orphans\"' /dev/null </dev/null", 1),
    ("interactive", "{ sleep 1; cat orphans orphans; echo exit; sleep 8; } | script -qec '\"$LEASH\" -i' /dev/null", 2) ]

def reapCheck (shell : String) (base : System.FilePath) (run : String) (rounds : Nat) : IO Bool := do
  let dir := base / "r"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "orphans") orphans
  let script := "cd \"$1\" && export HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && { " ++ run ++ "; } >log 2>&1"
  let child ← IO.Process.spawn {
    cmd := "timeout", args := #["-k", "1", "60", "sh", "-c", script, "_", dir.toString, shell] }
  let _ ← child.wait
  let count ← if ← (dir / "count").pathExists then IO.FS.readFile (dir / "count") else pure ""
  let lines := (count.splitOn "\n").filter (!·.isEmpty)
  pure (lines.length == 2 * rounds && lines.all (· == "0"))

def allCases : List (String × String) := cases ++ loopCases ++ arithCases

def main (args : List String) : IO UInt32 := do
  let some leash := args.head? | do
    IO.eprintln "usage: Parity.lean <leash> [bash]"
    return 2
  let leash := (← IO.FS.realPath leash).toString
  let bash := args.getD 1 "bash"
  let base : System.FilePath := s!"/tmp/leash-parity-{← IO.monoNanosNow}"
  IO.FS.createDirAll base
  let mut failed := 0
  try
    for (name, script) in allCases do
      let want ← observe base bash script
      let got ← observe base leash script
      if want.1.data != got.1.data || want.2.1 != got.2.1 || want.2.2.data != got.2.2.data then
        failed := failed + 1
        let short := fun (r : ByteArray × String × ByteArray) =>
          s!"rc={r.2.1} stdout={(r.1.extract 0 80).toList} out={(r.2.2.extract 0 40).toList}"
        IO.println s!"FAIL {name}\n  bash  {short want}\n  leash {short got}"
    let peak ← peakRss leash base
    if peak > 60000 then
      failed := failed + 1
      IO.println s!"FAIL bounded memory: peak RSS {peak} kB"
    if !(← jsonCheck leash base) then
      failed := failed + 1
      IO.println "FAIL repl json with invalid bytes"
    for (name, run, rounds) in reapModes do
      if !(← reapCheck leash base run rounds) then
        failed := failed + 1
        IO.println s!"FAIL orphans reaped: {name}"
    for (name, run, want) in sessionModes do
      if !(← sessionCheck leash base run want) then
        failed := failed + 1
        IO.println s!"FAIL {name}"
  finally
    IO.FS.removeDirAll base
  let total := allCases.length + 2 + reapModes.length + sessionModes.length
  IO.println s!"parity: {total - failed}/{total} passed"
  pure (if failed == 0 then 0 else 1)
