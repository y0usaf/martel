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
    ("large round trip", "head -c 100000000 /dev/urandom > big; f() { cat; }; { f; } < big | ( cat ) > out; sha256sum < big > a; sha256sum < out > b; diff a b && echo same; rm big out"),
    ("deleted directory commands", "mkdir d; cd d; rm -r ../d; env echo hi; echo p | cat; (env echo s); x=$(env echo c); echo $x; ls"),
    ("deleted directory writes", "r=$PWD; mkdir d; cd d; rm -r ../d; env echo r > f; echo $?; echo a >> f; echo $?; touch g; echo $?; ls \"$r\""),
    ("deleted directory exit status", "mkdir d; cd d; rm -r ../d; sh -c 'exit 255'; echo $?; nosuchcmd; echo $?"),
    ("deleted directory left by parent", "mkdir -p a/b; cd a/b; rm -r ../../a; cd ..; echo $?; cd ..; echo $?; touch t; ls; echo x > out"),
    ("deleted directory subshells", "mkdir d e; cd d; rm -r ../d; (cd ../e; touch in); x=$(cd ../e; touch sub); cat <(cd ../e; ls); touch here; echo $?; cd ../e; ls; ls .."),
    ("deleted directory at startup", "s=$(readlink /proc/$$/exe); mkdir d; cd d; rm -r ../d; \"$s\" -c 'env echo hi; touch t; echo $?; cd ..; ls'"),
    ("recreated directory", "mkdir d; cd d; rm -r ../d; mkdir ../d; echo x > ../d/old; echo y > f; echo $?; touch g; echo $?; ls; cat old; echo *; cd ..; ls d"),
    ("renamed parent directory", "mkdir -p a/b; cd a/b; mv ../../a ../../z; touch t; echo x > f; (cd ..; ls); env pwd | sed 's|.*/z|z|'; touch g & wait; ls; cd ..; pwd | sed 's|.*/z|z|'; echo k > k; ls"),
    ("input that is also the output", "printf 'a1\\n' > a; printf 'x1\\n' > b; cat b >> b; echo $?; grep x b >> b; echo $?; { cat a b; } > b; echo $?; head -n 5 a b >> b; echo $?; head -n 5 < a >> a; echo $?; cat a b"),
    ("redirect into missing directory", "echo x > nodir/f; echo $?; env echo x >> nodir/a/f; echo $?; { echo y; } > nodir/f; echo $?; echo z > nodir/../f; echo $?; ls") ]

def jobCases : List (String × String) :=
  [ ("job sees variable", "T=ran; echo $T > out & sleep 0.3"),
    ("job redirect target", "T=$PWD; /bin/echo ran > $T/out & sleep 0.3"),
    ("job subshell target", "T=$PWD; ( echo ran > $T/out ) & sleep 0.3"),
    ("job state", "a=(1 'x y'); declare -A m=([k]=v); f() { echo \"$1:${a[1]}:${m[k]}\"; return 4; }; set -- p q; (exit 7); echo $? & wait; f z & wait $!; echo $?; { echo $# $2; shift; echo $1; } & wait; echo $1"),
    ("job options", "set -fu; set -o pipefail; umask 077; cd /; { echo * $-; umask; pwd; } | tr -d 'cshBim' & wait $!; (false | true) & wait $!; echo $?"),
    ("job isolates state", "v=1; f() { echo a; }; { v=2; f() { echo b; }; cd /; echo $v; f; } & wait; echo $v; f; (v=3; echo $v) & wait; echo $v"),
    ("job output order", "echo a; { echo b; echo e >&2; } 2>&1 & wait; echo c; { echo d; echo f; } > out & wait"),
    ("job error", "nosuchcmd & wait $!; echo $?; echo x > /nonexistent/x & wait $!; echo $?"),
    ("job error text", "{ nosuchcmd & wait; } 2>&1 | grep -c nosuchcmd; { x=`fi` & wait; } 2>&1 | grep -c syntax"),
    ("job stdin", "cat & wait; { cat & wait; } < lines; cat < three & wait; echo p | { cat & wait; }"),
    ("job here document", "v=1; cat <<E & wait\nh$v\nE"),
    ("job wait status", "(sleep 0.1; exit 5) & a=$!; (exit 6) & wait $a; echo $?; wait %2; echo $?; wait $a; echo $?; wait 99999999; echo $?"),
    ("job pipeline", "sleep 0.1 | (exit 3) & wait $!; echo $?; (exit 3) | true & wait $!; echo $?; set -o pipefail; (exit 3) | true & wait $!; echo $?"),
    ("job list", "sleep 5 & sleep 6 & jobs; kill %1; sleep 0.1; jobs; jobs; kill %2; wait %2; echo $?; jobs; sleep 5 & jobs; kill %%"),
    ("job kill", "sleep 5 & kill $!; wait $!; echo $?; kill -0 $!; echo $?; sleep 5 & kill -9 %%; wait %%; echo $?; sleep 0.05 & sleep 0.2; kill %%; echo $?"),
    ("job pid is the command", "sh -c 'echo $$ > out; sleep 0.2' & sleep 0.1; [ $(cat out) = $! ]; echo $?; rm out"),
    ("job exit trap", "(trap 'echo bye' EXIT; echo a; exit 4) & wait $!; echo $?; (trap 'echo bye' EXIT; sleep 2) & sleep 0.1; kill $!; wait $!; echo $?"),
    ("job signal trap", "(trap 'echo got; exit 3' TERM; while :; do sleep 0.02; done) & sleep 0.1; kill $!; wait $!; echo $?"),
    ("signal trap", "trap 'echo got' USR1; kill -USR1 $$; echo a; trap '' TERM; kill $$; echo b"),
    ("subshell exit trap status", "(trap 'true' EXIT; exit 4); echo $?; (trap 'true' EXIT; false); echo $?"),
    ("subshell local", "f() { local v=1; (local v=2; echo $v); x=$(local v=3; echo $v); echo $v $x; }; f"),
    ("subshell jobs", "sleep 0.2 & (jobs; wait; echo $?; wait $!; echo $?); x=$(jobs); echo \"$x\"; jobs | cat; wait"),
    ("substitution waits for job", "x=$( (sleep 0.2; echo late) & echo now); echo \"$x\"; x=$(sleep 5 > /dev/null & echo $!); kill $x; echo $?"),
    ("process substitution state", "v=1; a=(x y); cat <(echo $v ${a[1]}); echo in | tee >(sed \"s/^/$v${a[1]}/\" > out) > /dev/null; sleep 0.2"),
    ("job loop", "for i in 1 2 3; do (sleep 0.0$i; echo $i$i) & done; wait; echo done") ]

def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile (dir / "in.bin") (ByteArray.mk #[0xFF, 0xFE, 0, 0x80, 97, 98, 99, 10])
  IO.FS.writeBinFile (dir / "nonul.bin") (ByteArray.mk #[0xFF, 0xFE, 0x80, 97, 98, 99, 10])
  IO.FS.writeFile (dir / "lines") "a\nb\n"
  IO.FS.writeFile (dir / "three") "1\n2\n3\n"

def runner : String :=
  "cd \"$1\" && { timeout -k 1 30 env --default-signal=INT,QUIT,PIPE LC_ALL=C.UTF-8 \"$2\" -c \"$3\" 2>err </dev/null; echo $? >rc; } | head -c 4000000 >stdout"

def wipe (dir : System.FilePath) : IO Unit := do
  let _ ← IO.Process.run { cmd := "rm", args := #["-rf", dir.toString] }

def observe (base : System.FilePath) (shell script : String) : IO (ByteArray × String × ByteArray) := do
  let dir := base / "w"
  if ← dir.pathExists then wipe dir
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
    ("same precedence groups from the left", "echo $((10-3-2)) $((10-3+2)) $((100/7/2)) $((100/7*2)) $((100%7*3)) $((2-3*4%5))"),
    ("assignment operators divide", "x=-9223372036854775808; ((x%=-1)); echo $? $x; x=-7; ((x/=2)); echo $x; ((x-=10-3-2)); echo $x; ((x*=1<<62)); echo $x; ((x/=0)); echo $? $x; echo $((0&&(x/=0))) $x"),
    ("let", "let 'x=-7/2' 'y=x*2'; echo $x $y $?; let 0; echo $?; let x+=9223372036854775807; echo $x"),
    ("for header arithmetic", "for ((i=-7;i/3<0;i++)); do echo $i $((i%3)); done; for ((i=1;i!=0;i<<=16)); do echo $i; done"),
    ("array subscripts", "a=(1 2 3 4); echo ${a[-7/2]} ${a[-7%3]} ${a[1<<64]}; a[-9%4]=z; echo ${a[*]}; ((a[-7/3]+=5)); echo ${a[*]}"),
    ("substring arithmetic", "x=abcdefgh; echo ${x: -7/2} ${x: -7%3} ${x:1<<64:-7/2} ${x:7/2:-7%3}"),
    ("integer variables", "declare -i n; n=-7/2; echo $n; n=-7%3; echo $n; n=9223372036854775807+1; echo $n"),
    ("test rejects integers out of range", "[ 9223372036854775807 -gt 1 ]; echo $?; [ 9223372036854775808 -gt 1 ]; echo $?; [ x -eq 1 ]; echo $?; test -5 -lt 3; echo $?"),
    ("wait without arguments", "(exit 14) & wait; echo $?"),
    ("wait -n", "(exit 14) & wait -n; echo $?; wait -n; echo $?") ]

def failedWriteCases : List (String × String) :=
  [ ("failed builtin write is reported", "echo x > /dev/full && echo next; echo $?; echo x 2>&1 > /dev/full | sed 's/.*echo:/echo:/'; printf x > /dev/full || echo or $?; if pwd > /dev/full; then echo yes; else echo no; fi"),
    ("failed write of listings", "x=1; for c in 'type cd' set 'set -o' 'export -p' 'declare -p x' umask times shopt 'shopt -p nullglob' 'eval echo x' 'command echo x'; do $c > /dev/full; echo \"$c $?\"; done 2>/dev/null"),
    ("failed write keeps the status bash gives", "echo x > /dev/full; echo $?; printf '%d\\n' zz > /dev/full; echo $?; type cd nosuch > /dev/full; echo $?; command -v cd > /dev/full; echo $?; kill -l 9 > /dev/full; echo $?; pushd / > /dev/full; echo $?; echo -n > /dev/full; echo $?; false > /dev/full; echo $?"),
    ("write to a closed output", "echo hi >&-; echo $?; echo hi 2>&1 >&- | sed 's/.*echo:/echo:/'; true >&-; echo $?; (exec >&-; echo a || echo no >&2) 2>&1 | grep -c '^no'"),
    ("failed write in a group, loop and function", "{ echo a; echo b; } > /dev/full; echo $?; for i in 1 2; do echo $i; done > /dev/full; echo $?; f() { echo in; }; f > /dev/full; echo $?; (echo s) > /dev/full; echo $?; { echo a; true; } > /dev/full; echo $?"),
    ("failed write and set -e", "(set -e; echo z > /dev/full; echo after); echo $?; (set -e; echo z > /dev/full || echo handled; echo after); echo $?; trap 'echo err' ERR; echo z > /dev/full; echo end"),
    ("failed write leaves nothing for the next one", "echo lost > /dev/full; echo kept > out; echo more >> out; cat out; x=$(echo lost > /dev/full; echo $?); echo $x"),
    ("failed write in a pipeline", "set -o pipefail; echo a > /dev/full | cat; echo $? ${PIPESTATUS[*]}; echo a | { cat; echo b > /dev/full; }; echo $?"),
    ("failed write of file tools", "cat lines > /dev/full; echo $?; head -n 1 lines > /dev/full; echo $?; tail -n 1 lines > /dev/full; echo $?; wc -l lines > /dev/full; echo $?; ls lines > /dev/full; echo $?; grep a lines > /dev/full; echo $?; expr 1 + 1 > /dev/full; echo $?; env > /dev/full; echo $?"),
    ("reader gone", "while :; do echo x; done | head -1; echo ${PIPESTATUS[*]}; { sleep 0.2; echo a; echo after >&2; } 2>&1 >&3 3>&- | true; trap '' PIPE; while :; do echo x || break; done | head -1; echo ${PIPESTATUS[*]}; { sleep 0.2; echo a 2>/dev/null; echo $? >&2; } 2>out | true; cat out") ]

def orderCases : List (String × String) :=
  [ ("declare -p keeps the order", "a=1 b=2; declare -p a nosuchvar b > f 2>&1; echo $?; sed 's/^.*declare: /declare: /' f; declare -p a nosuchvar b 2>&1 > f | wc -l; cat f"),
    ("type keeps the order", "type cd nosuch echo > f 2>&1; echo $?; sed 's/^.*type: /type: /' f; type cd nosuch echo &> f; sed 's/^.*type: /type: /' f; command -V cd nosuch echo > f 2>&1; sed 's/^.*command: /command: /' f"),
    ("kill -l keeps the order", "kill -l 9 bad 15 > f 2>&1; echo $?; sed 's/^.*kill: /kill: /' f"),
    ("alias keeps the order", "alias x=1 y=2; alias x nosuch y > f 2>&1; echo $?; sed 's/^.*alias: /alias: /' f; alias x > f; cat f; true && alias y nosuch x > f 2>&1; sed 's/^.*alias: /alias: /' f"),
    ("alias opens its target", "echo old > f; alias x=1; alias zz > f 2>/dev/null; echo $?; cat f; set -C; echo old >| f; alias x > f; echo $?; cat f; alias x >> f; cat f; alias x > /dev/full; echo $?"),
    ("printf keeps the order", "printf 'a\\nb %d c\\n' x > f 2>&1; echo $?; sed 's/^.*printf: /printf: /' f; printf '%d\\n%d\\n' 1x 2 > f 2>&1; sed 's/^.*printf: /printf: /' f; printf '%q %d\\n' a z b 1 > f 2>&1; sed 's/^.*printf: /printf: /' f; printf '%c%d\\n' ab z cd 1 > f 2>&1; sed 's/^.*printf: /printf: /' f"),
    ("complete -p keeps the order", "complete -F f x y; complete -p x nosuch y > f 2>&1; echo $?; sed 's/^.*complete: /complete: /' f"),
    ("shopt keeps the order", "shopt nullglob nosuch extglob > f 2>&1; echo $?; sed 's/^.*shopt: /shopt: /; s/[ \\t][ \\t]*/ /g' f"),
    ("cat keeps the order", "echo a > g; echo b > h; cat g nosuch h > f 2>&1; echo $?; sed 's/^.*cat: /cat: /' f"),
    ("both streams, in either order", "type cd nosuch 2>&1 > f | sed 's/^.*type: /type: /'; cat f; type cd nosuch > f 2>&1; sed 's/^.*type: /type: /' f; echo a > f >&2; wc -c < f; { echo b >&2 2> f; } 2>&1; wc -c < f; echo c 2> f >&2; cat f; type cd nosuch >> f 2>&1; wc -l < f"),
    ("error output closed or full", "echo x > /dev/full 2> f; echo $?; sed 's/^.*echo: /echo: /' f; echo x >&- 2> f; echo $?; sed 's/^.*echo: /echo: /' f; echo y > g 2> /dev/full; echo $? $(cat g); type cd nosuch > g 2> /dev/full; echo $? $(cat g)") ]

def noclobberCases : List (String × String) :=
  [ ("noclobber keeps an existing file", "printf old > a; set -C; echo new > a; echo $? $(cat a); echo new >| a; echo $? $(cat a); echo more >> a; echo $? $(cat a); echo n > fresh; echo $? $(cat fresh); echo n > fresh; echo $?; echo 'echo x > a' > s; (. ./s; echo $?) 2>&1 | sed 's/.*a: /a: /'"),
    ("noclobber and the command", "echo old > a; set -C; touch ran > a; echo $? $(ls ran 2>/dev/null); /bin/echo x > a; echo $?; : > a; echo $?; x=1 > a; echo $? $x; > a; echo $?; { echo g; } > a; echo $?; f() { echo f; }; f > a; echo $?; exec > a; echo $? $(cat a)"),
    ("noclobber on several outputs", "echo old > a; set -C; echo x &> a; echo $?; echo x >& a; echo $?; echo x 2> a; echo $?; echo x 3> a; echo $?; echo x &>> a; echo $?; echo y 2>| a; echo $?; echo z &> new; echo $?; echo z &> new; echo $?; echo w 1<> new; echo $?; cat a new"),
    ("noclobber on things that are not regular files", "set -C; echo x > /dev/null; echo $?; echo x &> /dev/null; echo $?; mkdir d; echo x > d; echo $?; ln -s none l; echo x > l; echo $?; ls none 2>/dev/null; echo r > r; ln -s r k; echo x > k; echo $? $(cat r); mkfifo p; cat p > got & echo x > p; echo $?; wait; cat got; echo x > /dev/full; echo $?"),
    ("noclobber option names", "set -C; echo $-; set -o | grep noclobber; set +o | grep noclobber; set +C; echo $-; set -o noclobber; echo $-; echo a > f; echo b > f; echo $?; set +o noclobber; echo b > f; echo $? $(cat f); set -Ce; echo $-; echo c > f; echo unreached"),
    ("noclobber in a subshell", "echo old > a; (set -C; echo x > a; echo $? $-); echo x > a; echo $? $(cat a); set -C; (echo y > a; echo $?; set +C; echo y > a; echo $? $-); echo z > a; echo $? $(cat a) $-; x=$(set +C; echo c > a; echo $-); echo $x $-; echo q | { echo y > a; echo $?; }") ]

def ambiguousCases : List (String × String) :=
  [ ("redirect to several words is ambiguous", "f='two words'; touch ran > $f; echo $?; for r in '>' '>>' '<' '<>' '>|' '&>' '&>>' '2>' '>&' '3>'; do eval \"echo x $r \\$f\"; echo \"$r $?\"; done; { echo x > $f; } 2>&1 | sed 's/.*: \\$f/$f/'; ls; echo x > \"$f\"; echo $?; cat 'two words'"),
    ("redirect to no word is ambiguous", "e=; { echo x > $e; } 2>&1 | sed 's/.*: \\$e/$e/'; touch ran > $e; echo $?; touch ran > $nope; echo $?; cat < $nope; echo $?; touch ran >> $(true); echo $?; touch ran > \"$nope\"; echo $?; set --; touch ran > \"$@\"; echo $?; ls"),
    ("redirect to a pattern", "echo a > m1.c; echo b > m2.c; echo x > m1*; echo $?; echo x > m*.c; echo $?; echo x > no*.c; echo $?; cat < m2*; cat < m*.c; echo $?; echo x > \"m*.c\"; echo $?; f='m?.c'; echo x >> $f; echo $?; set -f; echo y >> m*.c; echo $?; set +f; shopt -s nullglob; echo x > zz*; echo $?; cat m1.c 'm*.c'; ls"),
    ("redirect to parameters, arrays and braces", "set -- 'one two'; echo x > \"$@\"; echo $?; echo x > $@; echo $?; set -- a b; echo x > \"$@\"; echo $?; echo x > \"$*\"; echo $?; a=(p q); b=(solo); echo x > ${a[@]}; echo $?; echo x > \"${a[@]}\"; echo $?; echo x > \"${a[*]}\"; echo $?; echo x > ${b[@]}; echo $?; echo x > ${a[1]}; echo $?; echo x > br{1,2}; echo $?; echo x > br{3}; echo $?; IFS=:; v=y:z; echo x > $v; echo $?; ls"),
    ("ambiguous redirect of compound commands", "f='a b'; { echo x; } > $f; echo $?; for i in 1; do echo x; done > $f; echo $?; (echo x) > $f; echo $?; g() { echo x; }; g > $f; echo $?; : > $f; echo $?; z=1 > $f; echo $? $z; > $f; echo $?; echo x > first > $f > third; echo $?; echo x > $f || echo or; (set -e; echo x > $f; echo no); echo $?; ls"),
    ("quotes in a default join a name", "d=/srv/d; d_old=OLD; unset u; printf '<%s>' \"${u:-$d\"_old\"}/\" \"${u:-$d\"\"_old}/\" \"${u:-\"$d\"\"_old\"}/\" \"${u:-$d\"x\"\"y\"}/\" \"${u:-${d}\"_old\"}/\"; echo"),
    ("$'...' in a quoted default is read again", "q=VAL; unset u; printf '<%s>' \"${u-$'\\$\\'ab\\''}\" \"${u-$'$\\\"q\\\"'}\" \"${u-$'\\\\$q'}\" \"${u-$'}'}\" ${u-$'\\$q'}; echo"),
    ("redirect names that stay one word", "v='c\\d'; echo x > $v; echo $? $v; echo x > ${nope:-\"d1 d2\"}; echo $?; w='w x'; echo x > ${w:+\"$w\"}; echo $?; echo x > g\\ h; echo x > i\\*; echo x > pre$nope.suf; echo x > $(echo sub); ls; cat <<< $w; cat <<< {a,b}; cat <<E\n$w *\nE\necho x > $w; echo $?") ]

def umaskCases : List (String × String) :=
  [ ("umask of files the shell makes", "umask 077; echo > a; echo >> b; echo &> c; echo >| d; echo &>> e; : <> f; echo 2> g; { echo; } > h; exec 5> i; set -C; echo > j; mkdir k; touch l; /bin/echo > m; sh -c 'umask; echo > n'; stat -c '%n %a' ?; umask 0; echo > o; echo > a 2>&1; stat -c '%n %a' o a"),
    ("umask in a subshell", "umask 022; (umask 077; echo > a; umask); umask; echo > b; x=$(umask 077; echo > c; umask); echo $x; umask; echo > d; { umask 077; echo > e; } | cat; umask; (umask 077; exit 3); umask; (umask 077; exec true); umask; (umask 077; ${nope?gone}) 2>/dev/null; umask; (umask 0; (umask 077); echo > f); f() { umask 027; }; f; echo > g; stat -c '%n %a' ?"),
    ("umask from the parent", "for u in 077 002 0 027; do (umask $u; /proc/$$/exe -c 'umask; umask -S; echo > in; stat -c %a in; rm in; touch in; stat -c %a in; rm in; (umask 011; echo > in); stat -c %a in; rm in; umask; sh -c umask'); done"),
    ("umask of programs", "umask 027; sh -c umask; touch a; X=$(printf 'q\\377') touch b; touch \"$(printf 'c\\377')\"; mkdir d; (umask 0; sh -c umask; touch e); echo > g; umask 0777; echo > h; umask 022; stat -c %a *; rm -f c*; (umask 077; exec sh -c 'umask; touch f; stat -c %a f')") ]

def argCases : List (String × String) :=
  [ ("a list with a required or assigning operator keeps every element", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; set -- 'a b' c; s \"${@:?no}\"; s \"${@?no}\"; s \"${@=no}\"; s \"${@:=no}\"; a=('p q' r); s \"${a[@]:?no}\"; s \"${a[@]?no}\"; s \"${a[@]=no}\"; s \"${a[@]:=no}\"; s x\"${@:?no}\"y"),
    ("quotes in a default inside a pattern", "s() { printf \"[%s]\" \"$@\"; echo; }; y=ab; u=; s \"${y##${u:-'a*'}}\"; s \"${y#${u:-'a*'}}\"; s \"${y%%${u:-'a*'}}\"; s \"${y%${u:-'a*'}}\"; [[ $y == ${u:-'a*'} ]]; echo $?; [[ $y == ${u:-\"a*\"} ]]; echo $?; case $y in ${u:-'a*'}) echo yes;; *) echo no;; esac; case $y in ${u:-\"a*\"}) echo yes;; *) echo no;; esac"),
    ("a name that cannot be assigned fails", "set --; (printf '[%s]' \"${@:=x}\"); echo $?; (printf '[%s]' \"${@=x}\"); echo $?; (printf '[%s]' \"${1:=x}\"); echo $?; (printf '[%s]' \"${1=x}\"); echo $?"),
    ("lists next to quotes and an unusual IFS", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; e=; set --; s \"${e/x/y}$@\"; v='a '; s \"\"$v${e+\"\"}; set -- 'a b' c; unset u; IFS=:; s ${u:-$@}; s ${u:-\"$@\"}; IFS=; s ${u:-$@}; a=(''); set --; s \"${@}${a[*]}\"; set -- '' ''; IFS=; s ${*:-x}; s ${*:+x}; s ${*:?x}"),
    ("an index in a default runs once", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; t() { printf \"t\" >&3; }; exec 3>&1; set -- a 'b c'; a=(p q r); for i in : ': ' ' '; do IFS=$i; n=0; s ${u:-$@${a[$((n++))]}}; s ${u:-$@${a[n++]}}; s ${u:-${a[$((n++))]}$@}; s ${1+$@${a[$((n++))]:-$@}}; s ${u:-$@${a[$((n++))]#q}}; s \"${u:-$@${a[$((n++))]}}\"; echo $n; done"),
    ("a command in an index runs once", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; t() { printf \"t\" >&3; }; exec 3>&1; set -- a 'b c'; a=(p q r); for i in : ': ' ' '; do IFS=$i; s ${u:-$@${a[$(t; echo 1)]}}; s ${u:-$@${a[$(t; echo 7)]:-$(t; echo k)}}; s ${1+${a[$(t; echo 0)]:+$@}$@}; s ${u:-$@${a[$(t; echo 2)]/r/x}}; s ${u:-$@${#a[$(t; echo 2)]}}; s ${u:-$(t; echo x:y)$@$(t; echo z)}; s ${u:-${@:$(t; echo 2)}$@}; done"),
    ("a changed list in a default is split", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; t() { printf \"t\" >&3; }; exec 3>&1; for i in : ': ' ' '; do IFS=$i; set -- ''; a=(''); s ${u:-${@#a}}; s ${u:-${a[@]#a}}; s ${u:-$@}; s ${u:-${@:1}}; set -- 'a b' c; a=('a b' 'c:d'); s ${1+${@#a}${@#a}}; s ${1+${a[@]#a}${a[@]}}; s ${u:-\"$@\"${@#a}}; s ${u-$*}; s ${u-${*#a}}; s ${u-${a[*]}}; s ${u-x${@/ /:}y}; set --; s ${u:-${@:-\"$@\"}a:b}; s ${u:-\"$@\"a:b}; done"),
    ("a required list holding one empty element", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; a=(''); set -- ''; v=ab; x=${a[@]:?no}; s \"$x\"; s \"${v#${a[@]:?no}}\"; s \"${v#${a[*]:?no}}\"; cat <<< ${a[*]:?no}; x=${@:=no}; s \"$x\"; IFS=:; s ${u:-${@:?no}}; s ${u:-${@:-x}}; (s ${@:?no}); echo $?; IFS=; set -- '' ''; s ${*:-x}; x=${*:-x}; s \"$x\""),
    ("a word with a list that starts with a blank separator", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; x=k; for i in ': ' ' :' : ' '; do IFS=$i; for v in ' :' ' ' :; do set -- '' ''; a=(':' ''); s $v$@; s $v${a[@]:?n}k; s $v${a[@]:?n}${x:+${@#q}}; s $v\"$@\"; s $v${*}; s $v${*-k}; s $v${a[*]-k}; s $v${*#q}; s $v${x:+$@}; s $v${@:-k}; s $v${@:+k}; set -- ' :' b; s ${*}; s $@$x; s $v\"\"$@; s ${x:+$*}; done; done; IFS=; set -- '' b; s j${u-${*?n}}; s j${u-${@?n}}; s j${*?n}; s ${x+j${*}}"),
    ("a quoted empty list in a default keeps an empty first field", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; x=k; set --; a=(); n=0; for i in ': ' ' :' :; do IFS=$i; v=' :c:'; s $v${u-\"$@\"}; s $v${u-\"${a[@]}\"j}; s $v${u-${u-\"$@\"}\"$@\"}; s $v${u-$@}; s $v\"$@\"; s $v\"${u-$@}\"; s ${x+$v}${u-\"$@\"}$x; a=(' :c:'); s ${a[$((n++))]:-$@}${3-${a[n]-\"$@\"}\"$@\"}; echo $n; n=0; a=(); done"),
    ("an error inside a required message is the error", "x=abc\necho [${u:?${*:=x}}] 2>/dev/null\necho $?\necho [${a[*]:?${a[*]:=x}}$@] 2>/dev/null\necho $?\necho ${u?$((1/0))} 2>/dev/null\necho $?\ny=${u?${x:0:-9}} 2>/dev/null\necho $?\n(echo [${a[*]:?${b[*]:?m}}]; echo no) 2>&1 | sed 's/^.*b/b/'\necho end"),
    ("a list inside a required message", "t() { printf t >&3; }; exec 3>&1; for i in ' ' :; do IFS=$i; set -- ''; a=(''); (y=${x:?${*:-$(t)k}}) 2>&1 | sed 's/^.*x: /x: /'; (y=${x:?${@:+$(t)k}}) 2>&1 | sed 's/^.*x: /x: /'; (echo ${x:?${a[*]:?$(t)k}}) 2>&1 | sed 's/^.*a.*: /a: /'; set -- 'p  q' '' r:s; (echo ${x:?$@}) 2>&1 | sed 's/^.*x: /x: /'; (y=${x?\"$*\"j}) 2>&1 | sed 's/^.*x: /x: /'; done"),
    ("a lone empty element counts as set in an assignment", "for i in ' ' : ''; do IFS=$i; set -- ''; a=(''); n=0; y=${@:-$((n+=1))}; echo \"$y $n\"; y=${@:+$((n+=1))}; echo \"$y $n\"; y=${a[@]:-$((n+=1))}; echo \"$y $n\"; y=${a[*]:+$((n+=1))}z; echo \"$y $n\"; y=${@:?no}; echo \"$y\"; a[1]=${*:+k}; echo \"${a[1]}\"; cat <<< ${@:-x}; f() { local z=${@:+$((n+=1))}; echo \"$z $n\"; }; f ''; y=\"${@:-$((n+=1))}\"; echo \"$y $n\"; echo \"$((${@:-5}))\"; done") ]

def wordCases : List (String × String) :=
  [ ("alternative with all parameters", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; set -- 1 2 3; s ${1+\"$@\"}; s ${1:+\"$@\"}; s ${x-\"$@\"}; set -- 'a b' c; s ${1+\"$@\"}; s ${1+\"$@\"}z; s ${1+\"$*\"}; s \"${1+$@}\"; set --; s ${1+\"$@\"}; s ${@+\"$@\"}"),
    ("alternative with all elements", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; a=('p q' r); s ${a+\"${a[@]}\"}; s ${a[@]+\"${a[@]}\"}; for i in ${a+\"${a[@]}\"}; do echo \"<$i>\"; done; e=(); s ${e[@]+\"${e[@]}\"}; s \"${e[@]-}\"; s \"${e[@]+x}\"; s \"${e[@]:-n o}\""),
    ("blanks at the edge of a value split", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; o=' -v'; s ls$o; o='-a '; s $o$o; s $o\"f\"; v=' '; s \"a\"$v\"b\"; s a$v$v\"b\"; s a$(echo ' b ')c; s $(echo 'm ')n; a=('1 ' ' 2'); s x${a[@]}y; s x${a[1]}; o=$'x\\n'; s $o\"y\"; s $v; s \"\"$v; s $v\"\""),
    ("quoted part of a default stays whole", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; y='p q'; s ${x:-\"a b\"c}; s ${x:-\"a b\" c}; s ${x:-\"a b\"$y}; s ${x:-$y\"a b\"}; s ${x:-\"\"}; s ${x:-\"\" \"\"}; s ${x:-'a b'\"c d\"e f}; s pre${x:-\"a b\"c d}post; s ${x:-a\\ b c}; s ${y:+\"a b\"c}; s \"${x:-\"a b\"c d}\""),
    ("nested defaults", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; y='p q'; s ${x:-${z:-\"a b\"c} d}; s ${x:-\"${z:-e  f}\"g}; s ${x:-${z:-$y}\"$y\"}; a=(1); s ${a[3]:-\"m n\"o}; s ${a[0]:+\"m n\"o}"),
    ("tilde in a default", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; HOME='/h i'; s ${x:-~}; s ${x:-~/\"q r\"/s}; s ${x:-~/c d}; s ${x:-a~}; s ${x:-\"\"~}; s \"${x:-~/b}\"; s ${x:=~/q}"),
    ("side effects of a default happen once and in order", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; n=0; s ${x:-\"$((n+=1)) k\"$((n+=1))}; echo $n; s ${a[n+=1]:-\"$n\"$((n+=1))}$n; echo $n; s ${n:-$((n+=1))}; echo $n"),
    ("text beside all parameters", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; set -- 'a b' c; s x\"$@\"y; s \"x$@y\"; s \"$@\"z; s \"$@$@\"; s \"$*\"z; a=('p q' r); s \"${a[@]}\"k; s x\"${a[@]}\"; s \"x${!a[@]}\"; s \"x${!a[*]}\"; s \"${a[@]:1}k${@:1:1}\"; set --; s x\"$@\"; s \"$@\"; s \"$@\"\"\"; s \"$x$@\""),
    ("separators that are not blanks", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; IFS=' :'; for v in 'x : y' : x::y ' :x: ' x: ': :' ' '; do s $v; s a$v\"b\"; s $v\"\"; done; IFS=:; set -- a '' 'b c'; s $@; s $*; s \"$*\"; s ${x:-\"a:b\"c:d}; s ${x:-a:\"b c\"}; IFS=; v=' a b '; s $v; s $@"),
    ("array assignment and loop split alike", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; IFS=' :'; v=' x : y:'; a=($v\"\" ${z:-\"a b\"c} \"$@\"z); s \"${a[@]}\"; for i in $v\"\" ${z:-\"a b\"c}; do echo \"<$i>\"; done"),
    ("partly quoted default as a redirect target", "echo x > ${x:-\"a b\"c}; echo $?; set -- 'o p'; echo y > ${1+\"$@\"}; echo $?; set -- 1 2; echo z > ${1+\"$@\"}; echo $?; v=' '; echo z > \"l\"$v\"m\"; echo $?; ls"),
    ("places that do not split", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; v=' a  b '; y=$v; s \"$y\"; y=x$v\"z\"; s \"$y\"; y=${x:-\"a b\" c}; s \"$y\"; [[ $v == ' a  b ' ]]; echo $?; [[ x${x:-a  \"b\"} == 'xa  b' ]]; echo $?; case $v in ' a  b ') echo same;; esac; set -- 'a b' ' c'; s \"$*\"; y=$@; s \"$y\"; cat <<E\nh $v ${x:-a  b} $*\nE\ncat <<< $v"),
    ("read splits by its own rules", "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; for i in ' :' : ' '; do for l in 'x : y' ' :x: ' 'a::b' 'a b  c ' ': :' 'x:'; do IFS=$i read -r p q r <<< \"$l\"; s \"$p\" \"$q\" \"$r\"; done; done") ]

def loopText : String :=
  "i=0; while [ $i -lt 1000000 ]; do i=$((i+1)); done; echo \"while rc=$? i=$i\"\n\
i=0; while [ $i -lt 150000 ]; do i=$((i+1)); done; echo \"while rc=$? i=$i\"\n\
for ((j=0;j<150000;j++)); do :; done; echo \"for rc=$? j=$j\"\n"

def deepText : String := "k=5; f() { f; }; f\necho \"k=$k rc=$?\"\n"

def loopWant : List String := ["while rc=0 i=1000000", "while rc=0 i=150000", "for rc=0 j=150000"]

def deepWant : List String := ["maximum nesting depth exceeded", "k=5 rc=1"]

def onTerminal (env input : String) : String :=
  "{ sleep 1; cat " ++ input ++ "; echo exit; sleep 1; } | " ++ env ++ " script -qec '\"$LEASH\" -i' /dev/null"

def idleSignal (lines : List String) : String :=
  "printf '%s\\n' " ++ String.intercalate " " (lines.map (fun l => "\"" ++ l ++ "\"")) ++ " > in; " ++
    "{ sleep 1; cat in; sleep 2; echo 'echo st$((1+1))ay'; echo exit; sleep 1; } | script -qec '\"$LEASH\" -i' /dev/null"

def sessionModes : List (String × String × List String) :=
  [ ("loops with -c", "\"$2\" -c '. ./loops' </dev/null", loopWant),
    ("loops with --repl", "\"$2\" --repl <loops", loopWant),
    ("loops on a terminal", onTerminal "env -u NO_COLOR" "loops", loopWant),
    ("loops on a terminal without color", onTerminal "NO_COLOR=1" "loops", loopWant),
    ("endless recursion with -c", "\"$2\" -c 'f() { f; }; f || echo k=5; echo no'; [ $? = 1 ] && echo 'k=5 rc=1'", deepWant),
    ("endless recursion in a substitution", "\"$2\" -c 'f() { f; }; echo no >bad$(f)'; [ $? = 1 ] && [ ! -e bad ] && echo 'k=5 rc=1'", deepWant),
    ("endless recursion on a terminal", onTerminal "env -u NO_COLOR" "deep", deepWant),
    ("endless recursion on a terminal without color", onTerminal "NO_COLOR=1" "deep", deepWant),
    ("TERM at an idle prompt", idleSignal ["(sleep 1; kill \\$\\$) &"], ["st2ay"]),
    ("kill of the shell at a prompt", idleSignal ["kill \\$\\$; echo al\\$((40+2))ive \\$?"], ["al42ive 0", "st2ay"]),
    ("HUP at an idle prompt", idleSignal ["trap 'echo by\\$((1+1))e \\$?' EXIT", "(sleep 1; kill -HUP \\$\\$) &"], ["by2e 0"]),
    ("trapped signal at an idle prompt", idleSignal ["trap 'echo us\\$((1+1))r' USR1", "(sleep 1; kill -USR1 \\$\\$) &"], ["us2r", "st2ay"]) ]

def sessionCheck (shell : String) (base : System.FilePath) (run : String) (want : List String) : IO Bool := do
  let dir := base / "s"
  if ← dir.pathExists then wipe dir
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "loops") loopText
  IO.FS.writeFile (dir / "deep") deepText
  let script := "cd \"$1\" && export HOME=\"$1\" XDG_STATE_HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && { " ++ run ++ "; } >log 2>&1"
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
  if ← dir.pathExists then wipe dir
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "orphans") orphans
  let script := "cd \"$1\" && export HOME=\"$1\" XDG_STATE_HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && { " ++ run ++ "; } >log 2>&1"
  let child ← IO.Process.spawn {
    cmd := "timeout", args := #["-k", "1", "60", "sh", "-c", script, "_", dir.toString, shell] }
  let _ ← child.wait
  let count ← if ← (dir / "count").pathExists then IO.FS.readFile (dir / "count") else pure ""
  let lines := (count.splitOn "\n").filter (!·.isEmpty)
  pure (lines.length == 2 * rounds && lines.all (· == "0"))

def jobScript : String :=
  "T=ran; echo $T >>jobs & sleep 0.3\n\
T=$PWD; /bin/echo ran >>$T/jobs & sleep 0.3\n\
T=$PWD; ( echo ran >>$T/jobs ) & sleep 0.3\n\
f() { echo ${1}n; }; f ra >>jobs & wait $!\n\
for i in $(seq 200); do (exit $((i % 7))) & done; wait $!; echo $? >>jobs; sleep 0.3\n\
ps --ppid $$ -o stat= | grep -c Z >>jobs; ls /tmp | grep -c leash_bg_$$_ >>jobs\n"

def jobModes : List (String × String) :=
  [ ("-c", "\"$2\" -c '. ./script' </dev/null"),
    ("--repl", "\"$2\" --repl <script"),
    ("interactive", "{ sleep 1; cat script; echo exit; sleep 8; } | script -qec '\"$LEASH\" -i' /dev/null") ]

def jobCheck (shell : String) (base : System.FilePath) (run : String) : IO Bool := do
  let dir := base / "j"
  if ← dir.pathExists then wipe dir
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "script") jobScript
  let script := "cd \"$1\" && export HOME=\"$1\" XDG_STATE_HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && { " ++ run ++ "; } >log 2>&1"
  let child ← IO.Process.spawn {
    cmd := "timeout", args := #["-k", "1", "60", "sh", "-c", script, "_", dir.toString, shell] }
  let _ ← child.wait
  let got ← if ← (dir / "jobs").pathExists then IO.FS.readFile (dir / "jobs") else pure ""
  pure (got == "ran\nran\nran\nran\n4\n0\n0\n")

def lateCheck (shell : String) (base : System.FilePath) : IO Bool := do
  let script := "{ echo '{\"code\":\"T=late; (sleep 0.2; echo $T; nosuchcmd) &\"}'; sleep 0.5; echo '{\"code\":\"echo now\"}'; } | \"$2\" --repl --json"
  let child ← IO.Process.spawn {
    cmd := "sh", args := #["-c", script, "_", base.toString, shell], stdout := .piped }
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  pure ((out.splitOn "\"stdout\":\"late\\nnow\\n\"").length == 2 && (out.splitOn "nosuchcmd: not found").length == 2)

def drainCheck (shell : String) (base : System.FilePath) : IO Bool := do
  let script := "{ echo '{\"code\":\"{ echo e >&2; } 2> >(sleep 0.1; sed s/^/late:/ >&2); seq 3 | tee >(sleep 0.1; wc -l) >/dev/null\"}'; echo '{\"code\":\"true > >(sleep 3); head -n 1 <(yes)\"}'; echo '{\"code\":\"echo now\"}'; } | timeout -s KILL 8 \"$2\" --repl --json"
  let child ← IO.Process.spawn {
    cmd := "sh", args := #["-c", script, "_", base.toString, shell], stdout := .piped }
  let replies := (← child.stdout.readToEnd).splitOn "\n"
  let _ ← child.wait
  let has := fun (i : Nat) (text : String) => ((replies.getD i "").splitOn text).length == 2
  pure (has 0 "late:e\\n" && has 0 "\"stdout\":\"3\\n\"" && has 1 "\"stdout\":\"y\\n\"" && has 2 "\"stdout\":\"now\\n\"")

def hashCases : List (String × String) :=
  [ ("hash in substitution", "f=p/x; set -- a b; echo $(echo ${f#p/} ${f##*/} ${#f} $# x#y ${f/#p/q} $((16#ff)) a\\ #b)"),
    ("hash in nested substitution", "f=p/x; for i in 1 2; do d=$(echo $(echo ${f#p/}) | cat); echo \"$i $d\"; done"),
    ("comment in substitution", "echo $(echo a # it's ) not the end\necho b;# \"\n# (\necho c)") ]

def killCases : List (String × String) :=
  [ ("kill forms", "for a in '-s TERM' '-n 15' '-TERM --' '--' '-15'; do sleep 9 & p=$!; kill $a $p; wait $p; echo \"$a $?\"; done"),
    ("kill process group", "for a in '-TERM' '-s KILL --' '--'; do setsid sleep 9 & p=$!; sleep 0.2; kill $a -$p; wait $p; echo \"$a $?\"; done"),
    ("kill refuses unknown signals", "sleep 0.3 & p=$!; kill -NOPE $p 2>/dev/null; echo $?; kill -s NOPE $p 2>/dev/null; echo $?; wait $p; echo $?") ]

def appendCases : List (String × String) :=
  [ ("append to a variable", "s=a; s+=b; echo $s; unset v; v+=b; echo \"[$v]\"; s+=; s+=\"c d\"; s+=$s; echo \"$s\"; s=a; s+=b s+=c t=$s; echo $s $t"),
    ("append keeps the export", "export s=a; s+=b; sh -c 'echo $s'; t=1; t+=2; sh -c 'echo \"[$t]\"'"),
    ("append for one command", "s=a; s+=b sh -c 'echo $s'; echo $s; export s; s+=b s+=c sh -c 'echo $s'; echo $s; s+=b :; echo $s"),
    ("prefix for a function", "f() { echo \"$s$t\"; s=c; }; s=a; s=b f; echo $s; s+=b t=z f; echo \"$s[$t]\"; s+=b eval 'echo $s'; echo $s"),
    ("append in export and readonly", "export s=a; export s+=b n+=c; sh -c 'echo $s $n'; r=a; readonly r+=b; echo $r"),
    ("append in declare", "declare s=a t; declare s+=b t+=c; typeset s+=d; echo $s $t; v=1; declare -x v+=2; sh -c 'echo $v'"),
    ("append in local", "s=x; f() { local s+=b; echo $s; local s+=c; echo $s; s+=d; echo $s; }; f; echo $s; g() { s+=y; declare -g s+=z; }; g; echo $s"),
    ("append to an integer", "declare -i n=5; n+=3*2; echo $n; n+=-3; echo $n; declare n+=n; echo $n; n+=2 sh -c 'echo \"[$n]\"'; m=5; declare -i m+=4; echo $m"),
    ("append to array elements", "a=(x y); a[1]+=z; a[5]+=q; a+=w; a[-1]+=e; echo ${a[@]} ${!a[@]}; s=x; s+=(y z); echo ${s[@]} ${#s[@]}"),
    ("append in array literals", "a=(1 2); a+=([0]+=5 [1]+=6 7); echo ${a[@]}; a=([0]+=5); echo ${a[@]}; declare -ia n=(1+1 3); n+=(3+4); n[1]+=3; echo ${n[@]}"),
    ("append to associative arrays", "declare -A m=([k]=v); m[k]+=w; m[a b]+=q; m+=([j]=1 [k]+=z); m+=0; echo ${m[k]} \"${m[a b]}\" ${m[j]} ${m[0]}"),
    ("append to a readonly variable", "readonly r=1; r+=2 true; echo $? $r; r+=2 sh -c 'echo \"[$r]\"'; export r+=2; echo $?; declare r+=2; echo $? $r; r+=2; echo no"),
    ("append to a readonly array", "readonly -a r=(1); echo ${r[0]}; r+=(2); echo no"),
    ("append through a nameref", "declare -n p=v; v=a; p+=b; echo $p $v; p+=c sh -c 'echo $v'; declare p+=d; echo $v; export p+=e; sh -c 'echo $v'; declare -n q=a; a=(1 2); q+=(3); q[1]+=4; echo ${a[@]}"),
    ("append look-alikes", "s=a; \"s+=b\"; echo $? $s; echo s+=b; 1s+=b; echo $?; s++=b; echo $?; echo $s"),
    ("append status and tilde", "s=a; s+=$(echo b; exit 3); echo $? $s; s=; s+=~; [ \"$s\" = ~ ] && echo home; (s=q; s+=w; echo $s); for i in 1 2; do t+=\" $i\"; done; echo \"$t\"") ]

def exitTrapCases : List (String × String) :=
  [ ("exit trap after the last command", "trap 'echo bye' EXIT; echo hi"),
    ("exit trap with exit", "trap 'echo bye $?' EXIT; exit 3"),
    ("exit trap after a failure", "trap 'echo bye $?' EXIT; false"),
    ("exit trap with an unknown command", "trap 'echo bye $?' EXIT; nosuchcmd"),
    ("exit trap with exit inside", "trap 'echo bye; exit 5' EXIT; exit 3"),
    ("exit trap with bare exit inside", "trap 'false; exit' EXIT; exit 7"),
    ("exit trap under errexit", "set -e; trap 'echo bye $?' EXIT; false; echo no"),
    ("exit trap set in a function", "f() { trap 'echo bye $?' EXIT; echo in; }; f; echo out"),
    ("exit in a function", "trap 'echo bye $?' EXIT; f() { exit 2; }; f; echo no"),
    ("exit trap not inherited by a subshell", "trap 'echo bye' EXIT; (echo in; exit 4); echo $?; x=$(echo sub); echo $x; echo p | cat"),
    ("exit trap of a subshell", "(trap 'echo in $?' EXIT; exit 4); echo $?; x=$(trap 'echo sub' EXIT; echo a; exit 3); echo $? $x"),
    ("exit trap of a background job", "trap 'echo bye' EXIT; (trap 'echo jb $?' EXIT; exit 5) & wait $!; echo $?"),
    ("exit trap of a pipeline stage", "trap 'echo bye' EXIT; echo q | { trap 'echo st' EXIT; cat; }; echo $?"),
    ("exit trap and exec", "trap 'echo bye' EXIT; exec /bin/echo gone"),
    ("exit trap and a failing exec", "trap 'echo bye $?' EXIT; exec nosuchcmd"),
    ("exit trap on TERM", "trap 'echo bye $?' EXIT; kill -TERM $$; echo no"),
    ("exit trap on INT", "trap 'echo bye $?' EXIT; kill -INT $$; echo no"),
    ("exit trap on HUP", "trap 'echo bye $?' EXIT; kill -HUP $$; echo no"),
    ("exit trap on TERM during a command", "trap 'echo bye $?' EXIT; (sleep 0.2; kill -TERM $$) & sleep 3; echo no"),
    ("exit trap on TERM in a loop", "trap 'echo bye $?' EXIT; (sleep 0.2; kill -TERM $$) & while :; do :; done; echo no"),
    ("exit trap shared with TERM", "c() { r=$?; echo clean $r; exit $r; }; trap c EXIT TERM; kill -TERM $$; echo no"),
    ("exit trap with TERM ignored", "trap '' TERM; trap 'echo bye' EXIT; kill -TERM $$; echo cont"),
    ("exit trap removed", "trap 'echo bye' EXIT; trap - EXIT; echo hi"),
    ("exit trap replaced in the trap", "trap 'trap \"echo two\" EXIT; echo one' EXIT; echo hi"),
    ("exit trap listing", "trap 'echo bye' EXIT; trap 'echo u' USR1; trap -p EXIT USR1; (trap -p EXIT)"),
    ("exit in an ERR trap", "trap 'echo err; exit 4' ERR; false; echo no"),
    ("exit status wraps", "trap 'echo bye $?' EXIT; exit 256") ]

def arithErrorCases : List (String × String) :=
  [ ("arith error ends the line", "echo $((1/0)); echo same"),
    ("arith error keeps the next line", "echo $((1/0)); echo same\necho next $?"),
    ("arith error in an assignment", "x=$((1/0)); echo same\necho next $? \"[$x]\""),
    ("arith error in (( )) and let", "((1/0)); echo $?; let 1/0; echo $?; let x=1 1/0 y=2; echo $? $x $y; ((1/0)) || echo or"),
    ("arith error in a subscript", "a=(1 2); echo ${a[1/0]}; echo same\necho next"),
    ("arith error in an element assignment", "a[1/0]=1; echo same\necho next"),
    ("arith error in a computed subscript", "a=(1); echo ${a[$((1/0))]}; echo same\necho next $?"),
    ("arith error in a substring", "x=abc; echo ${x:1/0}; echo same\necho ${x:0:1/0}; echo same\necho next $?"),
    ("arith error in for (( ))", "for ((i=1/0;;)); do echo b; done; echo $?; for ((i=0;i<1/0;i++)); do echo b; done; echo $?; for ((i=0;i<2;i+=1/0)); do echo b; done; echo $?"),
    ("arith error in a substitution", "x=$(echo $((1/0)); echo in); echo \"$? [$x]\"; x=$(echo $((1/0))\necho in); echo \"$? [$x]\""),
    ("arith error in a subshell", "(echo $((1/0)); echo in); echo $?; (echo $((1/0))\necho in); echo $?"),
    ("arith error in a function", "g() { echo $((1/0)); echo g; }; f() { g; echo f; }; f; echo same\necho next $?"),
    ("arith error in a loop", "for i in 1 2; do echo $i\necho $((1/0))\necho in\ndone; echo same\necho next $?"),
    ("arith error in a condition", "if echo $((1/0)); then echo t; else echo e; fi; echo same\necho $((1/0)) || echo or; echo same\necho next $?"),
    ("arith error in a pipeline", "echo $((1/0)) | cat; echo $?; echo x | echo $((1/0)); echo $?"),
    ("arith error in eval", "eval 'echo $((1/0)); echo in'; echo $?; eval 'echo $((1/0))\necho in'; echo $?"),
    ("arith error in a sourced file", "printf 'echo $((1/0)); echo a\\necho b\\n' > s; . ./s; echo $?"),
    ("arith error in a redirect", "{ echo in; } > $((1/0)); echo same\ncat > $((1/0)); echo $?\necho next"),
    ("arith error in a heredoc", "cat <<E; echo $?\nx$((1/0))y\nE\necho next"),
    ("arith error in [[ ]]", "[[ 1/0 -eq 1 ]]; echo $?; [[ $((1/0)) == 1 ]]; echo same\necho next $?"),
    ("arith error under errexit", "set -e; ((1/0)) || echo or; echo $((1/0)); echo same\necho next $?; ((1/0)); echo no"),
    ("arith error with an integer variable", "declare -i n; n=1/0; echo same\necho next"),
    ("arith error in a trap", "trap 'echo bye $?' EXIT; echo $((1/0)); echo no"),
    ("unset variable with nounset", "set -u; (echo $nope; echo no); echo $?; echo $nope; echo same\necho next"),
    ("unset variable message", "(: ${x:?m}; echo no); echo $?; : ${x:?m}; echo same\necho next"),
    ("assignment to a readonly variable", "readonly r=1; r=2; echo same\necho next $? $r"),
    ("readonly loop variable", "readonly r=1; for r in a b; do echo $r; done; echo $?"),
    ("assignment to an array name", "a=(x y); a=z; echo ${a[@]}; declare -n p=v; declare -i v; p=3+1; echo $v") ]

def modeCases : List (String × String) :=
  [ ("exit trap in a script and on stdin", "cat > s <<'E'\ntrap 'echo bye $?' EXIT\nf() { return 5; }\necho hi\nf\nE\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("exit trap on TERM in a script and on stdin", "cat > s <<'E'\ntrap 'echo bye $?' EXIT\nkill -TERM $$\necho no\nE\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("arith error in a script and on stdin", "cat > s <<'E'\necho $((1/0)); echo same\necho next $?\na=(1); echo ${a[1/0]}; echo same\necho next $?\necho $((1/0))\nE\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("unset variable in a script and on stdin", "cat > s <<'E'\nset -u\necho $nope; echo same\necho next\nE\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def timeCases : List (String × String) :=
  [ ("time a function", "f() { x=in; return 3; }; time f; echo $? $x"),
    ("time a group and a subshell", "time { echo a; echo b; }; echo $?; time (exit 4); echo $?"),
    ("time loops and conditions", "time for i in 1 2; do echo $i; done; time while false; do :; done; time if true; then echo t; fi; time case a in a) echo m;; esac; echo $?"),
    ("time a pipeline", "time echo a | cat; time -p false | false; echo $?; ! time false; echo $?; time ! false; echo $?"),
    ("time builtins and tests", "time s=a; echo $s; time [[ a == b ]]; echo $?; time ((0)); echo $?; time; echo $?; time cd /; pwd"),
    ("time report", "{ time :; time -p :; TIMEFORMAT='%2R %0U %lS %%'; time :; TIMEFORMAT=; time :; } 2>&1 | sed 's/[0-9]/N/g'"),
    ("time under errexit", "f() { return 2; }; if time f; then echo y; else echo n $?; fi; set -e; time false || echo or; time f; echo no"),
    ("time as a plain word", "echo time; x=time; $x true 2>/dev/null; time() { :; }; echo $?"),
    ("kill -l", "kill -l; kill -L; kill -l | tail -1; echo $?"),
    ("kill -l with a number", "kill -l 15; kill -l 143 1 9 34 35 64 0; echo $?; kill -l 65; echo $?"),
    ("kill -l with a name", "kill -l TERM; kill -l SIGTERM term EXIT RTMIN+1 WINCH; echo $?; kill -l abc 15; echo $?") ]

def processCases : List (String × String) :=
  [ ("BASHPID: basic", "(kill $BASHPID; echo no); echo alive $?"),
    ("BASHPID: cmdsub", "x=$(echo a; kill $BASHPID; echo no); echo \"$x alive $?\""),
    ("BASHPID: backtick", "x=`kill $BASHPID; echo no`; echo \"$x alive $?\""),
    ("BASHPID: own pid", "[ $BASHPID = $$ ] && echo same; (p=$BASHPID; [ $p = $$ ] && echo bad; [ $p = $BASHPID ] && echo stable); p=$(echo $BASHPID); [ $p = $$ ] || echo differs"),
    ("BASHPID: ppid only", "(sh -c 'kill $PPID'; echo no); echo alive $?"),
    ("BASHPID: ppid cmdsub", "x=$(sh -c 'kill $PPID'; echo no); echo \"alive $? $x\""),
    ("BASHPID: nested", "( (kill $BASHPID; echo no); echo in $?; kill $BASHPID; echo no); echo out $?"),
    ("BASHPID: nested pids", "(a=$BASHPID; (b=$BASHPID; [ $a = $b ] || echo d1; (c=$BASHPID; [ $b = $c ] || echo d2; [ $a = $c ] || echo d3))); echo $?"),
    ("BASHPID: nested cmdsub", "x=$(y=$(kill $BASHPID; echo no); echo \"in $? $y\"; kill $BASHPID; echo no); echo \"$x out $?\""),
    ("BASHPID: pipeline last", "echo x | (kill $BASHPID; echo no); echo $? ${PIPESTATUS[*]}"),
    ("BASHPID: pipeline nested", "{ (kill $BASHPID; echo no); echo in $?; } | cat; echo ${PIPESTATUS[*]}"),
    ("BASHPID: bg pid", "(echo $BASHPID) > f & wait; [ $(cat f) = $! ]; echo $?"),
    ("BASHPID: bg nested", "{ (kill $BASHPID; echo no); echo in $?; } & wait $!; echo $?"),
    ("BASHPID: bg nested sub", "( (kill $BASHPID; echo no); echo in $?) & wait $!; echo $?"),
    ("BASHPID: kill9", "(kill -9 $BASHPID; echo no); echo alive $?"),
    ("BASHPID: kill int", "(kill -INT $BASHPID; echo no); echo alive $?"),
    ("BASHPID: kill hup usr1", "(kill -HUP $BASHPID; echo no); echo alive $?; (kill -USR1 $BASHPID; echo no); echo alive $?; (kill -PIPE $BASHPID; echo no); echo alive $?"),
    ("BASHPID: exit trap in sub", "(trap 'echo bye $?' EXIT; kill $BASHPID; echo no); echo alive $?"),
    ("BASHPID: exit trap cmdsub", "x=$(trap 'echo bye $?' EXIT; kill $BASHPID; echo no); echo \"alive $? $x\""),
    ("BASHPID: outer exit trap", "trap 'echo out $?' EXIT; (kill $BASHPID; echo no); echo alive $?"),
    ("BASHPID: outer term trap", "trap 'echo T' TERM; (kill $BASHPID; echo no); echo alive $?; kill $$; echo after"),
    ("BASHPID: sub term trap", "(trap 'echo T' TERM; kill $BASHPID; echo yes); echo alive $?"),
    ("BASHPID: trap restored", "(trap '' USR1; echo $BASHPID >/dev/null); (kill -USR1 $BASHPID; echo no); echo $?"),
    ("BASHPID: function", "f() { kill $BASHPID; echo no; }; (f; echo no2); echo alive $?; x=$(f; echo no2); echo $?"),
    ("BASHPID: eval", "c='kill $BASHPID; echo no'; (eval \"$c\"; echo no2); echo alive $?"),
    ("BASHPID: source", "echo 'kill $BASHPID; echo no' > l; (. ./l; echo no2); echo alive $?; x=$(. ./l; echo no2); echo \"$x $?\""),
    ("BASHPID: indirect", "(n=BASHPID; [ ${!n} = $$ ] || echo ok)"),
    ("BASHPID: cwd fds", "(cd /; : $BASHPID; pwd) ; (exec > g; : $BASHPID; echo hidden); echo shown; cat g"),
    ("BASHPID: jobs in sub", "(sleep 0.1 & p=$!; : $BASHPID; wait $p; echo $?; (exit 4) & wait $!; echo $?); echo done"),
    ("BASHPID: jobs then kill", "(sleep 0.1 & kill $BASHPID); echo $?"),
    ("BASHPID: errexit", "set -e; (kill $BASHPID; echo no) || echo or $?; (kill $BASHPID; echo no); echo no"),
    ("BASHPID: if cond", "if (kill $BASHPID); then echo y; else echo n $?; fi; ! (kill $BASHPID); echo $?"),
    ("BASHPID: loop", "for i in 1 2 3; do (kill $BASHPID; echo no); done; echo $?"),
    ("BASHPID: loop inside", "(for i in 1 2 3; do echo $i; [ $i = 2 ] && kill $BASHPID; done); echo $?"),
    ("BASHPID: redir sub", "(kill $BASHPID; echo no) > q 2>&1; echo $?; (echo $BASHPID) < /dev/null > q; [ $(cat q) = $$ ]; echo $?"),
    ("BASHPID: procsub", "cat <(echo a; kill $BASHPID; echo no); echo $?"),
    ("BASHPID: procsub out", "echo x > >(read a; [ $BASHPID = $$ ] || echo $a differs); wait; sleep 0.1"),
    ("BASHPID: heredoc", "(cat <<E\n$(kill $BASHPID; echo no)x\nE\nkill $BASHPID; echo no); echo $?"),
    ("BASHPID: heredoc body pid", "(cat <<E > h\n$BASHPID\nE\n[ $(cat h) = $$ ]; echo $?)"),
    ("BASHPID: assign array", "(a=($BASHPID x); [ ${a[0]} = $$ ] || echo ok; [ ${a[0]} = $BASHPID ] && echo ok2)"),
    ("BASHPID: kill from child", "(p=$BASHPID; (kill $p; sleep 1; echo inner) ; echo no); echo $?"),
    ("BASHPID: kill main from sub", "(kill $$; sleep 0.3; echo no); echo no2"),
    ("BASHPID: return in sub", "f() { (: $BASHPID; return 5; echo no); echo $?; }; f"),
    ("BASHPID: quit sub", "(kill -QUIT $BASHPID; echo yes); echo $?"),
    ("BASHPID: abrt sub", "(kill -ABRT $BASHPID; echo no); echo $?"),
    ("BASHPID: basic in a script and on stdin", "cat > s <<'END_S'\n(kill $BASHPID; echo no); echo alive $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("BASHPID: cmdsub in a script and on stdin", "cat > s <<'END_S'\nx=$(echo a; kill $BASHPID; echo no); echo \"$x alive $?\"\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("BASHPID: nested in a script and on stdin", "cat > s <<'END_S'\n( (kill $BASHPID; echo no); echo in $?; kill $BASHPID; echo no); echo out $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("BASHPID: exit trap in sub in a script and on stdin", "cat > s <<'END_S'\n(trap 'echo bye $?' EXIT; kill $BASHPID; echo no); echo alive $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def quitCases : List (String × String) :=
  [ ("QUIT: subshell", "(kill -QUIT $BASHPID; echo a); echo $?"),
    ("QUIT: cmdsub", "x=$(kill -QUIT $BASHPID; echo c); echo \"$x\" $?"),
    ("QUIT: stage", "(kill -QUIT $BASHPID; echo d) | cat; echo ${PIPESTATUS[*]}"),
    ("QUIT: child mask", "env grep SigIgn /proc/self/status; (env grep SigIgn /proc/self/status); x=$(env grep SigIgn /proc/self/status); echo $x; env grep SigIgn /proc/self/status | cat; exec env grep SigIgn /proc/self/status"),
    ("QUIT: child mask bg", "env grep SigIgn /proc/self/status & wait"),
    ("QUIT: child mask with traps", "trap 'echo T' TERM; env grep Sig[IB] /proc/self/status; trap '' QUIT; env grep SigIgn /proc/self/status; (env grep SigIgn /proc/self/status; :); trap - QUIT; env grep SigIgn /proc/self/status; echo x"),
    ("QUIT: trap sub", "trap 'echo Q' QUIT; (kill -QUIT $BASHPID; echo k); echo $?"),
    ("QUIT: external dies", "env sleep 5 & kill -QUIT $!; kill $!; wait $!; echo $?"),
    ("QUIT: return", "f() { (return 5; echo no); echo $?; x=$(return 6); echo $?; (return 7) | cat; echo ${PIPESTATUS[0]}; (return 8) & wait $!; echo $?; (trap 'echo e $?' EXIT; return 9); echo $?; }; f"),
    ("QUIT: self in a script and on stdin", "cat > s <<'END_S'\nkill -QUIT $$; echo b $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("QUIT: subshell in a script and on stdin", "cat > s <<'END_S'\n(kill -QUIT $BASHPID; echo a); echo $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("QUIT: bg in a script and on stdin", "cat > s <<'END_S'\n{ kill -QUIT $BASHPID; echo e; } & wait $!; echo $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def nameCases : List (String × String) :=
  [ ("$0: plain -c", "ln -s $(readlink /proc/$$/exe) xsh; ./xsh -c 'echo $0; f() { echo $0; }; f; (echo $0); echo $(echo $0) ${0##*/} ${#0} ${@:0:1}'; PATH=$PWD:$PATH; xsh -c 'echo $0'; $PWD/xsh -c '[ $0 = $PWD/xsh ]; echo $?'"),
    ("$0: name after the command", "b=$(readlink /proc/$$/exe); $b -c 'echo \"$0|$*|$#\"' name a b; $b -c 'echo \"$0|$#\"' name; $b -c 'echo \"[$0]\"' ''; $b -c 'echo \"$0|$*\"' -- a; $b -uc 'echo \"$0|$*\"' n x"),
    ("$0: script", "b=$(readlink /proc/$$/exe); echo 'echo \"$0|$*\"; f() { echo \"f $0\"; }; f x; . ./l q; echo \"$0|$*\"' > s; echo 'echo \"src $0|$*\"' > l; $b ./s A; $b s; $b $PWD/s | sed \"s#$PWD#D#\"; $b -e s B"),
    ("$0: shebang", "b=$(readlink /proc/$$/exe); { echo \"#!$b\"; echo 'echo \"$0|$*\"'; } > h.sh; chmod +x h.sh; ./h.sh a; PATH=$PWD:$PATH; h.sh | sed \"s#$PWD#D#\""),
    ("$0: sourced under -c", "echo 'echo \"$0|$*\"' > l; b=$(readlink /proc/$$/exe); $b -c '. ./l q; echo \"$0|$*\"' nm z"),
    ("$0: stdin", "ln -s $(readlink /proc/$$/exe) xsh; echo 'echo \"$0|$*\"' | ./xsh; echo 'echo \"$0|$*\"' | ./xsh -s a b; echo 'echo \"$0|$*\"' | ./xsh -s -- a b"),
    ("$0: login", "ln -s $(readlink /proc/$$/exe) xsh; env -a zed ./xsh -c 'echo $0'"),
    ("$0: trap and eval", "ln -s $(readlink /proc/$$/exe) xsh; ./xsh -c 'trap \"echo \\$0\" EXIT; eval \"echo \\$0\"; echo x | { read z; echo $0; }; echo $0 & wait'") ]

def printfCases : List (String × String) :=
  [ ("printf -v: basic", "printf -v x 'a%sb\\n' 1 2; echo \"[$x] $?\"; printf -v x plain; echo \"$x\""),
    ("printf -v: glued", "printf -vx '%s' hi; echo $x; printf -v x -- '%s-' a b; echo $x"),
    ("printf -v: array elem", "a=(1 2 3); printf -v 'a[1]' '%03d' 7; echo \"${a[*]}\"; i=2; printf -v 'a[i]' z; printf -v \"a[$i+2]\" y; printf -v 'a[-1]' last; echo \"${a[*]} ${!a[*]}\""),
    ("printf -v: new array", "printf -v 'n[3]' q; echo ${#n[*]} ${!n[*]} ${n[3]}; printf -v b[0] w; echo $b"),
    ("printf -v: dollar index", "i=2; printf -v 'a[$i]' z; echo ${!a[*]}; printf -v 'a[$((i+1))]' z; echo ${!a[*]}"),
    ("printf -v: assoc", "declare -A m; printf -v 'm[k one]' v1; printf -v 'm[$x]' v2; k=kk; printf -v \"m[$k]\" v3; echo ${#m[*]} \"${m[k one]}\" \"${m[kk]}\"; for q in \"${!m[@]}\"; do echo \"$q\"; done | sort"),
    ("printf -v: scalar of array", "a=(1 2 3); printf -v a zero; echo ${a[*]}; declare -A m; printf -v m zero; echo ${m[0]}"),
    ("printf -v: integer", "declare -i n; printf -v n '3+4'; echo $n; printf -v n '%d' 5; echo $n"),
    ("printf -v: readonly", "readonly r=1; printf -v r x; echo $? $r; echo after"),
    ("printf -v: readonly elem", "readonly a=(1); printf -v 'a[0]' x; echo $? ${a[0]}; echo after"),
    ("printf -v: bad name", "printf -v 1x a; echo $?; printf -v 'a b' x; echo $?; printf -v '' x; echo $?; printf -v 'x[' y; echo $?; printf -v 'x[]' y; echo $?"),
    ("printf -v: no format", "printf -v x; echo $?; printf; echo $?; printf -v; echo $?"),
    ("printf -v: bad arith index", "printf -v 'a[1/0]' x; echo same $?\necho next $? ${#a[*]}"),
    ("printf -v: at index", "printf -v 'a[@]' x; echo $? ${#a[*]}"),
    ("printf -v: neg index", "printf -v 'a[-1]' x; echo $? ${#a[*]}"),
    ("printf -v: local", "f() { local v; printf -v v in; echo $v; printf -v g out; }; v=1; f; echo $v $g"),
    ("printf -v: nameref", "declare -n r=t; printf -v r hey; echo $t"),
    ("printf -v: export kept", "export e=1; printf -v e 2; sh -c 'echo $e'"),
    ("printf -v: status", "printf -v x '%d' abc; echo $? \"[$x]\"; printf -v x '%d' 12abc; echo $? \"[$x]\""),
    ("printf -v: formats", "printf -v x '%5.1f|%x|%-4s|%c|%%|%b' 3.14159 255 ab xyz 'a\\tb'; echo \"$x\""),
    ("printf -v: newlines kept", "printf -v x 'a\\n\\n'; echo \"[$x]\"; printf -v x '%s\\n' 1 2 3; echo \"[$x]\""),
    ("printf -v: nul", "printf -v x 'a\\0b'; echo \"[$x]\" ${#x}"),
    ("printf -v: empty", "x=1; printf -v x ''; echo \"[$x]\"; printf -v x '%s'; echo \"[$x]\""),
    ("printf -v: q", "printf -v x '%q ' 'a b' \"it's\" $'n\\nl' ''; echo \"$x\"; eval \"set -- $x\"; echo $# \"$1\" \"$2\" \"$3\""),
    ("printf -v: T", "printf -v y '%(%Y)T' -1; [ $y = $(date +%Y) ]; echo $?; printf -v y '%(%F %T)T|%s' 86400 z; echo \"$y\"; printf -v y '%(%Y)T'; [ $y = $(date +%Y) ]; echo $?"),
    ("printf -v: special vars", "printf -v IFS ,; set -- a b; echo \"$*\""),
    ("printf -v: in subshell", "x=0; (printf -v x 1; echo $x); echo $x; printf 5 | { printf -v x 2; echo $x; }; echo $x; y=$(printf -v x 3; echo $x); echo $y $x"),
    ("printf -v: loop", "for i in 1 2 3; do printf -v \"v$i\" '%s' $((i*i)); done; echo $v1 $v2 $v3"),
    ("printf -v: redirect", "printf -v x hi > f; echo \"$x\" $(wc -c < f)"),
    ("printf -v: long", "s=$(printf '%5000s' x); printf -v l '%s%s' \"$s\" \"$s\"; echo ${#l}"),
    ("printf -v: unicode", "printf -v x '%s\\u00e9' é; echo \"$x\" ${#x}"),
    ("printf -v: raw bytes", "printf -v x '\\377'; printf %s \"$x\" | od -An -tx1"),
    ("printf -v: dashdash", "printf -- '-%s\\n' a; printf -x a; echo $?; printf - ; echo; printf -- -v x y; echo"),
    ("printf -v: nounset idx", "set -u; printf -v 'a[nope]' x; echo $?"),
    ("printf -v: PWD of a moved start", "b=$(readlink /proc/$$/exe); mkdir d; ln -s d l; env -C d $b -c 'echo ${PWD##*/}; sh -c \"echo \\${PWD##*/}\"; [ $PWD = $(pwd) ]; echo $?'; env -u PWD $b -c '[ $PWD = $(pwd) ]; echo $?; env | grep -c ^PWD='; PWD=/nope $b -c '[ $PWD = $(pwd) ]; echo $?'; cd l; $b -c 'echo ${PWD##*/}'"),
    ("printf -v: basic in a script and on stdin", "cat > s <<'END_S'\nprintf -v x 'a%sb\\n' 1 2; echo \"[$x] $?\"; printf -v x plain; echo \"$x\"\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("printf -v: array elem in a script and on stdin", "cat > s <<'END_S'\na=(1 2 3); printf -v 'a[1]' '%03d' 7; echo \"${a[*]}\"; i=2; printf -v 'a[i]' z; printf -v \"a[$i+2]\" y; printf -v 'a[-1]' last; echo \"${a[*]} ${!a[*]}\"\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("printf -v: bad arith index in a script and on stdin", "cat > s <<'END_S'\nprintf -v 'a[1/0]' x; echo same $?\necho next $? ${#a[*]}\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def quoteCases : List (String × String) :=
  [ ("printf: q", "printf '%q\\n' 'a b' \"it's\" '' 'x$y' 'a~' '~a' 'é' 'a;b' '#a' 'a#' 'a=b' '{a,b}' '!x' 'a%b' 'a,b' 'a:b' 'a@b' 'a^b' 'a+b' '\\'"),
    ("printf: q ctl", "printf '%q\\n' $'a\\nb' $'a\\tb' $'\\e[0m' $'\\x01'"),
    ("printf: T", "printf '%(%Y)T\\n' 0; printf '%(%s)T\\n' 5"),
    ("printf: T now", "[ \"$(printf '%(%Y)T' -1)\" = \"$(date +%Y)\" ]; echo $?"),
    ("printf: usage", "printf; echo $?; printf -- '%s\\n' a; printf '-x\\n'; echo $?"),
    ("printf: q more", "printf '%q\\n' 'a=~b' 'a:~b' '~' 'a`b' 'a\"b' 'a|b&c<d>e' 'a*b?c[d]' $'\\177' $'a\\\\\\nb' \"a'\nb\" $'é\\n' $'\\a\\b\\v\\f\\r' 'x-_./y' $'\\xff'"),
    ("printf: q width", "printf '%10q|%-10q|%.3q|\\n' 'a b' 'a b' 'abcdef'"),
    ("printf: T more", "printf '%(%d)T %s\\n' 0 a 86400 b; printf '[%10(%Y)T]\\n' 0; printf '%()T\\n' 0 | wc -c; TZ=UTC printf '%(%H)T\\n' 0; export TZ=Asia/Tokyo; printf '%(%H)T\\n' 0; printf '%(%Y)T\\n' abc; echo $?") ]

def allexportCases : List (String × String) :=
  [ ("allexport: basic", "set -a; x=1; sh -c 'echo \"[$x]\"'; set +a; y=2; x=3; sh -c 'echo \"[$x][$y]\"'"),
    ("allexport: flags", "echo $-; set -a; echo $-; set +a; echo $-; set -eu; set -a; echo $-; set -f -x; echo $- 2>/dev/null; set +x +f; echo $-; set -T -E; echo $-"),
    ("allexport: o name", "set -o allexport; x=1; sh -c 'echo \"[$x]\"'; case $- in *a*) echo on;; esac; set +o allexport; y=1; sh -c 'echo \"[$y]\"'; case $- in *a*) ;; *) echo off;; esac"),
    ("allexport: prior vars", "x=1; set -a; sh -c 'echo \"[$x]\"'; x=2; sh -c 'echo \"[$x]\"'; y+=q; sh -c 'echo \"[$y]\"'"),
    ("allexport: after off keeps", "set -a; x=1; set +a; x=2; sh -c 'echo \"[$x]\"'; unset x; x=5; sh -c 'echo \"[$x]\"'"),
    ("allexport: subshell", "set -a; (x=1; sh -c 'echo \"[$x]\"'; echo $- ; set +a; y=1; sh -c 'echo \"[$y]\"'); z=1; sh -c 'echo \"[$z][$x]\"'; v=$(w=2; sh -c 'echo $w'); echo $v; (q=1; echo x | sh -c 'echo $q')"),
    ("allexport: subshell on only", "(set -a; x=1; sh -c 'echo \"[$x]\"'); x=2; sh -c 'echo \"[$x]\"'; case $- in *a*) echo leaked;; esac"),
    ("allexport: function", "f() { x=1; local l=2; sh -c 'echo \"[$x][$l]\"'; }; set -a; f; sh -c 'echo \"[$x][$l]\"'; g() { set +a; }; g; y=1; sh -c 'echo \"[$y]\"'"),
    ("allexport: function turns on", "f() { set -a; }; f; x=1; sh -c 'echo \"[$x]\"'"),
    ("allexport: function defs", "set -a; f() { echo hi; }; env | grep -c 'BASH_FUNC_f'; bash -c 'f'"),
    ("allexport: for read getopts", "set -a; for i in 1; do sh -c 'echo \"[$i]\"'; done; read r <<< rr; sh -c 'echo \"[$r]\"'; : ${d:=dd}; sh -c 'echo \"[$d]\"'; ((n=5)); sh -c 'echo \"[$n]\"'; printf -v p pp; sh -c 'echo \"[$p]\"'; getopts ab o -a; sh -c 'echo \"[$o][$OPTIND]\"'; let m=3; sh -c 'echo \"[$m]\"'; declare k=1; sh -c 'echo \"[$k]\"'"),
    ("allexport: declare readonly", "set -a; readonly r=1; sh -c 'echo \"[$r]\"'; declare -i n=1+1; sh -c 'echo \"[$n]\"'; a=(1 2); sh -c 'echo \"[$a]\"'"),
    ("allexport: source env", "printf 'A=1\\nB=\"two words\"\\n# c\\nC=$A$B\\n' > e; set -a; . ./e; set +a; sh -c 'echo \"[$A][$B][$C]\"'"),
    ("allexport: source env oneline", "printf 'A=1\\n' > e; set -o allexport; source e; set +o allexport; env | grep ^A="),
    ("allexport: eval", "set -a; eval 'x=1'; sh -c 'echo \"[$x]\"'"),
    ("allexport: local restore", "x=0; f() { local x=1; sh -c 'echo \"[$x]\"'; }; set -a; f; echo $x; sh -c 'echo \"[$x]\"'"),
    ("allexport: declare -p", "set -a; x=1; declare -p x; export -p | grep -c ' x='"),
    ("allexport: minus", "set -a; set -- a b; echo $# $-; set - c; echo $#"),
    ("allexport: combined", "set -ae; x=1; sh -c 'echo \"[$x]\"'; false; echo no"),
    ("allexport: nested leash flags", "set -a; x=1; $SELF -c 'echo \"[$x]\"; case $- in *a*) echo a;; esac'"),
    ("allexport: invocation", "$SELF -a -c 'x=1; sh -c \"echo [\\$x]\"; echo $-'; $SELF -ac 'echo $-'; $SELF -ec 'echo $-'; $SELF -uc 'echo $-'"),
    ("allexport: set o list", "set -a; set -o | grep allexport; set +a; set -o | grep allexport; set +o | grep allexport"),
    ("allexport: pipeline", "set -a; x=1 | true; { y=2; sh -c 'echo \"[$y]\"'; } | cat; echo a | { read z; sh -c 'echo \"[$z]\"'; }"),
    ("allexport: arith forms", "set -a; for ((i=0;i<1;i++)); do sh -c 'echo \"[$i]\"'; done; x=1; ((x++)); sh -c 'echo \"[$x]\"'; echo $((q=4)); sh -c 'echo \"[$q]\"'"),
    ("allexport: trap", "set -a; trap 'x=9; sh -c \"echo [\\$x]\"' EXIT; :"),
    ("allexport: export forms", "export x=1; export -p | grep 'x='; f() { echo ff; }; export -f f; echo $?; bash -c 'f'; export -n x; echo $?; sh -c 'echo \"[$x]\"'; echo $x"),
    ("allexport: basic in a script and on stdin", "cat > s <<'END_S'\nset -a; x=1; sh -c 'echo \"[$x]\"'; set +a; y=2; x=3; sh -c 'echo \"[$x][$y]\"'\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def subscriptCases : List (String × String) :=
  [ ("subscript: lena", "echo ${#a[1/0]}; echo same $?\necho next $?"),
    ("subscript: lena forms2", "unset a; echo \"${#a[1/0]}\" $?; x=${#a[1/0]}; echo $x; echo $((${#a[1/0]}+1)); [ ${#a[1/0]} = 0 ]; echo $?"),
    ("subscript: lena sub", "(echo ${#a[1/0]}; echo in); echo $?; x=$(echo ${#a[1/0]}); echo \"$x\""),
    ("subscript: nounset", "set -u; echo ${#a[1/0]}; echo $?"),
    ("subscript: nounset 2", "set -u; echo ${#a[0]}; echo $?"),
    ("subscript: nounset 3", "set -u; echo ${#a[@]}; echo $?"),
    ("subscript: side effect", "i=1; echo ${#a[i++]} $i; a=(1 2 3); echo ${#a[i++]} $i"),
    ("subscript: subst in idx", "echo ${#a[$(echo 1 >&2; echo 1/0)]}; echo $?"),
    ("subscript: scalar neg", "a=xyz; echo ${#a[0]} ${#a[1]}; echo $?; echo ${#a[-1]}; echo $?"),
    ("subscript: neg set", "a=(1 22); echo ${#a[-1]}; echo ${#a[-5]}; echo $?"),
    ("subscript: condv", "[[ -v a[1/0] ]]; echo $?\necho next $?"),
    ("subscript: condv set", "a=(1 2); [[ -v a[1/0] ]]; echo $?\necho next $?"),
    ("subscript: condv forms", "a=(1 2); [[ -v a[1] ]]; echo $?; [[ -v a[5] ]]; echo $?; i=1; [[ -v a[i] ]]; echo $?; [[ -v a[$i-1] ]]; echo $?; [[ -v a ]]; echo $?; [[ -v a[@] ]]; echo $?; [[ -v b[@] ]]; echo $?; [[ -v a[-1] ]]; echo $?; [[ -v nope ]]; echo $?; [ -v a[1] ]; echo $?; test -v 'a[9]'; echo $?; b=(); [[ -v b ]]; echo $?; c=([3]=1); [[ -v c ]]; echo $?; s=1; [[ -v s[0] ]]; echo $?; [[ -v s[1] ]]; echo $?"),
    ("subscript: condv test", "a=(1 2); [ -v 'a[1/0]' ]; echo $?\necho next $?"),
    ("subscript: condv assoc", "declare -A m=([k]=1 [a b]=2); [[ -v m[k] ]]; echo $?; [[ -v m[z] ]]; echo $?; [[ -v m ]]; echo $?; k='a b'; [[ -v m[$k] ]]; echo $?; [[ -v m[@] ]]; echo $?"),
    ("subscript: condv unset scalar", "a=x; [[ -v a[1/0] ]]; echo $?"),
    ("subscript: condv pos", "set -- a; [[ -v 1 ]]; echo $?; [[ -v 2 ]]; echo $?; [[ -v @ ]]; echo $?"),
    ("subscript: u1", "set -u; a=xyz; echo ${#a[0]}; echo $?\necho next $?"),
    ("subscript: u4", "set -u; echo ${#a[0]}; echo $?\necho next $?"),
    ("subscript: u5", "set -u; echo ${#a[@]}; echo $?\necho next $?"),
    ("subscript: u6", "set -u; a=xyz; echo ${#a[@]}; echo $?\necho next $?"),
    ("subscript: neg1", "a=(1 22); echo ${#a[-5]}; echo $?\necho next $?"),
    ("subscript: neg2", "a=xy; echo ${#a[-1]}; echo $?\necho next $?"),
    ("subscript: nref unset", "declare -n r=zz; echo ${#r[1/0]} ${#r[@]}"),
    ("subscript: v at scalar", "b=x; [[ -v b[@] ]]; echo $?; [[ -v b[0] ]]; echo $?; [[ -v b[1] ]]; echo $?; [[ -v b[*] ]]; echo $?"),
    ("subscript: v elem0", "a=([1]=x); [[ -v a ]]; echo $?; [[ -v a[1] ]]; echo $?; [[ -v 'a[1]' ]]; echo $?; declare -A m=([0]=z); [[ -v m ]]; echo $?"),
    ("subscript: v nested", "a=(1 0 5); b=(2); [[ -v a[b[0]] ]]; echo $?; [[ -v a[a[1]+7] ]]; echo $?"),
    ("subscript: v side", "a=(1 2); i=0; [[ -v a[i++] ]]; echo $? $i; test -v 'a[i++]'; echo $? $i"),
    ("subscript: v dollar", "f() { [[ -v 1 ]]; echo $?; [[ -v 0 ]]; echo $?; [[ -v 3 ]]; echo $?; }; f a b"),
    ("subscript: v if", "a=(1); if [[ -v a[1/0] ]]; then echo y; else echo n; fi; echo same\necho next $?"),
    ("subscript: v sub", "([[ -v a[1/0] ]]; echo in); echo $?"),
    ("subscript: lena in a script and on stdin", "cat > s <<'END_S'\necho ${#a[1/0]}; echo same $?\necho next $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("subscript: condv in a script and on stdin", "cat > s <<'END_S'\n[[ -v a[1/0] ]]; echo $?\necho next $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def smallCases : List (String × String) :=
  [ ("small: hd nounset", "set -u; cat <<E\na $nope b\nE\necho same $?\necho next"),
    ("small: hd nounset external", "set -u; env cat <<E\n$nope\nE\necho $?"),
    ("small: hd question", "cat <<E\n${nope:?msg}\nE\necho same $?\necho next"),
    ("small: herestr nounset", "set -u; cat <<< $nope; echo same $?\necho next"),
    ("small: hd groups", "set -u; { cat <<E; echo in $?; }; echo g $?\n$nope\nE\nwhile :; do cat <<E; echo w $?; break; done\n$nope\nE\n: <<E\n$nope\nE\necho colon $?\nE2() { cat <<E; }\n$nope\nE\nE2; echo f $?\nif cat <<E; then echo y; else echo n $?; fi\n$nope\nE\n{ echo q; } <<E\n$nope\nE\necho grp $?\n(echo q) <<E\n$nope\nE\necho sub $?\ncat <<E | cat\n$nope\nE\necho pipe ${PIPESTATUS[@]}\nE2 <<E\n$nope\nE\necho fr $?\nread x <<E\n$nope\nE\necho rd $?"),
    ("small: hd in sub", "set -u; (cat <<E\n$nope\nE\necho s $?); x=$(cat <<E\n$nope\nE\necho t $?); echo $x; f() { cat <<< $nope; echo h $?; }; f"),
    ("small: hd pos", "set -u; cat <<E\n$1\nE\necho $?"),
    ("small: hd pos builtin", "set -u; : <<E\n$1\nE\necho $?"),
    ("small: old arith more", "a=(1 2 3); i=1; echo ${a[$[i+1]]} $(( $[1+1]*2 )) ${x:-$[4+4]} \"q$[a[0]+1]q\" $[ $(echo 5) + `echo 6` ]; case 3 in $[1+2]) echo m;; esac; [[ 4 == $[2+2] ]]; echo $?"),
    ("small: old arith edge", "echo \"$[1+1]$[2+2]\" $[1<2 ? 7 : 8] $[(1+2)*3]; for x in $[1+1] b; do echo $x; done; echo $[]; x=$[ i=5 ]; echo $x $i"),
    ("small: old arith unterminated", "echo a; echo $[1+2"),
    ("small: export int", "declare -i n; export n=1+1; echo $n; declare -u u; export u=ab; echo $u; readonly u; declare -i k=1; k+=4; readonly k=2+3; echo $k"),
    ("small: plus i", "declare -i n=1; declare +i n; n=1+1; echo $n; f() { declare -i m=2; local +i m; m=1+1; echo $m; }; f"),
    ("small: int arr", "declare -ai a=(1+1 2); a[3]=2*3; declare -p a; a+=(1+5); echo ${a[@]}"),
    ("small: ref case", "declare -u u; declare -n r=u; r=abc; echo $u; r+=d; echo $r"),
    ("small: prefix in fn", "declare -i n=1; f() { n=1+1; echo $n; }; n=5 f; echo $n; n=3+3; echo $n; declare -u u=q; g() { u=lo; echo $u; }; u=z g; u=k; echo $u"),
    ("small: declare -u", "declare -u x=abc; echo $x; x=def; echo $x; x+=gh; echo $x; declare -p x; declare +u x; x=low; echo $x; declare -l y=ABC; echo $y; y+=DEF; echo $y; declare -p y"),
    ("small: declare -u unset", "declare -u x; x=abc; echo $x; declare -l x; echo $x; x=ABC; echo $x; declare -p x"),
    ("small: declare -u existing", "x=abc; declare -u x; echo $x; x=$x; echo $x"),
    ("small: declare both", "declare -ul x=aBc; echo $x; declare -p x; declare -u y=aB; declare -l y; y=aB; echo $y; declare -p y"),
    ("small: declare -u array", "declare -u a=(ab cd); echo ${a[*]}; a+=(ef); a[1]=zz; echo ${a[*]}; a[3]+=q; echo ${a[*]}; declare -au b=(x y); echo ${b[*]}; declare -p b"),
    ("small: declare -u assoc", "declare -Au m=([k]=v); m[j]=w; echo ${m[k]} ${m[j]}; declare -p m | tr ' ' '\\n' | sort"),
    ("small: declare -u read for printf", "declare -u x; read x <<< hello; echo $x; for x in a b; do echo $x; done; printf -v x %s pv; echo $x; x=pre env | grep ^x=; getopts a x -a; echo $x; mapfile -t x <<< mm; echo ${x[0]}"),
    ("small: declare -u local", "f() { local -u l=abc; echo $l; l=q; echo $l; }; f; l=low; echo $l; g() { declare -l z=ABC; echo $z; }; g; z=UP; echo $z"),
    ("small: declare -u global in fn", "declare -u g=a; f() { g=xx; echo $g; local g=yy; echo $g; }; f; echo $g; g=zz; echo $g"),
    ("small: declare -u flags", "declare -ux e=abc; sh -c 'echo $e'; declare -p e; declare -ur r=abc; echo $r; declare -p r; declare -iu n=1+1; echo $n; declare -p n; export -n e; declare -p e"),
    ("small: declare -u unicode", "declare -u x=éß; echo $x; declare -l y=ÉA; echo $y"),
    ("small: declare -u unset clears", "declare -u x=a; unset x; x=b; echo $x; declare -i n=1; unset n; n=1+1; echo $n"),
    ("small: int local", "f() { local -i n=1+1; echo $n; }; f; n=1+1; echo $n; declare -i k=2; g() { local k=1+1; echo $k; }; g; k=3+3; echo $k"),
    ("small: typeset local -l", "typeset -u t=abc; echo $t; x=ABC; declare -l low=$x; echo \"$low\""),
    ("small: declare default expansion", "declare -u x; echo ${x:=abc} $x; ((x=5)); echo $x"),
    ("small: export -n", "export x=1; export -n x; sh -c 'echo \"[$x]\"'; echo $x; export x; sh -c 'echo \"[$x]\"'; export -n x=5; echo $x; sh -c 'echo \"[$x]\"'; echo $?"),
    ("small: export -n many", "export a=1 b=2 c=3; export -n a b; sh -c 'echo \"[$a$b$c]\"'; export -n nope; echo $?; export -n 1x; echo $?"),
    ("small: export -n path", "export -n HOME; sh -c 'echo \"[${HOME-gone}]\"'; [ -n \"$HOME\" ]; echo $?"),
    ("small: export -n in function", "export x=1; f() { export -n x; }; f; sh -c 'echo \"[$x]\"'; echo $x; (export x); sh -c 'echo \"[$x]\"'"),
    ("small: export later", "export x; x=1; sh -c 'echo \"[$x]\"'; declare -x y; y=2; sh -c 'echo \"[$y]\"'; export z; unset z; z=1; sh -c 'echo \"[$z]\"'; export w; sh -c 'echo \"[${w-unset}]\"'"),
    ("small: export -p", "export q=1; export -p | grep ' q='; export | grep ' q='; export -p q; echo $?; export -x q; echo $?; export -- d=1; sh -c 'echo $d'; export v='a\"b$c'; export -p | grep ' v='; export e1; export -p | grep ' e1'"),
    ("small: export -f", "f() { echo \"in f $1\"; }; export -f f; bash -c 'f 1'; $SELF -c 'f 2'; export -nf f; bash -c 'f 3' 2>/dev/null; echo $?; export -f nof; echo $?; export -f f; unset -f f; bash -c f 2>/dev/null; echo $?"),
    ("small: export -f multi", "g() { local a=1\nif [ $a = 1 ]; then echo \"multi\nline\"; fi; }; export -f g; bash -c g; bash -c 'bash -c g'; h() (echo sub); export -f h; bash -c h; g() { echo new; }; bash -c g; printf 'a\\nb\\n' | xargs -n1 bash -c 'g \"$0\"'"),
    ("small: export arr", "export a=(1 2); echo ${a[*]}; declare +x x; x=1; export x; declare +x x; sh -c 'echo \"[$x]\"'; echo $x"),
    ("small: old arith", "echo $[1+2] $[ 3 * 4 ] \"$[2**3]\"; x=4; echo $[x+1] $[$x+1] a$[1]b; y=$[x*x]; echo $y; echo '$[1+1]' \\$[1+1]"),
    ("small: old arith nested", "a=(5 6 7); echo $[a[1]+1] $[ $[1+1] * 2 ] $[$((1+1))+1] $[${#a[@]}] $[ (1+2)*3 ] $[1?2:3]; echo $[]; echo \"x$[ ]y\""),
    ("small: old arith error", "echo $[1/0]; echo same\necho next $?"),
    ("small: old arith heredoc", "cat <<E\n$[1+1] $[ 2*3 ]\nE\necho ${x:-$[1+4]}; case $[1+1] in 2) echo two;; esac; [[ $[2] == 2 ]] && echo ok"),
    ("small: old arith dollar bracket plain", "echo a$ [b] '$['; echo $[ 1 +\n2 ]"),
    ("small: FUNCNAME in function", "f() { echo $FUNCNAME ${FUNCNAME[0]} ${#FUNCNAME[@]}; g; }; g() { echo ${FUNCNAME[0]} ${FUNCNAME[1]} \"${FUNCNAME[*]}\"; }; f; echo \"[$FUNCNAME]\" ${#FUNCNAME[@]}"),
    ("small: FUNCNAME trap", "f() { trap 'echo \"t $FUNCNAME ${FUNCNAME[*]}\"' EXIT; exit 3; }; f"),
    ("small: FUNCNAME trap sig", "trap 'echo \"t [$FUNCNAME]\"' USR1; f() { kill -USR1 $$; echo in; }; f; kill -USR1 $$"),
    ("small: FUNCNAME trap ERR", "set -E; trap 'echo \"e [${FUNCNAME[*]}]\"' ERR; f() { false; }; f; false"),
    ("small: FUNCNAME trap RETURN", "f() { trap 'echo \"r $FUNCNAME\"; trap - RETURN' RETURN; echo in; }; f; echo done"),
    ("small: FUNCNAME trap handler fn", "h() { echo \"h ${FUNCNAME[*]}\"; }; trap h EXIT; f() { exit 2; }; f"),
    ("small: FUNCNAME sub", "f() { (echo $FUNCNAME); echo $(echo $FUNCNAME); echo x | { read a; echo $FUNCNAME; }; }; f"),
    ("small: FUNCNAME source", "echo 'echo \"s ${FUNCNAME[*]}\"' > l; . ./l; f() { . ./l; }; f"),
    ("small: FUNCNAME log idiom", "log() { echo \"${FUNCNAME[1]}: $1\"; }; work() { log hi; }; work; f() { echo \"${FUNCNAME:-none}\"; }; f; echo \"${FUNCNAME:-none}\"; set -u; echo \"${FUNCNAME[0]:-main}\""),
    ("small: FUNCNAME assign", "FUNCNAME=x; echo \"[$FUNCNAME]\"; f() { FUNCNAME=y; echo $FUNCNAME; }; f"),
    ("small: hd nounset", "set -u; cat <<E\na $nope b\nE\necho same $?\necho next"),
    ("small: hd nounset external", "set -u; env cat <<E\n$nope\nE\necho $?"),
    ("small: hd question", "cat <<E\n${nope:?msg}\nE\necho same $?\necho next"),
    ("small: herestr nounset", "set -u; cat <<< $nope; echo same $?\necho next"),
    ("small: int prefix assign inside", "declare -i n=1; f() { n+=1; echo $n; }; n+=5 f; echo $n; n=7 f; echo $n"),
    ("small: upper prefix", "declare -u u=a; u=bc sh -c 'echo $u'; f() { echo $u; }; u=bc f; u+=d f"),
    ("small: fn main", "f() { echo \"${FUNCNAME[*]}|${#FUNCNAME[@]}|$FUNCNAME\"; }; f; echo \"[${FUNCNAME[*]}]\"; (f); x=$(f); echo $x; f | cat"),
    ("small: fn source", "echo 'echo \"src ${FUNCNAME[*]}|$FUNCNAME\"; g() { echo \"g ${FUNCNAME[*]}\"; }; g' > l; . ./l; f() { . ./l; }; f; g"),
    ("small: fn eval", "f() { eval 'echo ${FUNCNAME[*]}'; command echo $FUNCNAME; }; f"),
    ("small: fn recursive", "f() { [ $1 = 0 ] && { echo ${FUNCNAME[@]}; return; }; f $(($1-1)); }; f 3; f() { echo ${FUNCNAME[1]:-top}; }; f"),
    ("small: fn set u", "set -u; echo \"${FUNCNAME[1]:-x}\"; f() { echo ${FUNCNAME[0]}; }; f; echo $FUNCNAME; echo no"),
    ("small: fn return trap", "set -T; f() { :; }; trap 'echo \"r $FUNCNAME\"' RETURN; f"),
    ("small: fn err trap", "set -E; trap 'echo \"e ${FUNCNAME[0]:-none}\"' ERR; f() { false; }; f; false"),
    ("small: fn local", "f() { local v=${FUNCNAME[0]}; echo $v; }; f; echo ${!FUNCNAME[@]}"),
    ("small: fn set list", "f() { [[ -v FUNCNAME ]]; echo $?; echo \"${!FUNCNAME[@]}\"; for x in \"${FUNCNAME[@]}\"; do echo \"<$x>\"; done; }; f; [[ -v FUNCNAME ]]; echo $?"),
    ("small: old arith in a script and on stdin", "cat > s <<'END_S'\necho $[1+2] $[ 3 * 4 ] \"$[2**3]\"; x=4; echo $[x+1] $[$x+1] a$[1]b; y=$[x*x]; echo $y; echo '$[1+1]' \\$[1+1]\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("small: hd groups in a script and on stdin", "cat > s <<'END_S'\nset -u; { cat <<E; echo in $?; }; echo g $?\n$nope\nE\nwhile :; do cat <<E; echo w $?; break; done\n$nope\nE\n: <<E\n$nope\nE\necho colon $?\nE2() { cat <<E; }\n$nope\nE\nE2; echo f $?\nif cat <<E; then echo y; else echo n $?; fi\n$nope\nE\n{ echo q; } <<E\n$nope\nE\necho grp $?\n(echo q) <<E\n$nope\nE\necho sub $?\ncat <<E | cat\n$nope\nE\necho pipe ${PIPESTATUS[@]}\nE2 <<E\n$nope\nE\necho fr $?\nread x <<E\n$nope\nE\necho rd $?\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("small: declare -u in a script and on stdin", "cat > s <<'END_S'\ndeclare -u x=abc; echo $x; x=def; echo $x; x+=gh; echo $x; declare -p x; declare +u x; x=low; echo $x; declare -l y=ABC; echo $y; y+=DEF; echo $y; declare -p y\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?"),
    ("small: fn source in a script and on stdin", "cat > s <<'END_S'\necho 'echo \"src ${FUNCNAME[*]}|$FUNCNAME\"; g() { echo \"g ${FUNCNAME[*]}\"; }; g' > l; . ./l; f() { . ./l; }; f; g\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def readSignalCases : List (String × String) :=
  [ ("read signal: read trapped", "trap 'echo t $?' TERM; trap 'echo bye $?' EXIT; (sleep 0.3; kill -TERM $$) & (exit 7); read x < <(sleep 1); echo r $?"),
    ("read signal: read trapped exit", "trap 'echo t $?; exit' TERM; (sleep 0.3; kill -TERM $$) & (exit 7); read x < <(sleep 1); echo r $?"),
    ("read signal: a pipe", "trap 'echo t $?' TERM; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$; sleep 0.3; echo hi > p) & (exit 7); read x <p; echo r $? $x"),
    ("read signal: b exit", "trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & (exit 7); read x <&3; echo r $?"),
    ("read signal: c trapped exit", "trap 'echo t $?; exit' TERM; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & (exit 7); read x <&3; echo r $?"),
    ("read signal: d both", "trap 'echo t $?; exit' TERM; trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & (exit 7); read x <&3; echo r $?"),
    ("read signal: e both noexit", "trap 'echo t $?' TERM; trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$; sleep 0.3; echo hi >&3) & (exit 7); read x <&3; echo r $? $x"),
    ("read signal: f fn", "trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & f() { (exit 7); read x; }; f <&3; echo r $?"),
    ("read signal: g group", "trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & { (exit 7); read x; } <&3; echo r $?"),
    ("read signal: h fn2", "trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & f() { (exit 7); read x <&3; }; f; echo r $?"),
    ("read signal: i if", "trap 'echo bye $?' EXIT; mkfifo p; exec 3<>p; (sleep 0.3; kill -TERM $$) & if (exit 7); read x <&3; then :; fi; echo r $?"),
    ("read signal: k trap procsub", "trap 'echo t $?' TERM; (sleep 0.3; kill -TERM $$) & cat < <(sleep 0.6; echo q); echo r $?"),
    ("read signal: p4", "trap 'echo t' TERM; read x < <(kill -TERM $$; sleep 0.2; echo q); echo $x; kill -TERM $$; echo r"),
    ("read signal: p5", "trap 'echo t' TERM; (sleep 0.3; kill -TERM $$) & read x < <(sleep 0.6; echo q); echo r $x") ]

def errexitCases : List (String × String) :=
  [ ("set -eu: named", "set -eu; echo $nope"),
    ("set -eu: question", "set -e; echo ${nope?m}"),
    ("set -eu: exit trap", "trap 'echo b $?' EXIT; set -eu; echo $nope"),
    ("set -eu: guarded", "set -eu; echo $nope || echo or $?"),
    ("set -eu: loop", "set -eu; for i in $nope; do :; done"),
    ("set -eu: group", "set -eu; { echo $nope; }"),
    ("set -eu: length", "set -eu; echo ${#a[0]}"),
    ("set -eu: without errexit", "set -u; echo $1"),
    ("set -eu: named in a script and on stdin", "cat > s <<'END_S'\nset -eu; echo $nope\nEND_S\nb=$(readlink /proc/$$/exe); $b ./s; echo $?; $b < s; echo $?") ]

def eachMode (script : String) : String :=
  "cat > s <<'END_S'\n" ++ script ++ "\nEND_S\nb=$(readlink /proc/$$/exe); " ++
    "timeout -s KILL 8 $b -c \"$(cat s)\"; echo c $?; timeout -s KILL 8 $b ./s; echo f $?; timeout -s KILL 8 $b < s; echo i $?"

def procSubCases : List (String × String) :=
  [ ("process substitution: endless loop", "head -n 1 <(while :; do echo y; done); echo $?"),
    ("process substitution: endless program", "head -n 1 <(yes); echo $?; sleep 0.4; ps -A -o args= | grep -cx 'yes'"),
    ("process substitution: last command", "head -n 1 <(yes last)"),
    ("process substitution: follows a file", "echo a > log; head -n 1 <(tail -f log); echo $?"),
    ("process substitution: read with a timeout", "read -t 1 x < <(sleep 3); echo $?; read -t 0.3 x < <(printf ab; sleep 1); echo \"$? $x\""),
    ("process substitution: read timeout forms", "echo a | { sleep 0.1; read -t 0 x; echo \"$? [$x]\"; read x; echo $x; }; sleep 0.4 | { read -t 0 x; echo $?; }; for t in abc -1 1.5x; do read -t $t x <<< a; echo $?; done 2>/dev/null; read -t1 x <<< a; echo $x; read -rt .5 x <<< b; echo $x; while read -t 0.3 l; do echo $l; done < <(echo a; sleep 0.1; echo b; sleep 1; echo c)"),
    ("process substitution: output as it is written", "while read -r a; do echo $a; [ $a = 2 ] && break; done < <(echo 1; echo 2; sleep 60)"),
    ("process substitution: silent inner command stays", "true <(sleep 71); echo $?; ps -A -o args= | grep -cx 'sleep 71'; kill $!; wait $!; echo $?"),
    ("process substitution: inner command after the outer", "true <(sleep 0.3; /bin/echo x; echo $? > o); sleep 0.6; cat o; true <(sleep 0.2; echo x); wait $!; echo $?"),
    ("process substitution: no zombies", "for i in 1 2 3; do head -n 1 <(yes) > o; done; cat <(echo a); sleep 0.3; ps --ppid $$ -o stat= | grep -c Z; cat <(echo b); sh -c 'sleep 0.3; ps --ppid '$$' -o stat= | grep -c Z'"),
    ("process substitution: no zombies while reading", "true <(sleep 0.1); (sleep 0.4; ps --ppid $$ -o stat= | grep -c Z > o) & read x < <(sleep 0.7); cat o"),
    ("process substitution: output side", "echo hi > >(cat); wait $!; echo $?; tee >(cat > o; echo end >> o) > /dev/null <<< x; sleep 0.3; cat o; echo hi | tee >(cat > a) >(cat > b) > /dev/null; sleep 0.3; cat a b"),
    ("process substitution: output side is not waited for", "echo a > >(sleep 72); echo $?; ps -A -o args= | grep -cx 'sleep 72'; kill $!"),
    ("process substitution: output side leaves the last job number", ": & p=$!; seq 10 > >(cat > t; mv t o); [ \"$!\" = \"$p\" ]; echo $?; for i in {1..500}; do [ -e o ] && break; sleep 0.02; done; cat o"),
    ("process substitution: output reader ends early", "seq 100000 > >(true); echo $?; yes > >(head -n 1); echo $?"),
    ("process substitution: builtin output reader ends early", "while echo a; do :; done > >(head -n 1); echo after"),
    ("process substitution: output through exec", "exec 3> >(cat > o); echo a >&3; echo b >&3; exec 3>&-; wait $!; echo $?; cat o; exec > >(sed s/^/x/); echo c; exec >&2; wait $!"),
    ("process substitution: several endless", "paste <(yes a) <(yes b) <(yes c) | head -n 2; sleep 0.4; ps -A -o args= | grep -cx 'yes [abc]'"),
    ("process substitution: nested endless", "head -n 1 <(cat <(yes deep)); sleep 0.4; ps -A -o args= | grep -cx 'yes deep'"),
    ("process substitution: loop leaves early", "while read -r a; do echo $a; break; done < <(yes q); f() { while read a; do return 5; done < <(yes q); }; f; echo $?; sleep 0.4; ps -A -o args= | grep -cx 'yes q'"),
    ("process substitution: redirected bodies", "for i in 1 2; do read a; echo $a; done < <(yes q); { read a; read b; echo $a $b; } < <(yes q); (read a; echo $a) < <(yes q); if read a; then echo $a; fi < <(yes q)"),
    ("process substitution: mapfile stops", "mapfile -n 2 -t a < <(yes); echo ${#a[@]}"),
    ("process substitution: function path read on", "f() { read -r x < \"$1\"; read -r y < \"$1\"; echo $x $y; cat \"$1\"; }; f <(seq 4); sh -c 'read a < \"$0\"; read b < \"$0\"; echo $a $b' <(seq 2); p() { cat $1 $1; }; p <(echo once)"),
    ("process substitution: function outer", "f() { head -n 1 \"$1\"; echo more; }; f <(yes); echo $?; g() { cat <(cat $1); (cat $2) | tr a b; }; g <(echo a) <(echo a)"),
    ("process substitution: path", "echo <(true); echo <(true) <(true); echo >(true); echo a<(true)b; case <(true) in /dev/fd/*) echo dev;; esac; [ -p <(true) ]; echo $?"),
    ("process substitution: path in tests", "[[ -e <(true) ]]; echo $?; [[ <(true) == /dev/fd/* ]]; echo $?; [[ -p <(true) ]]; echo $?; [[ -p lines || -p nope ]]; echo $?; [[ a < b ]]; echo $?"),
    ("process substitution: path ends with an assignment", "x=<(echo a); cat $x 2>/dev/null; echo $?; a=(<(echo a) <(echo b)); cat \"${a[@]}\" 2>/dev/null; echo $?"),
    ("process substitution: for words", "for p in <(echo a) <(echo b); do cat $p; done; ls -l /proc/self/fd | awk '$9>9' | wc -l"),
    ("process substitution: exec input", "exec 3< <(yes e); read -r a <&3; echo $a; exec 3<&-; sleep 0.4; ps -A -o args= | grep -cx 'yes e'"),
    ("process substitution: pipeline", "cat <(yes p) | head -n 1; set -o pipefail; cat <(yes p) | head -n 1; echo $?; sleep 0.4; ps -A -o args= | grep -cx 'yes p'"),
    ("process substitution: background", "head -n 1 <(yes b) & wait $!; echo $?; sleep 0.4; ps -A -o args= | grep -cx 'yes b'"),
    ("process substitution: background kill", "cat <(sleep 73) & sleep 0.2; kill $!; wait $!; echo $?; ps -A -o args= | grep -c '^cat /dev/fd'; kill $(ps -A -o pid=,args= | awk '/ sleep 73$/{print $1}')"),
    ("process substitution: last process id", "a=$!; true <(true); [ \"$a\" = \"$!\" ]; echo $?; read x < <(echo $BASHPID); [ $x = $! ]; echo $?; cat <(echo $BASHPID > a) <(echo $BASHPID > b); [ $! = $(cat b) ]; echo $?"),
    ("process substitution: wait status", "cat <(echo a; exit 7); wait $!; echo $?; sleep 0.2; wait $!; echo $?; true <(exit 5); p=$!; true <(exit 6); wait $p; echo $?; wait $!; echo $?; wait; wait $! 2>/dev/null; echo $?"),
    ("process substitution: wait for the last one", "true <(sleep 74) <(sleep 0.2); wait; echo $?; ps -A -o args= | grep -cx 'sleep 74'; true <(sleep 0.2; exit 4); wait -n; echo $?; true <(sleep 0.2); jobs | wc -l; kill $(ps -A -o pid=,args= | awk '/ sleep 74$/{print $1}')"),
    ("process substitution: subshell status", "(true <(exit 3); wait $!; echo $?); f() { true <(exit 4); }; f; wait $!; echo $?; (echo a > >(sleep 0.1; cat); wait; echo w)"),
    ("process substitution: errexit", "set -e; read x < <(echo a; exit 3); echo $x; true <(exit 3); wait $!; echo no"),
    ("process substitution: substitution", "x=$(head -n 1 <(yes s)); echo $x; x=$(true <(sleep 75)); echo \"[$x]\"; kill $(ps -A -o pid=,args= | awk '/ sleep 75$/{print $1}'); x=$(echo hi > >(sleep 0.2; cat)); echo \"[$x]\"; sleep 0.4; ps -A -o args= | grep -cx 'yes s'"),
    ("process substitution: large output", "cat <(seq 200000) | tail -n 1; f() { wc -c < $1; }; f <(head -c 5000000 /dev/zero); true <(head -c 1000000 /dev/zero; echo $? > o); sleep 0.3; cat o; seq 100000 > >(wc -l > n); for i in {1..500}; do [ -s n ] && break; sleep 0.02; done; cat n"),
    ("process substitution: inner signals", "cat <(grep SigIgn /proc/self/status | cut -c 20-); true <(sleep 76); sleep 0.1; kill -INT $!; sleep 0.1; kill $!; wait $!; echo $?"),
    ("process substitution: failures leave nothing", "nocmd <(yes n) 2>/dev/null; echo $?; cat <(yes n) < /nonexistent 2>/dev/null; echo $?; sleep 0.4; ps -A -o args= | grep -cx 'yes n'"),
    ("process substitution: descriptors in other commands", "cat <(echo a); ls -l /proc/self/fd | awk '$9>9' | wc -l; exec 3< <(sleep 0.2); ls -l /proc/self/fd | awk '$9>9' | wc -l"),
    ("process substitution: many at once", "cat <(echo 1) <(echo 2) <(echo 3) <(echo 4) <(echo 5) <(echo 6) <(echo 7) <(echo 8) <(echo 9) <(echo 10) <(echo 11) <(echo 12) <(echo 13) <(echo 14) <(echo 15) <(echo 16) <(echo 17) <(echo 18) <(echo 19) <(echo 20) <(echo 21) <(echo 22) <(echo 23) <(echo 24) <(echo 25) <(echo 26) <(echo 27) <(echo 28) <(echo 29) <(echo 30) <(echo 31) <(echo 32) <(echo 33) <(echo 34) <(echo 35) <(echo 36) <(echo 37) <(echo 38) <(echo 39) <(echo 40) <(echo 41) <(echo 42) <(echo 43) <(echo 44) <(echo 45) <(echo 46) <(echo 47) <(echo 48) <(echo 49) <(echo 50) <(echo 51) <(echo 52) <(echo 53) <(echo 54) <(echo 55) <(echo 56) <(echo 57) <(echo 58) <(echo 59) <(echo 60) <(echo 61) <(echo 62) <(echo 63) <(echo 64) <(echo 65) <(echo 66) <(echo 67) <(echo 68) <(echo 69) <(echo 70) | wc -l"),
    ("process substitution: old statuses", ": <(exit 3); q=$!; i=0; while [ $i -lt 1100 ]; do : <(exit 4); i=$((i+1)); done; wait $q; echo $?; wait $!; echo $?; (wait $q; echo $?); wait; wait $q; echo $?"),
    ("process substitution: loop of 600", "n=$(ls /proc/$$/fd | wc -l); i=0; while [ $i -lt 600 ]; do read x < <(echo $i); echo $i > >(read y); i=$((i+1)); done; echo $x; [ $(ls /proc/$$/fd | wc -l) = $n ]; echo $?; sleep 0.3; ps --ppid $$ -o stat= | grep -c Z"),
    ("process substitution: exit trap", "trap \"head -n 1 <(yes)\" EXIT; echo a"),
    ("grep: a pattern with a newline is two patterns", "printf 'xa\\nyb\\nzc\\n' > f; grep $'a\\nb' f; echo $?; grep -F $'a\\nq' f; echo $?; grep -c $'q\\nb' f; echo $?"),
    ("permissions of files", "for m in 0 100 200 400 755; do printf 'echo ran\\n' > f$m; chmod $m f$m; [[ -r f$m ]]; echo $?; [[ -w f$m ]]; echo $?; [[ -x f$m ]]; echo $?; [ -x f$m ]; echo $?; done; ./f755; ./f200 2>/dev/null; echo $?; [[ -x none ]]; echo $?; [[ -r '' ]]; echo $?"),
    ("process substitution: exit inside", "while read a; do echo $a; exit 6; done < <(yes x)") ]

def keptCases : List (String × String) :=
  ([
    ("$(( ))", "echo $(((a=5) + 1/0)); echo same $a"),
    ("(( ))", "((a=5, 1/0)); echo same $a"),
    ("let", "let a=5 b=1/0; let 'a+=2, 1/0'; echo same $a"),
    ("(( )) || (( ))", "((a=4, 1/0)) || ((a+=10)); echo $a"),
    ("old arith", "echo $[(a=5)+1/0]"),
    ("quoted", "echo \"x$((a=5,1/0))\""),
    ("subscript", "echo ${v[(a=5)+1/0]}"),
    ("subscript default", "echo ${v[(a=5)+1/0]:-x}"),
    ("subscript length", "echo ${#v[(a=5)+1/0]}"),
    ("subscript assign", "v[(a=5)+1/0]=3"),
    ("subscript append", "v[(a=5)+1/0]+=3"),
    ("subscript in a list", "v=(7 [(a=5)+1/0]=3 8)"),
    ("subscript in an added list", "v+=([a=5]=4 [a=6,1/0]=5)"),
    ("negative subscript in a list", "v=(4 5 [-2]=9 6)"),
    ("subscript order", "((v[a=0]=1/0)); echo $a; ((v[a++]=a)); echo $a ${v[*]}"),
    ("substring", "echo ${s:(a=2)+1/0}"),
    ("substring length", "echo ${s:a=2:1/0}"),
    ("substring too short", "echo ${s:a=2:-9}"),
    ("substring out of range", "echo ${s:9:a=2} ${v[@]:3:a=3} ${v[@]:2:a=4}; echo $a"),
    ("substring of an unset name", "echo ${nope:a=5:1/0} ${nope[@]:a=6} ${v[7]:a=7}; echo $a"),
    ("scalar slice", "x=545; echo ${x[@]: -1:a=2}"),
    ("array slice", "echo ${v[@]:a=2:1/0}"),
    ("array slice, quoted", "echo \"${v[@]:a=2:-1}\""),
    ("parameter slice", "set -- x y z; echo ${@:a=2:1/0}"),
    ("for start", "for ((a=5,1/0; a<7; a++)); do echo $a; done"),
    ("for test", "for ((; a=5,1/0; a++)); do echo $a; done"),
    ("for step", "for ((i=0; i<2; a=7,1/0)); do echo $a; done"),
    ("declare -i", "declare -i b='(a=5)+1/0'; echo no\nb=2+3; echo $b"),
    ("declare -i later", "declare -i b=3; b='(a=5)+1/0'"),
    ("declare -i +=", "declare -i b=3; b+='(a=5)+1/0'"),
    ("declare -i own value", "declare -i a; a+='a=7,1/0'"),
    ("declare -i list", "declare -ai v; v=(1 '(a=5)+1/0' 3)"),
    ("declare -i element", "declare -ai v; v[a=2]+='(a=5)+1/0'"),
    ("declare -i bad element", "declare -ai v; v[-9]='a=5'"),
    ("export", "declare -i b; export b='(a=5)+1/0'; echo no"),
    ("readonly -i", "declare -i b; readonly b='(a=5)+1/0'; echo no"),
    ("before a command", "declare -i b=3; b+='(a=5)+1/0' true"),
    ("local -i", "f() { local -i b='(a=5)+1/0'; echo no; }; f"),
    ("read", "declare -i b; read c b <<< '4 (a=5)+1/0'; echo $c"),
    ("assigning default", "declare -i q; echo ${q:=(a=5)+1/0}"),
    ("[[ -eq ]]", "[[ 'a=5' -eq '(a+=2)+1/0' ]]; echo $a"),
    ("[[ -v ]]", "[[ -v 'v[(a=5)+1/0]' ]]"),
    ("test -v", "test -v 'v[(a=5)+1/0]'"),
    ("printf -v", "printf -v 'v[(a=5)+1/0]' x"),
    ("printf -v value", "declare -i b; printf -v b '(a=5)+1/0'"),
    ("unset", "unset 'v[a=1]' 'v[(a=5)+1/0]'"),
    ("unset bad element", "unset 'v[-9]' 'v[0]'; echo $?"),
    ("nested", "x='a=5,y'; y='(a=6)+1/0'; echo $((x))"),
    ("nested subscript", "x='(a=5)+1/0'; echo ${v[x]}"),
    ("readonly", "readonly r=2; ((a=5, r=3, a=9)); echo $? $a $r; let a=6 r=3 a=9; echo $? $a $r"),
    ("readonly same value", "readonly r=2; ((r=2, a=4)); echo $? $a"),
    ("readonly ++", "readonly r=2; ((a=5, r++, a=9)); ((a+=1, ++r)); ((a+=1, r+=1)); echo $? $a $r"),
    ("readonly element", "readonly -a r=(2 3); ((a=5, r[a=7]=3, a=9)); echo $? $a ${r[*]}"),
    ("readonly after an error", "readonly r=2; ((a=3, r+=1/0)); echo $? $a $r"),
    ("readonly nested", "readonly r=1; x='r=4,a=3'; ((a=2, x, a=6)); echo $a"),
    ("readonly name reference", "declare -n q=r; readonly r=1; ((a=4, q=2, a=5)); echo $a $r"),
    ("bad number", "((a=5, 08)); echo $a; ((a=6 08)); echo $a; ((a=7, 1 + 3#9)); echo $a"),
    ("bad character", "((a=5, @)); echo $a; ((a++ @)); echo $a; ((++a @)); echo $a"),
    ("missing value", "((a=5, )); echo $a; let 'a=6)'; echo $a; let '(a=7'; echo $a"),
    ("missing colon", "((a=5, 1 ? 2)); echo $a; ((1 ? a=6 : (b=3)+)); echo $a $b"),
    ("two values", "b='c=3'; ((a=5 6)); echo $a; ((a=6 b)); echo $a $c"),
    ("negative power", "((a=2, 2**-1)); echo $a; ((2**(a=-1))); echo $a"),
    ("own target", "((a/=0)); echo $a; ((a/=(a=0))); echo $a; ((a=5, a%=0)); echo $a; ((a+=(a=7)+1/0)); echo $a"),
    ("skipped", "((a=5, 0 && (a=6), 1 || (a=7), 1/0)); echo $a"),
    ("assignment to a value", "((a=5=3)); echo $a; b='c=4'; ((a=-b=3)); echo $a $b $c; ((c=2, a=1+c*=3)); echo $a $c"),
    ("step after a step", "b=5; ((a=--b--2)); echo $a $b; ((a=++b++)); echo $a $b; ((a=++b=3)); echo $a $b"),
    ("element", "((v[a=0]=7, 1/0)); echo $a ${v[*]}"),
    ("keyed element", "declare -A m=([k]=1); ((a=5, m[k]=4, 1/0)); echo ${m[k]}"),
    ("local", "f() { local a=2; ((a=5, 1/0)); echo $a; }; f"),
    ("subshell", "(echo $((a=5,1/0))); ( ((a=6, 1/0)); echo $a )"),
    ("command substitution", "b=$( ((a=5, 1/0)); echo $a ); echo $b"),
    ("pipeline", "((a=5, 1/0)) | cat; echo $((a=6,1/0)) & wait"),
    ("redirect", "echo no > $((a=5,1/0))"),
    ("redirect of a program", "cat <<< $((a=5,1/0))"),
    ("redirect of a subshell", "(echo no) > $((a=5,1/0))"),
    ("exit trap", "trap 'echo t $a' EXIT; set -u; ((a=5, nope)); echo no"),
    ("error trap", "trap 'echo e $a' ERR; ((a=5, 1/0))"),
    ("assignments", "b=$((a=3)) c=$((a=4,1/0)) d=$((a=5))"),
    ("environment", "export a; ((a=5, 1/0)); sh -c 'echo $a'")] : List (String × String)).map fun (name, line) =>
    ("kept: " ++ name, "a=1; v=(1 2 3); s=hello\n" ++ line ++ "\necho $? $a \"${v[*]}\" \"${!v[*]}\"")

def shown : String := "s() { printf \"%s:\" $#; printf \"[%s]\" \"$@\"; echo; }; "

def operatorCases : List (String × String) :=
  [ ("each: operator on each parameter", shown ++ "set -- a.c 'b d.c' ''; s \"${@%.c}\"; s ${@%.c}; s x\"${@%.c}\"y; s \"x${@%.c}y\"; s \"${@#a}\"; s \"${@##*.}\" \"${@%%.*}\"; set --; s \"${@%.c}\"; s x\"${@%.c}\"; s \"${*%.c}\""),
    ("each: operator on each array element", shown ++ "a=(a.c 'b d.c' ''); s \"${a[@]%.c}\"; s ${a[@]%.c}; s x\"${a[@]#a}\"y; s \"${a[@]##*.}\" \"${a[@]%%.*}\"; s \"${a[0]%.c}\" \"${a%.c}\"; a=(); s \"${a[@]%.c}\"; s \"${a[*]%.c}\""),
    ("each: operator on the values of a map", shown ++ "declare -A m=([k]='v w.c'); s \"${m[@]%.c}\"; s ${m[@]%.c}; s \"${m[*]%.c}\" \"${m[k]%.c}\" \"${m[@]^}\" \"${m[@]@Q}\""),
    ("each: joined list with an operator", shown ++ "set -- a.c 'b d.c'; a=(\"$@\"); s \"${*%.c}\" \"${a[*]%.c}\"; IFS=:; s \"${*%.c}\" \"${a[*]%.c}\" ${*%.c}; IFS=; s \"${*%.c}\" \"${a[*]#a}\"; IFS=-x; y=\"${*%.c}\"; s \"$y\" \"${a[*]^}\""),
    ("each: case of each element", shown ++ "set -- ab 'Cd e'; a=(\"$@\"); s \"${@^}\" \"${@^^}\" \"${@,}\" \"${@,,}\"; s \"${a[@]^^[bd]}\" ${a[@],,}; s \"${*^^}\""),
    ("each: replace in each element", shown ++ "set -- abab 'b a'; s \"${@/a/X}\" \"${@//a/X}\" \"${@/#a/X}\" \"${@/%b/X}\" \"${@//b}\"; s ${@/#/-} \"${@/%/!}\""),
    ("each: replace in array elements", shown ++ "a=(a.c 'b d.c' b); s \"${a[@]/b/X}\"; s \"${a[@]//[bc]/X}\" \"${a[*]/#/-}\" ${a[@]/%.c/ z}"),
    ("each: replace in one array element", shown ++ "b=(zxz qxq); i=1; s ${b[i]/x/y} ${b[0]//z} \"${b[i]/#q/a b}\" ${b[-1]/%q/!}; declare -A m=([k]=axa); s ${m[k]/x/y} \"${m[k]//a/b}\""),
    ("each: quote each element", shown ++ "set -- a \"b 'c\" ''; a=(\"$@\" $'d\\n'); s \"${@@Q}\"; s ${@@Q}; s \"${*@Q}\" \"${a[@]@Q}\" \"${a[3]@Q}\"; x=\"it's\"; s \"${x@Q}\" \"$unset${unset@Q}\""),
    ("each: change case and escapes by name", shown ++ "set -- 'aB c' 'x\\ty'; a=(\"$@\"); s \"${@@U}\" \"${@@L}\" \"${@@u}\" \"${@@E}\"; s \"${a[@]@U}\" \"${a[*]@E}\" \"${a[1]@E}\""),
    ("each: prompt text of each element", shown ++ "v='p q'; set -- '$v' '\\$v\\\\ \\101' 'x$(echo hi)'; s \"${@@P}\"; s ${@@P}; a=(\"$@\"); s \"${a[*]@P}\""),
    ("each: assignments that rebuild a variable", shown ++ "set -- a 'b c'; a=(\"$@\"); x=\"it's\"; declare -r x; declare -A m=([k]=v); s \"${@@A}\"; s \"${*@A}\" \"${a[*]@A}\" \"${x@A}\" \"${m[*]@A}\" \"${a[1]@A}\"; s \"${a[@]@A}\"; s \"$unset${unset@A}\""),
    ("each: attributes of each element", shown ++ "a=(1 2); declare -r r=1; declare -x e=2; declare -A m=([k]=v); s \"${a[@]@a}\" \"${r@a}\" \"${e@a}\" \"${m[@]@a}\" \"${a@a}\" \"${unset@a}\"; set -- 1 2; s \"${@@a}\""),
    ("each: operators in loops, arrays and redirects", shown ++ "a=('a 1' b1); for i in \"${a[@]%1}\"; do s \"$i\"; done; for i in ${a[@]%1}; do s \"$i\"; done; b=(x\"${a[@]%1}\"y ${a[@]#a}); s \"${b[@]}\"; set -- outx; echo hi > ${@%x}; cat < \"${@%x}\""),
    ("each: an operand is expanded once and in order", shown ++ "n=0; a=(xx xy xx); s \"${a[@]/$((n+=1))/$((n+=1))}\" $n; s \"${a[@]/x/$((n+=1))}\" $n; s \"${a[@]%$((n+=1))}\" $n; s \"${none[@]%$((n+=1))}\" $n; s \"${a[n-=5]%$((n+=1))}\" $n"),
    ("each: quoted characters in an operand are plain", shown ++ "x='a*b*c'; p='*'; s \"${x%\"*\"c}\" \"${x/\"*\"/Q}\" \"${x//'*'/Q}\" \"${x//\"$p\"/z}\" \"${x/$p/z}\" \"${x#a\\*}\"; a=('a*' 'b*'); s \"${a[@]%\"*\"}\"; x=$'a\\nb'; s \"${x//$'\\n'/ }\""),
    ("each: the match in a replacement", shown ++ "x=abc; r='<&>'; s \"${x/b/<&>}\" \"${x//?/&&}\" \"${x/b/\\&}\" \"${x/b/\"&\"}\" \"${x/b/$r}\" \"${x/b/\"$r\"}\"; a=(ab b); s \"${a[@]/b/[&]}\""),
    ("each: a slash as the pattern", shown ++ "x=/a/b; s \"${x////_}\" \"${x//\\//_}\" \"${x/\\//_}\" \"${x///}\" \"${x/#\\//_}\""),
    ("each: brace inside an expansion", shown ++ "x='a}b{c'; s \"${x#*{}\" \"${x%\\}*}\" \"${x:+{}}\""),
    ("each: a list with an operator as one string", shown ++ "a=(p.c 'q r.c' s); set -- \"${a[@]}\"; IFS=-; y=\"${a[@]%.c}\"; s \"$y\"; y=${@%.c}; s \"$y\"; y=${a[@]/p/z}; s \"$y\"; y=\"${@:2}\"; s \"$y\"; y=${@:2}; s \"$y\"; y=\"${a[*]@Q}\"; s \"$y\"; cat <<< \"${a[@]^}\"; case ${a[*]%.c} in 'p-q r-s') echo yes; esac"),
    ("each: declarations with control characters", shown ++ "a=($'x\\n' 'y\"$z' \"it's\"); s \"${a[@]@A}\"; declare -A m=([\"a b\"]=$'v\\t'); s \"${m[*]@A}\"; IFS=:; s \"${a[@]@A}\""),
    ("each: a letter that is no operator", shown ++ "echo a; if false; then echo \"${x@Z}\"; fi; echo b; x=1; echo \"${x@Z}\"; echo c"),
    ("slices joined with the first separator", shown ++ "a=(p 'q r' s); set -- \"${a[@]}\"; IFS=-; s \"${a[*]:1}\" \"${*:2}\" \"x${*:1:2}y\"; y=${*:2}; s \"$y\"; IFS=; s \"${*:2}\"; unset IFS; s \"${*:2}\""),
    ("single quotes in a quoted default", shown ++ "s \"${x:-'q r'}\" \"${x-a'b c'd}\" \"${x:-'}'}\" \"${x:-\"'\"}\" \"${x:-'\"q\"'}\" \"${x:-${z:-'k'}}\"; y=1; s \"${y:+'q r'}\" ${x:-'q r'}; s \"${x:='z w'}\" \"$x\""),
    ("backslashes in a quoted default", shown ++ "s \"${x:-a\\ b}\" \"${x:-\\a}\" \"${x:-\\$}\" \"${x:-\\}}\" \"${x:-\\\\}\" \"${x:-\\\"}\" ${x:-a\\ b}"),
    ("single quotes in a default in a here-document", shown ++ "cat <<END\n${x:-'q r'} ${x:-\"q r\"} ${x:-\\}}\nEND\n"),
    ("home directories as arguments", shown ++ "s ~ ~/x ~root ~root/x ~nosuchuser ~nosuchuser/x \"~\" \\~ ~\"root\" a~ ~root:x k=~/x k=a:~root; HOME=; s ~ ~/x; HOME=/h; s ~/x; unset HOME; s ~/x"),
    ("home directories in assignments", shown ++ "y=~root; s \"$y\"; y=a:~/b:~root/c:~nosuchuser; s \"$y\"; y=\"a\":~/b; s \"$y\"; y=a:\"~/b\"; s \"$y\"; y=a:\\~; s \"$y\"; export y=~/b:~; s \"$y\"; f() { local y=~/c; s \"$y\"; }; f; y=a; y+=:~/b; s \"$y\"; a[1]=q:~/z; s \"${a[@]}\"; y=c:~/d env | grep ^y="),
    ("home directories in defaults", shown ++ "y=${x:-~/b}; s \"$y\"; y=${x:-a:~root}; s \"$y\"; y=\"${x:-~/b}\"; s \"$y\"; s ${x:-~root/b} \"${x:-~root}\" ${x:-~nosuchuser} ${x:-a:~/b}; v=1; y=${v:+~}; s \"$y\"; s ${x:=~root}"),
    ("current and last directory", shown ++ "cd /; cd /usr; s ~+ ~+/x ~- ~-/x \"~+\"; y=~+:~-; s \"$y\" ${x:-~+}; unset OLDPWD; s ~-"),
    ("home directories in redirects", shown ++ "HOME=$PWD; echo hi > ~/out; cat < ~+/out; cat < ${x:-~/out}; cat < ~nosuchuser/out; echo $?"),
    ("empty last fields of read -a", shown ++ "for v in a:b:: a:b: a:b :: : '' a::b ':a: ' 'a: :'; do for i in : ' :'; do IFS=$i read -r -a r <<< \"$v\"; s \"${r[@]}\" \"${#r[@]}\"; done; done; IFS=: read -a r <<< 'a\\:b::'; s \"${r[@]}\"; read -r -a r <<< ' p  q '; s \"${r[@]}\""),
    ("read with named variables", shown ++ "for v in a:b a::b ' a : b ' ''; do IFS=' :' read -r p q <<< \"$v\"; s \"$p\" \"$q\"; IFS=: read p q t <<< \"$v\"; s \"$p\" \"$q\" \"$t\"; done"),
    ("names that start alike", shown ++ "pfa=1; pfb=2; s ${!pf@} \"${!pf@}\" \"${!pf*}\" \"${!nosuch@}\"; IFS=-; s \"${!pf*}\""),
    ("declared values are not split", shown ++ "f() { local b=$1 c=${1##*/} d=$(echo \"$1\"); s \"$b\" \"$c\" \"$d\"; }; f \"d d/s f.gz\"; export e=$*; declare g=${a[1]} h=${a[@]%c}; readonly r=x$g/y; typeset t+=$g; s \"$e\" \"$g\" \"$h\" \"$r\" \"$t\"; q='* *'; export w=$q; s \"$w\""),
    ("declared values after an assignment or with a redirect", shown ++ "v=\"p  q\"; Z=1 export x=$v; s \"$x\"; export y=~/m:$v:~/n 2>/dev/null; s \"${y#\"$HOME\"}\"; if declare z=$v; then s \"$z\"; fi; printf \"<%s>\" z=$v; export \"k=$v\" 2>/dev/null; s \"$k\""),
    ("echo: escapes", "echo -e \"a\\nb\\tc\" 'd\\\\e' \"\\x41\\x4g\\101\\0101\\0\" | od -c; echo -e 'x\\cy' z; echo; echo -e '\\u00e9\\U1F600 \\xc3\\xa9 \\q\\\"\\' \"\\'\"; echo -e a\\\\ b; echo -e"),
    ("echo: flags", "echo -n a; echo -ne \"b\\n\"; echo -n -e \"c\\td\"; echo -en \"\\n\"; echo -eE \"e\\n\"; echo -E -e \"f\\ng\"; echo -nx h; echo - i; echo -- j; echo k -e \"l\\n\"; echo -n; echo \"-e\" \"m\\n\"; v=\"-n q\"; echo $v; echo; echo \"a\\nb\""),
    ("unicode in a quoted string", "printf '%s|' $'\\u00e9' $'\\U0001F600x' $'\\u41g' $'\\u' $'\\Uzz' ") ]

def wholeTextCases : List (String × String) :=
  ([ ("false if", "if false; then :; touch WRONG; fi; @; ls; echo $?"),
    ("function that is only defined", "f() { :; touch WRONG; }; @; ls; f; ls"),
    ("false loop", "while false; do :; touch WRONG; done; @; ls"),
    ("group after a failed test", "[ -e no ] && { :; touch WRONG; }; @; ls"),
    ("inside a false if", "if false; then :; @; touch WRONG; fi; ls"),
    ("here-document", "cat <<X
@; b
@
X
echo end"),
    ("text that does not parse", "@; echo same line; if true; then echo no; done; echo no"),
    ("after a subshell", "(:; echo in; @); echo out; ls") ] : List (String × String)).flatMap fun (name, text) =>
    ["alias q=1", "unalias -a"].map fun cmd => (s!"{cmd}: {name}", text.replace "@" cmd)

def caseSubCases : List (String × String) :=
  [ ("case in a substitution: in an assignment", "E=$(case a in a) echo hit;; esac); echo $E"),
    ("case in a substitution: in quotes", "echo \"$(case a in a) echo hit;; esac)\"; echo \"$(case a in a) echo \"x $(case b in b) echo \"y)\";; esac)\";; esac) z\""),
    ("case in a substitution: in a loop", "E=$(for d in a b; do case $d in a) echo hit;; esac; done); echo $E; echo $(set -- 1; for x do case $x in 1) echo hit;; esac; done)"),
    ("case in a substitution: in <( )", "cat <(for d in a; do case $d in a) echo hit;; esac; done); cat < <(case a in (a) echo two;; esac)"),
    ("case in a substitution: in >( )", "echo x > >(case a in a) cat > out;; esac); sleep 0.3"),
    ("case in a substitution: in a subshell, a function and an array", "(case a in a) echo hit;; esac); f() { case $1 in a) echo \"$(case $1 in a) echo f;; esac)\";; esac; }; f a; b=($(case a in a) echo p q;; esac) z); echo ${#b[@]}; g() case a in a) echo g;; esac; echo $(g)"),
    ("case in a substitution: in a here-document", "cat <<X\n$(case a in a) echo hit;; esac)\nX"),
    ("case in a substitution: in a default and an index", "a=(1 2 3); echo ${u:-$(case a in a) echo hit;; esac)} ${a[$(case a in a) echo 1;; esac)]} ${u:+$(case a in a) echo no;; esac)}"),
    ("case in a substitution: the word as an argument", "echo $(echo case in a) $(for case in 1 2; do echo $case; done) $(a=(case esac in); echo ${a[@]}) $([[ case == case && ( case == case ) ]] && echo ok)"),
    ("case in a substitution: variables and files of that name", "case=1; esac=2; echo $(echo $case $esac; case=3; echo $case $((case+1))); : > case; : > esac; echo $(ls case; cat < case; echo esac)"),
    ("case in a substitution: the word in quotes", "echo $(echo \"case\" x 'esac'; \"case\" a 2>/dev/null; echo $?)"),
    ("case in a substitution: the word in a comment", "echo $(echo a # case a in a) b\necho c)"),
    ("case in a substitution: the word in a here-document", "echo $(cat <<X\ncase a in\nX\n); echo $(case a in a) cat <<X\nx ) y esac\nX\n;; esac)"),
    ("case in a substitution: nested", "echo $(case a in a) case b in b) echo hit;; esac;; esac) $(case a in a) case b in b) echo hit;; esac esac)"),
    ("case in a substitution: a substitution in the pattern", "echo $(case a in $(echo a)) echo hit;; esac) $(case a in $(case b in b) echo a;; esac)) echo hit;; esac)"),
    ("case in a substitution: (a) and a) mixed", "for i in a b c; do echo $(case $i in (a) echo 1;; b) echo 2;; (c) echo 3;; esac); done"),
    ("case in a substitution: a|b)", "echo $(case b in a|b) echo hit;; esac) $(case b in (a | b) echo hit;; esac) $(case a in a|esac) echo hit;; esac)"),
    ("case in a substitution: empty", "echo $(case a in esac)x $(case a in a) ;; esac)y $(case a in a) esac)z"),
    ("case in a substitution: newlines and comments", "x=$(case a # c )\n\n# d )\nin # e )\n\n# f )\na) # g )\n\necho hit # h )\n;; # i )\n# j )\nesac # k )\n); echo $x"),
    ("case in a substitution: beside arithmetic", "echo $((1+2)) $(case a in a) echo $((3+4)) $((1<<2));; esac) $(((case+1)*2)) $(((i=3)); case $i in 3) echo hit;; esac)"),
    ("case in a substitution: an alias of that name", "alias k=case; echo $(alias k) $(case a in a) echo hit;; esac)"),
    ("case in a substitution: unfinished input", "printf 'E=$(case a in a) echo hit\\n;; esac)\\necho got $E\\n' | $(readlink /proc/$$/exe)"),
    ("case in a substitution: unfinished at the end", "printf 'echo $(case a in a) echo hit\\n' > s; $(readlink /proc/$$/exe) s; echo $?"),
    ("case in a substitution: a mistake", "for t in 'echo hit)' 'echo hit;; esac esac)' 'a) echo hit;; esac)'; do printf 'echo $(case a in a) %s; echo after\\n' \"$t\" > s; $(readlink /proc/$$/exe) s; echo $?; done"),
    ("case in a substitution: a bracket, quote or word in another place", "echo $(echo ${u:-a)b}; echo c) $(echo $'a\\'b') $(cat <<<x\necho b) $(echo ${u:-; case b}; echo c)") ]

def aliasCases : List (String × String) := caseSubCases ++
  [ ("alias: list, show and remove", "alias q=\"echo hi\" r=2; alias; alias q; unalias q; alias; alias q; echo $?; unalias nope r; echo $?; alias; unalias -a; echo $?; unalias; echo $?"),
    ("alias: not used by a command text", "alias q=\"echo hi\"
q there 2>/dev/null; echo $?"),
    ("alias: output to a file", "alias q=1 > f; alias > g; cat f g; unalias nope 2> h; wc -l < h") ]

def placeCases : List (String × String) :=
  [ ("type: words for a name", "f() { :; }; type -t cd ls if f nope; echo $?; type -p cd; echo $?; type -P ls cd | grep -c /ls; type -P nope; echo $?; type -a -t echo | sort -u; echo() { :; }; type -ft echo; type -z x 2>/dev/null; command echo $?"),
    ("type: keywords, files and declare -F", "type if cd; echo 'echo hi' > x; type ./x 2>/dev/null; echo $?; chmod +x x; type -t ./x; type ./x; command -v if; f() { :; }; declare -F f; declare -F nof; echo $?"),
    ("place: LINENO in a command text", "echo $LINENO\necho $LINENO \\\n $LINENO\nf() {\n  echo $LINENO\n  echo \"$(echo $LINENO\n   echo $LINENO)\"\n}\nf\n\nf; echo $LINENO $((LINENO+1))\nif [ $LINENO = 13 ]; then echo y; fi\nfor i in $LINENO\ndo echo $i $LINENO; done\n(\necho $LINENO )\neval 'echo $LINENO\necho $LINENO'"),
    ("place: LINENO and names in scripts", "printf '%s\\n' 'echo $LINENO ${BASH_SOURCE[0]}' 'g() {' ' echo $LINENO ${BASH_SOURCE[@]} ${BASH_LINENO[@]} ${FUNCNAME[@]}' '}' > lib\nprintf '%s\\n' '. ./lib' 'f() {' '  g' '}' 'f' 'echo $LINENO \"${BASH_SOURCE[0]}\"' > main\nS=$(readlink /proc/$$/exe); $S ./main"),
    ("place: SECONDS and versions", "SECONDS=5; echo $SECONDS; sleep 1.1; echo $SECONDS $((SECONDS)); echo ${BASH_VERSINFO[0]} ${BASH_VERSION%%.*}; echo $SECONDS | wc -l"),
    ("place: names of the machine and user", "echo $UID $EUID $HOSTNAME $OSTYPE $HOSTTYPE $MACHTYPE; (( EUID == $(id -u) )) && echo same; echo $((EPOCHSECONDS / 1000)); echo $SHELLOPTS; [ -n \"$BASH\" ] && echo set"),
    ("place: RANDOM", "RANDOM=42; echo $RANDOM $RANDOM $((RANDOM)) $((RANDOM*32768+RANDOM)); a=(1 2 3); echo ${a[RANDOM%3]}; [ \"$(echo $RANDOM$RANDOM$RANDOM)\" != \"$(echo $RANDOM$RANDOM$RANDOM)\" ] && echo differ"),
    ("place: last argument", "mkdir -p x/y && cd $_ && basename \"$PWD\"; echo a b; echo \"$_\""),
    ("place: ERR trap names line and command", "set -E\ntrap 'echo \"err $LINENO $BASH_COMMAND $?\"' ERR\nf() { false\n}\nf\n[[ a == b ]]\ntrue | false\n:"),
    ("shopt: nocasematch", "shopt -s nocasematch; case ABC in a*) echo c;; *) echo n;; esac; [[ FOO == foo ]] && echo e; [[ FooBar =~ ^foo(b.*)$ ]] && echo \"${BASH_REMATCH[1]}\"; x=Hello; echo ${x/hel/J} ${x//L/_} ${x#h}; shopt -u nocasematch; [[ A == a ]] || echo off"),
    ("shopt: nocaseglob, failglob and names", "touch Foo.TXT foo2.txt; shopt -s nocaseglob; echo *.txt FOO2*; shopt -u nocaseglob; echo *.txt; shopt nocaseglob; shopt -s nope 2>/dev/null; echo $?; shopt -o nounset; shopt -so nounset; shopt -qo nounset; echo $?; set +u; shopt -s failglob; echo *.zip; echo no"),
    ("set -e is off inside a command substitution", "set -e; x=$(false; echo hi); echo \"$x\"; shopt -s inherit_errexit; x=$(false; echo hi); echo no"),
    ("slice of an associative array", "declare -A m=([a]=1 [b]=2 [c]=3); for o in 0 1 2 3 4 -1 -3 -4 -5; do echo \"$o\" \"${m[@]:$o}\" , \"${m[@]:$o:1}\" , ${m[*]:$o:2}; done"),
    ("nounset: array elements", "set -u; a=(1); declare -A m=([k]=1); for e in '${a[3]}' '${a[3]%x}' '${a[3]#x}' '${a[3]/a/b}' '${a[3]:1}' '${a[3]^}' '${a[3]@Q}' '${m[z]}' '${m[z]%x}' '${a[0]}' '${a[3]:-d}' '${a[3]+d}' '${#a[3]}' '${a[@]:5}'; do (eval \"echo \\\"$e\\\"\"; echo ran) 2>/dev/null; echo $?; done"),
    ("array element: assign and message operators", "a=(1); echo ${a[3]:=x} ${a[3]}; echo ${a[4]=y}; declare -p a; (echo ${a[7]:?gone}; echo no); echo $?"),
    ("trap DEBUG", "trap 'echo \"D:$BASH_COMMAND:$LINENO:$?\"' DEBUG\necho a\nfalse\nx=1\nfor i in 1 2; do echo $i; done\ncase x in x) echo c;; esac\n[[ a == a ]]\n(( 1 + 1 ))\nif true; then echo t; fi\nf() { echo in; }\nf\necho a | cat\n( echo sub )\ny=$(echo cs); echo $y\n{ echo g; }\ntrap - DEBUG\necho done"),
    ("trap DEBUG with functrace", "set -T; trap 'echo \"D:$BASH_COMMAND\"' DEBUG; f() { echo in; }; f; y=$(echo cs); echo $y"),
    ("redirect: read and write into a closed output", "echo x >&- <> n; echo $?; wc -c < n; echo y 1<> m; cat m; exec 4<> io; echo hi >&4; cat io"),
    ("empty bodies", "for t in 'if true; then fi' 'if true; then :; else fi' 'if ; then :; fi' 'while true; do done' 'for i in 1; do done' 'f() { }' '{ }' '( )' '; echo x' 'case x in x) ;; esac' 'case x in esac' 'x=$( )'; do (eval \"$t\") 2>/dev/null; echo $?; done") ]

def refusedCases : List (String × String) :=
  [ ("indirect: operators", "x=file.tar.gz; n=x; echo ${!n%.*} ${!n%%.*} ${!n#*.} \"${!n##*.}\" ${!n:-d} ${!n/a/b} ${!n//a/b} ${!n:2} ${!n:2:3} ${!n^^} ${!n^} ${!n@Q} ${!n:+y} \"${!n: -2}\"; n=u; echo \"${!n:-d}\" \"[${!n:+y}]\" \"[${!n%x}]\"; echo ${!n:=v} $u; (echo ${!n2:-a}; echo no); echo $?; n=zz; (echo ${!n:?gone}; echo no); echo $?"),
    ("indirect: array elements", "a=(\"p q\" r.s t); n='a[0]'; printf '[%s]' \"${!n}\" ${!n} \"${!n%q}\" ${!n/p/z} \"${!n:1}\" \"${!n^^}\"; n='a[1]'; echo ${!n%.*}; n='a[@]'; printf '[%s]' \"${!n}\" \"${!n%t}\"; i=2; n='a[i]'; echo ${!n:-d}; b=(x y); x=1.c; y=2.c; echo ${!b[1]%.c} ${!b%.c}; declare -A m=([k]=y); echo ${!m[k]%.c}; set -- p.q; n=1; echo ${!n%.q} ${!#}"),
    ("builtin", "cd() { builtin cd \"$@\" && builtin pwd; }; cd /; echo() { printf 'my:%s\\n' \"$*\"; }; builtin echo a; echo b; builtin; builtin -- true; builtin ls; printf '%s\\n' $?; builtin eval 'xx() { :; }'; type -t xx; x=5 builtin eval 'printf \"%s\\n\" $x'; builtin type -t cd; command builtin echo hi"),
    ("command: functions defined inside stay", "command eval 'zz() { echo zz; }'; zz; echo 'yy() { echo yy; }' > lib; command . ./lib; yy; command exec 3>out; echo hi >&3; exec 3>&-; cat out; (command exec echo replaced; echo no)"),
    ("declare: array elements", "x='1 2'; declare a[0]=$x b=3; declare -p a b; declare a[1]=\"b c\" a[3]=z a[1]+=d; declare -p a; i=5; declare a[$i]=$x a[i+1]=q; echo \"${a[5]}|${a[6]}\"; declare -i n[0]=1+2 n[0]+=4; echo ${n[0]}; declare -A m; declare m[k]=$x \"m[p q]=2\"; declare -p m; readonly r[1]=x; echo $?; export e[0]=x; echo $?; declare 'a[-9]=x'; echo $?"),
    ("local: array elements", "z=out; f() { local z[2]=x z[0]=q; echo \"${z[@]}\"; }; f; echo $z; g() { declare -g top[1]=t; typeset w[1]=v; echo ${w[1]}; }; g; echo \"${top[1]}[${w[1]}]\"; local a[0]=1; echo $?"),
    ("redirect: a closed descriptor to itself", "true 7>&7; echo $?; true 7<&7; echo $?; true >&- 1>&1; echo $?; true 7>&8; echo $?; { echo c; } 5>&5; echo b >&- 2>&1; echo $?"),
    ("alias -p and quotes", "alias ll='ls -l' q=\"it's\"; alias -p; alias; alias q; alias -p ll; alias -z; echo $?"),
    ("ulimit", "ulimit -a | wc -l; ulimit -S -s; ulimit -c 0; ulimit -c; ulimit -n 100; ulimit -n; ulimit -Hn; sh -c 'ulimit -n'; ulimit -Sn 50; ulimit -n; ulimit -Hn; ulimit -n 200; echo $?; ulimit -n abc; echo $?; ulimit -z; echo $?; (ulimit -n 20; ulimit -n); x=$(ulimit -n 30; ulimit -n); echo $x; ulimit -Sn hard; ulimit -n; ulimit -s 4096 -c; ulimit -f; ulimit"),
    ("hash", "hash -r; echo $?; hash cat; echo $?; hash nope; echo $?; hash cd; echo $?; hash cat nope && echo no; hash -t nope; echo $?; f() { :; }; hash f; echo $?"),
    ("disown", "sleep 0.2 & disown; echo $?; jobs; wait; echo $?; disown; echo $?; disown %3; echo $?; sleep 0.1 & disown -a; jobs; sleep 0.1 & disown $!; jobs; disown -x; echo $?"),
    ("caller", "printf '%s\\n' 'f() { caller 0; caller; caller 1; caller 2; echo $?; }' 'g() {' ' f' '}' 'g' 'caller; caller 0; echo $?; caller x; echo $?' > s.sh; S=$(readlink /proc/$$/exe); $S ./s.sh; caller; echo $?"),
    ("enable", "enable cd echo; echo $?; enable nope; echo $?; enable -n; enable | head -n 3; enable -s"),
    ("complete -W and compgen -W", "complete -W 'one two' foo; complete -p foo; complete -W \"a b\" x; complete -r foo; complete -p foo; echo $?; complete -p; compgen -W 'one two three' t; compgen -W 'a b' -- z; echo $?; R=($(compgen -W 'start stop go' -- st)); echo ${R[1]}"),
    ("declare -p: keys that need quotes", "declare -A m=(['a b']=1); declare -p m; m=(['q\"r$']=2); declare -p m") ]

def scriptCases : List (String × String) :=
  [ ("set -euo pipefail", "set -euo pipefail; echo $-; set -o | grep pipefail; false | true || echo pf; set +eo pipefail; false; echo go; set -o nope; echo $?; set -oe pipefail; echo $u; false; echo no"),
    ("set -e: functions in a condition", "set -e; f() { false; echo in; return 1; }; if f; then echo y; else echo n; fi; f && echo y2; ! f; f || echo or; while f; do :; done; g() { false; echo g2; }; x=$(g) || echo cs; echo \"[$x]\"; eval 'false; echo ev' || echo no; echo 'false; echo src' > l; . ./l || echo no; f; echo never"),
    ("set -e: ERR trap and functions", "trap 'echo E' ERR; set -e; f() { false; }; f || echo or; f; echo no"),
    ("IFS: saved and restored", "old=$IFS; IFS=,; x=a,b; echo $x; IFS=$old; x='1 2 3'; set -- $x; echo $#; printf '%q %s\\n' \"$IFS\" \"${IFS+set}\"; unset IFS; set -- $x; echo $#"),
    ("break, continue and return with nothing to leave", "break; echo $?; continue 2; echo $?; return; echo $?; return 5; echo $?; f() { break; echo in; }; for i in 1 2; do f; echo $i; done; for i in 1 2; do for j in 1 2; do break 5; done; done; echo $i$j; for i in 1; do break 0; echo no; done; echo $?; (return 3); echo $?"),
    ("number of arguments", "set -- a 'b c'; echo ${#@} ${#*} \"${#@}\"; f() { echo ${#@}; }; f; f 1 2 3; echo ${#1}"),
    ("translated strings", "echo $\"hi there\" x$\"y z\" \"$\" $; a=$\"b c\"; echo \"$a\"; case x in $\"x\") echo ok;; esac"),
    ("set -u: slices", "set -u; (echo \"${u:1}\"; echo no); echo $?; (echo ${u:0:1}; echo no); echo $?; x=abc; echo ${x:1} \"${@:1}\""),
    ("programs found on PATH replace the built-in ones", "mkdir bin; for c in ls cat grep wc head tail expr env clear; do printf '#!/bin/sh\\nprintf \"mock %s %%s\\\\n\" \"$*\"\\n' $c > bin/$c; chmod +x bin/$c; done; echo t > t; PATH=$PWD/bin:$PATH; ls; cat t; grep t t; wc -l t; head -1 t; tail -1 t; expr 1 + 1; env; clear; x=$(cat t); echo \"$x\""),
    ("scripts without a first line", "echo 'echo \"run $1 $0\"' > r; chmod +x r; ./r a; echo $?; (./r b); echo \"$(./r c)\"; ./r d | cat; : > e; chmod +x e; ./e; echo $?"),
    ("getopts: local OPTIND", "f() { local OPTIND o; while getopts 'ab:' o; do echo $o$OPTARG; done; shift $((OPTIND-1)); echo \"r:$*\"; }; f -a x; f -b 1 y; f -ab2 z; while getopts a o -a -a z; do echo $o $OPTIND; done"),
    ("array assignments in one line", "a=(1) b=(2 3); echo ${a[0]}${b[1]}; IFS=$'\\n' c=($(printf 'x y\\nz\\n')); echo ${#c[@]}; x=1 y=(2) z=3; echo $x${y[0]}$z; q[0]=1 q[1]=2; echo ${q[@]}"),
    ("cd and pwd: flags, - and CDPATH", "mkdir -p a/b; ln -s a/b l; cd l; [ \"$(pwd -P)\" = \"$PWD\" ]; echo $?; cd ..; cd -P l; echo ${PWD##*/}; cd - | grep -c /; cd -- a; echo ${PWD##*/}; cd ..; CDPATH=a; cd b | grep -c a/b; cd ''; echo $?; cd a b; echo $?; pwd -x; echo $?; unset HOME; cd; echo $?"),
    ("test: options and -a", "set -o noglob; [ -o noglob ]; echo $?; [[ -o errexit ]]; echo $?; test -o nope; echo $?; touch f; [ -a f ]; echo $?; [[ -a nof ]]; echo $?"),
    ("expr: strings", "expr abc : 'a\\(.\\)c'; expr length hello; expr 5 \\> 3; expr a = a; expr 1 - 1; echo $?; expr substr hello 2 3; expr 2 \\* 3; expr 1 +; echo $?"),
    ("trace: quotes", "exec 2>&1; set -x; echo 'a b' '' \"it's\" 'a;b' $'n\\nl'; x='p q'; [ a = 'b c' ]; y="),
    ("literal braces beside a redirect", "echo a {b} > out; echo {c} x{d} >> out; echo {e,f} > out2; cat out2"),
    ("place: first command in the background", "{ echo $LINENO $BASH_SUBSHELL; } & wait; (echo $LINENO $BASH_SUBSHELL) & wait; echo $BASH_SUBSHELL & wait; if true; then echo $BASH_SUBSHELL; fi & wait"),
    ("function names with dashes, dots and colons", "my-log() { echo \"${FUNCNAME[0]} $1\"; }; my-log 1; a.b() { echo ab; }; a.b; function x:y { echo xy; }; x:y; ns::fn() { echo ns; }; ns::fn; type -t my-log; unset -f my-log; my-log; echo $?"),
    ("indirect: a default on a reference", "k=hello; declare -n r=k; echo \"${!r:-d}\" \"${!r+set}\"; declare -n q=zz; echo \"${!q:-d}\" \"${!q}\""),
    ("read: a separator at the end of the last field", "for t in x:y: x:: x:y:z: 'x: y :' x: x::y: y; do IFS=: read a b <<< \"$t\"; IFS=: read c <<< \"$t\"; echo \"[$a][$b][$c]\"; done; IFS=': ' read a b <<< 'x y : '; echo \"[$b]\"; IFS=: read -r a b <<< 'x:y\\:'; echo \"[$b]\"; read a b <<< '  p  q  r  '; echo \"[$b]\""),
    ("set and wc: layout", "x='a b' y=c; set | grep '^[xy]='; printf 'a b\\nc\\n' > f; wc f; wc -lw f; wc -l f"),
    ("head: a name too long for any file", "x=$(printf '%0100000d' 0); echo hi > f; head -n 1 f \"$x\" f 2>/dev/null; echo $?"),
    ("head: the program on PATH runs", "unset LEASH_PROVEN; mkdir b; cp \"$(type -P bash)\" b/head; echo 'echo ran' > s; PATH=$PWD/b:$PATH; hash -r; head s"),
    ("POSIXLY_CORRECT: head", "exec 2>&1; printf 'a\\nb\\n' > f; head f -n 1; echo $?; POSIXLY_CORRECT=1 head f -n 1; echo $?; POSIXLY_CORRECT=; head f -n 1; echo $?; export POSIXLY_CORRECT; head f -n 1; echo $?; export -n POSIXLY_CORRECT; head f -n 1; echo $?"),
    ("POSIXLY_CORRECT: tail", "exec 2>&1; printf 'a\\nb\\n' > f; tail f -n 1; echo $?; POSIXLY_CORRECT=1 tail f -n 1; echo $?; POSIXLY_CORRECT=; tail f -n 1; echo $?; export POSIXLY_CORRECT; tail f -n 1; echo $?; export -n POSIXLY_CORRECT; tail f -n 1; echo $?"),
    ("POSIXLY_CORRECT: wc", "exec 2>&1; printf 'a\\nb\\n' > f; wc f -l; echo $?; POSIXLY_CORRECT=1 wc f -l; echo $?; POSIXLY_CORRECT=; wc f -l; echo $?; export POSIXLY_CORRECT; wc f -l; echo $?; export -n POSIXLY_CORRECT; wc f -l; echo $?"),
    ("POSIXLY_CORRECT: grep", "exec 2>&1; printf 'a\\nb\\n' > f; grep a f -c; echo $?; POSIXLY_CORRECT=1 grep a f -c; echo $?; POSIXLY_CORRECT=; grep a f -c; echo $?; export POSIXLY_CORRECT; grep a f -c; echo $?; export -n POSIXLY_CORRECT; grep a f -c; echo $?"),
    ("_POSIX2_VERSION: tail", "exec 2>&1; printf 'a\\nb\\n' > f; _POSIX2_VERSION=200112 tail f -1; echo $?; export _POSIX2_VERSION=199209; tail f -1; echo $?") ]

def restCases : List (String × String) :=
  [ ("an index is worked out again to assign a missing element", shown ++ "t() { printf t >&3; }; exec 3>&1; n=0; s \"${a[$((n++))]:=k}\" $n \"${!a[@]}\"; s ${a[$((n++))]:=k} $n; s \"${a[$(t; echo 7)]:=z}\" \"${!a[@]}\"; declare -A m; s \"${m[k$((n++))]=v}\" \"${!m[@]}\"; b=(x); s ${b[$((q++))]:=k} $q; for f in a b c; do s \"$f\" \"${c[$((i++))]:=old$i}\"; done; s \"${!c[@]}\""),
    ("an index in an assigned value", shown ++ "n=0; s ${a[$((n++))]=$((n+=5))} \"${!a[@]}\" $n; s ${b[$((n++))]=${b[$((n++))]=k}} \"${!b[@]}\" $n; declare -n r=c; s ${r[$((n++))]=k} \"${!c[@]}\" $n"),
    ("a special name refuses := before its word runs", shown ++ "t() { printf t >&3; }; exec 3>&1; n=0\ns \"${1:=$(t; echo new)}\" 2>/dev/null; echo no\ns ${3=$((n+=2))} 2>/dev/null\ns ${@:=$(t)} ${*:=$(t)} 2>/dev/null\ny=${2=$((n++))} 2>/dev/null\ns $n \"[$y]\"\nset -- ''\ncase a in ${*:=k}) ;; esac 2>/dev/null; echo no\ns ${1:=${u:=$((n++))}} 2>/dev/null\ns $n \"$u\""),
    ("a joined list with an operator next to a separate one", shown ++ "a=(1 '' 2); for i in ' ' : ''; do IFS=$i; set -- 'p r' q; s \"${*%r}/$@\" \"$@${*#p}\" \"${*:1}$@\" \"${*^}/${a[@]:9}\" \"${a[*]#1}${a[@]}\" \"${!a[*]}$@\" \"${u-${*^}$@}\" x\"${*/p/z}-$@\"y \"$*/$@\" \"${*%r}/${u-$*}\"; s ${u-\"${*#p}$@\"}; set -- '' ''; s \"$@${*#x}\" \"${*#x}$@\" \"$@${*#x}$@\"; for x in \"${*#x}$@\"; do echo \"<$x>\"; done; y=\"${*#x}$@\"; s \"$y\"; done"),
    ("loose characters in a default next to a list", shown ++ "for i in ' ' : = '~' ' :'; do IFS=$i; for v in '' p 'p q'; do set -- $v; s \"${u-a:b=c~d $@}\" \"${u-a\\ b$@}\" \"${u-a\\\\ b$@}\" \"${u-$@:}\" \"${u-:$@:}\" \"x${u-:$@}y\" \"${u-a:b}/$@\" \"a:b$@\" \"${u-a:b$*}\" \"${u-a\":\"b$@}\" \"${u-a\\:b$@}\"; done; done"),
    ("a stripped array with an empty separator", shown ++ "IFS=; a=(a.c 'b d.c' ''); s ${a[@]%.c}; s ${a[*]#a} \"${a[@]%.c}\" \"${a[*]%.c}\"; s x${a[@]%%.*}y; y=${a[@]%.c}; s \"$y\"; y=\"${a[@]%.c}\"; s \"$y\"; s ${1-${a[@]##b}}; for i in ${a[@]%.c}; do echo \"<$i>\"; done; set -- \"${a[@]}\"; s ${@%.c} ${*%.c}; s ${a[@]/c/d} ${a[@]^}; b=(); s ${b[@]%.c}"),
    ("blanks beside a quoted list in a default", shown ++ "b='x '; c=' x'; set -- p; s ${1:+\"$@\"$b}z; s \"\"${1:+$c\"$@\"}; s ${1:+$c\"$@\"$b}$b; s ${1:+$b}z; s ${1:+$b\"$@\"}; set --; s ${1-\"$@\"$b}z; s a${1-$b\"$@\"$b}z; s ${1-\"$@\"$@}; set -- 'a b' ' c'; s ${1+\"$@\": ${u-$@}}z; s ${1+\"$@\"$c$@}$c"),
    ("empty items beside a quoted list in a default", shown ++ "set -- '' ''; s v${u-$@\"$@\"}; s ${u-$@\"$@\"}z; s v${u-\"$@\"$@}z; s \"\"${u-$*\"$@\"} \"$@\"; a=(c d '' ''); set --; s ${1-${a[@]}\"$@\"}; s ${1-${a[@]}}; IFS=:; s ${1-${a[@]}\"$@\"}z"),
    ("a joined list in a default with an empty separator", shown ++ "IFS=; set -- '' a b; y=${1:-$*}; s \"$y\"; y=${u:-x${*#q}}; s \"$y\"; y=${u:-\"$*\"}; s \"$y\"; y=\"${u:-$*}\"; s \"$y\"; y=${v:=$*}; s \"$y\" \"$v\"; s @${1:-${*#}} @${1:-${*:1}} @${1:-$*}; set -- a b; case 'a b' in ${u:-$*}) echo yes;; esac; [[ ab == ${u:-$*} ]]; echo $?"),
    ("a list assigned inside a default", shown ++ "IFS=:; a=(b: c); s ${1-${u=\"${a[@]}\"x}} \"$u\"; unset -v u; s ${u=\"${a[@]}\"x}; unset u; s ${1-${u=b:x}}; unset u; s ${1-${u=${a[0]-\"$@\"}${a[1]}}}; set -- '' ' q'; unset u; s ${1+${u=${@#z}}} \"$u\""),
    ("a case pattern takes the first item of a quoted list", shown ++ "b=(p a); for w in p a 'p a' xpy xp xpa; do set -- p a; case $w in \"$@\") echo \"1 $w\";; x\"$@\"y) echo \"2 $w\";; ${u-\"${b[@]}\"z}) echo \"3 $w\";; \"$*\") echo \"4 $w\";; x\"${@:2}\"*) echo \"5 $w\";; esac; case $w in $@) echo \"6 $w\";; esac; done; set -- '' p; case '' in \"$@\") echo yes;; esac; set --; case '' in \"$@\") echo yes;; esac; set -- 'p*' p; case pz in \"$@\") echo no;; esac; [[ p == \"$@\" ]]; echo $?; case a in \"$@\"$(echo r >> out)) ;; esac; cat out"),
    ("a brace is expanded before the name in front of it", shown ++ "f=F f_old=OLD fa=A fb=B; s $f{,_old} ${f}{,_old} \"$f\"{,_old} $f{_old,}x; s $f{a..b} $f{1,2} $1{2,3} {$f,x}_old {x,$f}_old {${f},x}_old $f{x}y $f,a $f}a; s \"$f{,_old}\" x$f{,_old}y$f{,_old} $f{,'_old'} $f{a,b}{b,c}; for i in $f{,_old}; do s $i; done; b=($f{,_old}); s \"${b[@]}\"; x=$f{a,b}; s \"$x\""),
    ("a bare dollar at the end stops the splitting", shown ++ "v='a b' e=; s $v$; s $v$ $v; s $/$v$ x$v$. $v$/$v \"$v\"$ $v'$' $v\\$; s ${v}$ ${u:-$v}$ $(echo c d)$ `echo c d`$; set -- 'p r' q; s $@$ $*$ \"$@\"$; for i in $v$; do s \"$i\"; done; b=($v$); s \"${b[@]}\"; touch 'z$'; v='*'; s $v$; IFS=:; v=a:b; s $v$ $v"),
    ("an alias value from a variable is one word", shown ++ "x='a b=c'; alias y=$x; alias y; alias a 2>/dev/null; echo $?; alias q=$x r=\"$x\" t=$(echo 1 2); alias q r t; alias 'k'=$x 2>/dev/null; alias k; alias k=p{1,2}$x 2>/dev/null; alias k"),
    ("a home folder after = is kept when a brace cuts the word", shown ++ "HOME=/h; s if=~/{x,y} if=~/x if=~/{x} ~/{x,y} x=a:~{,/b} {~/a,~}/b ~{,/x} --x=~/{a,b}; export if=~/{x,y}; s \"$if\"; b=(~/{p,q} x=~/{p,q}); s \"${b[@]}\"; declare k{1,2}=~/x; s \"$k1\" \"$k2\"; b=~/{p,q}; s \"$b\""),
    ("quotes inside a quoted default open the brace", shown ++ "s \"${u:-\"{a,b}\"}\" \"${u:-{a,b}}\" ${u:-\"{a,b}\"} \"x${u:-\"{a,b}\"}y\"; s \"${u-\"p{a,b}q\"}r\" \"${u-\"{a..c}\"}\" \"${u:-\"{a,b}\"}${u:-\"{c,d}\"}\" \"${u:-x\"{a,b}\"z}\"{1,2}; v=k; s \"${v:-\"{a,b}\"}\" \"${v#\"{a,b}\"}\"; y=\"${u:-\"{a,b}\"}\"; s \"$y\"; v='{x}'; s \"${v#\"{\"}${v%\"}\"}\""),
    ("a pattern from a variable may start with # or %", shown ++ "x='a#a' y='#a'; s ${x/$y/Z} \"${x/$y/Z}\" \"${x/\"$y\"/Z}\" ${x//$y/Z} ${x/\\#a/Z} ${x/#$y/Z} ${x/%$y/Z}; y='%a'; s ${x/$y/Z} \"${x/$y/Z}\" ${x/\"$y\"/Z}; y='#'; s ${x/$y/Z} ${x/$y*/Z} ${x/${y}a/Z} ${x/$(echo '#a')/Z}; x='100%' y='%'; s \"${x/$y/ pct}\" \"${x/\"$y\"/ pct}\" \"${x//$y/ pct}\"; x=('a#a' '#ab') y='#a'; s \"${x[@]/$y/Z}\""),
    ("text after a home folder and a colon stays as written", shown ++ "HOME=/h; x=1; s ~:$x ~/$x ~:~ ~:\"$x\" ~: a:~:$x ~:$x/$x ~:${x} ~:x$x-y; s ~:a\\ b ~:$(echo) ~:$((1+1))/$x ~nosuch:$x; b=~:$x; s \"$b\"; for i in ~:$x; do s \"$i\"; done; export k=~:$x; s \"$k\""),
    ("a bad name does not stop the names after it", "exec 2>/dev/null; export k=1 a% k=2; echo $k $?; declare p=1 a% p=2; echo $p $?; f() { local l=1 a% m=2; echo $l $m $?; }; f; export a%b=1 n=3; echo $n $?; export -n q=1 a% v=2; echo $q $v $?; readonly r=1 a% w=2; echo $r $w $?; export r=2 x=3; echo $r $x $?; declare r=2 y=4; echo $r $y $?; readonly r=2 z=5; echo $r $z $?; declare -i i=1+1 a% j=2+2; echo $i $j $?; export k={'a b',}$k; echo \"$k\" $?"),
    ("a command in a pattern inside a default runs as often as in bash", shown ++ "t() { printf t >&3; }; exec 3>&1; for i in ' ' : ''; do IFS=$i; a=(''); s ${u:-${a[@]%$(t; echo a)}\"${a[@]}\"}; s ${u:-${a[@]%$(t; echo a)}}; set -- ''; s ${u:-${@%$(t; echo a)}\"$@\"} \"${u:-${@%$(t; echo a)}}\"; done"),
    ("a joined list in a default inside arithmetic", shown ++ "set -- 1 2; IFS=; v=0123456789abcdef; a=($(printf 'n\\n')); a[12]=twelve; s $(( ${u:-$*} + 1 )) $(( ${u:-${*#x}} )) \"${a[${u:-$*}]}\" ${v:${u:-$*}} \"${v:0:${u:-$*}}\"; (( x = ${u:-$*} )); s $x; let \"x=${u:-$*}+1\"; s $x; a[${u:-$*}]=new; s \"${a[12]}\"; for ((i=${u:-$*}; i<14; i++)); do s $i; done; y=${u:-$*}; s \"$y\""),
    ("a quoted list in a case pattern under each separator", "c='for t in \"a b\" \"a b c\" \"xa b\" \"xa b c\" \"a bc\" \"a b cc\"; do case $t in \"$@\") echo \"1 $t\";; esac; case $t in \"${a[@]}\") echo \"2 $t\";; esac; case $t in x\"$@\") echo \"3 $t\";; esac; case $t in ${u:-\"${a[@]#z}\"}) echo \"4 $t\";; esac; done'; set -- 'a b' c; a=(\"$@\"); for i in ' ' '' :; do IFS=$i; eval \"$c\"; done"),
    ("a list with an empty item in a default, as the word and the pattern of a case", shown ++ "c='for w in \"\\${u:-$l}\" \"\\${u-k$l}\" \"\\${v:+${l}k}\" \"z\\${v+$l}\" \"\\${u:-\\${u:-$l}}\" \"\\${u:=$l}\"; do unset u; eval \"case $w in \\\"\\\") echo 0;; a) echo a;; \\\"a \\\") echo blank;; \\\" a\\\") echo first;; \\\"a b\\\") echo two;; \\\"a  b\\\") echo three;; *) echo other;; esac; unset u; [[ $w =~ (.*) ]]; s \\\"\\${BASH_REMATCH[1]}\\\"; unset u; [[ \\\"a \\\" == $w ]]; echo \\$?; for t in \\\"\\\" a \\\"a \\\" \\\" a\\\" \\\"a b\\\" \\\"a  b\\\" za ka \\\"k a\\\" \\\"a k\\\" \\\"z \\\"; do unset u; case \\$t in $w) s \\\"\\$t\\\";; esac; done; unset u; y=$w; s \\\"\\$y\\\"; unset u; s $w\"; done'; v=v; for i in '' : ' '; do for l in '$*' '$@' '${a[*]}' '${a[@]}' '${*#q}'; do IFS=$i; set -- a ''; a=(\"$@\"); eval \"$c\"; set -- '' a; a=(\"$@\"); eval \"$c\"; set -- a '' b; a=(\"$@\"); eval \"$c\"; done; done"),
    ("a default inside a default with a joined list", shown ++ "v=v; IFS=; n=0; for i in 1 2 3; do case $i in 1) set -- a '';; 2) set -- '' a;; 3) set -- a '' b;; esac; for w in '${u:-${u:-k$*}$*}' 'z${u:-$*${v:+$*k}}' '${u:-\"$@\"$*}' '${u:-$*\"$@\"}' '${u:-\"\"$*}' '${u:-$((n++))${v:+$((n++))}$*}'; do eval \"[[ $w =~ (.*) ]]\"; s \"${BASH_REMATCH[1]}\"; eval \"[[ ${BASH_REMATCH[1]@Q} == $w ]]\"; s $? $n; done; done; set -- '*' ''; case ab in ${u:-$*}) echo glob;; esac; case ab in ${u:-\"$*\"$*}) echo no;; esac") ]

def formCases : List (String × String) :=
  [ ("redirect: a descriptor named by a word", "exec 2>/dev/null; fd=1; echo a >&$fd; echo b >&\"$fd\"; exec 4< three; f=4; read v <&$f; echo \"$v\"; f() { echo c; echo d >&2; }; two=2; { f 2>&$fd; } ; f >&$two; for i in 1 2; do echo $i; done 2>&$fd >o; cat o; (echo e) >&$((0+1)); g=(1); echo h >&${g[0]}; x=$(echo i 2>&1 >&$fd); echo \"[$x]\"; ls"),
    ("redirect: a word that names no descriptor", "exec 2>/dev/null; e=; t='a b'; echo x 2>&foo; echo $?; echo x 3>&foo; echo $?; echo x <&foo; echo $?; echo x >&$e; echo $?; echo x >&\"$e\"; echo $?; echo x >&$none; echo $?; echo x >&$t; echo $?; echo x >&7; echo $?; echo x >&4294967297; echo $?; echo x <&foo-; echo $?; { echo x; } 2>&foo; echo $?; exec 2>&foo; echo $?; ls"),
    ("redirect: both outputs to a file named by a word", "f() { echo a; echo b >&2; }; f >&o; cat o; x=p; f >&$x; cat p; t='q r'; f 1>&\"$t\"; cat 'q r'; { f; } >& s; cat s; (f) >&\"3-\"; ls"),
    ("redirect: a descriptor is moved", "exec 2>/dev/null; exec 3>o; echo a 1>&3-; echo b >&3; n=3; { echo c; } >&$n-; (echo d) >&3-; exec 4>&3-; echo e >&3; echo $?; echo f >&4; exec 4>&-; cat o; exec 5< three; read x <&5-; read y <&5; echo $x $y; echo g 7>&7-; echo $?; echo h >&7-; echo $?; echo i >&1-"),
    ("redirect: a word that is a dash closes", "exec 2>/dev/null; d=-; exec 3>o; echo a >&3; exec 3>&$d; echo b >&3; echo $?; echo c 2>&$d; echo d >& - ; echo $?; echo e 2>& -f; cat o"),
    ("redirect: a descriptor stored in a name", "exec {fd}>o; echo a >&$fd; echo $fd; exec {fd}>&-; [ -e /proc/$$/fd/$fd ]; echo $?; cat o; exec {in}< three {ap}>>o {rw}<>p {fo}>|q {co}>&1 {ci}<&0; read x <&$in; echo $x; echo c >&$ap; echo d >&$rw; echo e >&$fo; echo f >&$co; cat o p q; exec {h}<<<hey; cat <&$h; cat {t}<<E <&$t\ntwo $((1+1))\nE\necho \"[$t]\"; ls"),
    ("redirect: a named descriptor stays open", "echo a {b}>o; echo c >&$b; f() { echo d >&$g; }; f {g}>p; echo e >&$g; { :; } {h}>q; echo f >&$h; for i in 1 2; do echo $i >&$j; done {j}>r; echo g >&$j; while read -u $k x; do echo $x; done {k}< three; eval : {l}>&1; echo h >&$l; cat o p q r; [[ a ]] {m}>s && ((1)) {m}>>s; echo i >&$m; cat s"),
    ("redirect: a named descriptor of another process", "/bin/sh -c : {a}>o; echo \"[$a]\"; ( echo b >&$b ) {b}>p; echo \"[$b]\"; echo c {c}>q | cat; echo \"[$c]\"; x=$(exec {d}>r; echo d >&$d); echo \"[$x$d]\"; {e}>s; echo \"[$e]\"; { :; } {f}>t & wait; echo \"[$f]\"; exec {g}>u; (exec {g}>&-); echo h >&$g; cat p r u; ls; cat < \"${h:=three}\"; echo \"[$h]\""),
    ("redirect: a named descriptor in an array", "exec {a[1]}>o; echo b >&${a[1]}; i=1; exec {a[i+1]}>p {a[$i+2]}>q; echo ${!a[@]}; echo c >&${a[3]}; exec {a[1]}>&-; [ -e /proc/$$/fd/${a[1]} ]; echo $?; declare -A m; exec {m[k]}>r; echo e >&${m[k]}; echo ${!m[@]}; cat o p q r"),
    ("redirect: a refused named descriptor changes nothing", "exec 2>/dev/null; readonly r=1; echo a {r}>&1; echo $? $r; echo a {b}>no/dir; echo \"$? [$b]\"; b=5; exec {b}>&foo; echo \"$? $b\"; echo a {b}<&9; echo \"$? $b\"; echo a {u}>&-; echo $?; u=x; echo a {u}>&-; echo $?; echo a {b}>o 3>&foo; echo $?; echo c >&$b; cat o; ls"),
    ("redirect: braces that name no descriptor", "echo {1a}>o; echo {a b}>>o; echo \"{c}\">>o; echo {d} >>o; echo x{e}>>o; echo {}>>o; echo \\{f}>>o; echo {g}&>p; cat o p; echo \"[$c$d$e$f$g]\""),
    ("redirect: an error goes where the errors already go", "echo a 2>o 3>&foo; echo $?; { echo b; } 2>>o >no/dir; echo $?; x=$(echo c 2>&1 >&$none); [ -n \"$x\" ]; echo $?; sed 's/.*: \\(.*: \\)/\\1/' o"),
    ("redirect: a descriptor above nine in a subshell", "exec 12>o; (exec 12>&-); echo a >&12; x=$(exec 13>p; echo b >&13); { echo c >&13; } 2>/dev/null; echo $?; cat o p; declare -a z=(1 2) 2>/dev/null >q; echo ${z[1]}; ls"),
    ("sum: a value holding a dollar name is refused", "x=5; a='$x'; (echo $((a))) 2>/dev/null; echo $?; (echo $((a+1))) 2>/dev/null; echo $?; let y=a 2>/dev/null; echo $?; [[ a -eq 5 ]] 2>/dev/null; echo $?; b=(4 6); i=1; c='b[$i]'; echo $((c)) $((b[$i])) $((b[i])) $(($x+1)) $((0 && a)); d=x; echo $((d))"),
    ("unset: RANDOM and its kind stay plain afterwards", "unset RANDOM SECONDS LINENO BASHPID; echo \"[$RANDOM$SECONDS$LINENO$BASHPID]\" $((RANDOM)) ${RANDOM-d}; RANDOM=5 SECONDS=6 LINENO=7 BASHPID=8; echo $RANDOM $SECONDS $LINENO $BASHPID $((RANDOM+1)); (echo $RANDOM); unset UID 2>/dev/null; echo $? $((UID > 0)); unset PPID 2>/dev/null; echo $?; unset nosuch; echo $?"),
    ("process substitution: a program's own redirect leaves the last job id alone", "cat < <(echo a); echo \"[$!]\"; : & p=$!; cat < <(echo b); [ $p = $! ]; echo $?; read v < <(echo c); [ $p = $! ]; echo $? $v; cat <(echo d); [ $p = $! ]; echo $?"),
    ("case change: letters outside ASCII", "x='é ÿ ñ α я ł ž'; echo ${x^^}; y='É Ÿ Ñ Α Я Ł Ž'; echo ${y,,}; z=éa; echo ${z^} ${z^^[é]} ${z@U} ${z@u}; w=ÉA; echo ${w,} ${w,,} ${w@L}; (LC_ALL=C; echo \"${z^^a}\")"),
    ("redirect: a refused array name is checked after the file is opened", "x=; { exec {a[@]}>\"$x\"; echo $?; exec {a[*]}>\"$x\"; echo $?; : {a[1]}>\"$x\"; echo $?; : {a[@]}>no/f; echo $?; } 2>&1 | sed 's/^.*No such/No such/'; { exec {a[@]}>f; echo $?; : {a[*]}>g; echo $?; exec 3>h; exec {a[@]}>&3-; echo $?; } 2>/dev/null; echo k >&3; cat h; ls"),
    ("redirect: a name set before a refused redirect stays", "{ echo a {fd}>o 5>no/dir; echo b {g}>p &>no/dir; echo c {h}<three 2>&foo; } 2>/dev/null; echo $? $fd $g $h; echo d >&$fd; echo e >&$g; read x <&$h; echo $x; cat o p"),
    ("form: slice: a length past the end is not worked out", shown ++ "c() { printf \"$1\"; printf \"c%s;\" \"$1\" >&2; }; exec 2>&1; x=abc; s ${x:9:$(c 1)} \"${x:9:$(c 1)}\"; s ${x:1:$(c 1)}; a=(1 2); s \"${a[@]:9:$(c 1)}\"; set -- p; s \"${@:9:$(c 1)}\" ${1:9:$(c 1)}; r=x; s ${!r:9:$(c 1)}; set -u; s ${x:9:${#u}-1}"),
    ("form: slice: an empty offset fails", shown ++ "t() { (eval \"$1\") 2>/dev/null; echo \"rc $?\"; }; x=abc; a=(1 2); set -- p; for i in '${x:}' '\"${x:}\"' '${@:}' '${a[@]:}' '${a[0]:}' '${u:}' '${x: }' '${x::}' '${x::2}'; do t \"s $i\"; done"),
    ("form: slice: the colon is found before expansion", shown ++ "t() { (eval \"$1\") 2>/dev/null; echo \"rc $?\"; }; x=abcd; set -- 1:2; for i in '${x:$(echo 1:2)}' '${x:$1}' '${x:${u:-1:2}}' '${x:$(echo 1):2}' '${x:${u:-1}:2}' '${x:(1?2:0):1}' '${x:1?2:0:1}'; do t \"s $i\"; done"),
    ("form: slice: the length sees the offset's changes", shown ++ "v=12:34:56; i=2; s \"${v: ++i: $i}\" \"${v: i=1: i+1}\" $i; a=(1 2 3 4); i=0; s \"${a[@]:++i:$i}\" $i"),
    ("form: slice: a plain variable read as a list", shown ++ "x=abc; s \"${x[@]:9}\"; s \"${x[@]:0}\" \"${x[@]:3}\" e; s a\"${x[@]:9}\""),
    ("form: $! before any background job", shown ++ "t() { (eval \"$1\") 2>/dev/null; echo \"rc $?\"; }; for i in 'set -u; s $!' 'set -u; s \"${!}\"' 's $! \"$!\"' 's \"${!:-z}\" \"${!+y}\"' 'set -u; s \"${!-z}\"'; do t \"$i\"; done; true & set -u; [ -n \"$!\" ]; s $?"),
    ("form: an index that expands to @ or *", shown ++ "t() { (eval \"$1\") 2>/dev/null; echo \"rc $?\"; }; a=(4 5); i=@; declare -A m=([@]=v [k]=w); for j in '${a[$(echo @)]}' '\"${a[$i]}\"' '${#a[$i]}' '${a[$i]:-z}' '\"${m[$i]}\"' '\"${a[@]}\"'; do t \"s $j\"; done"),
    ("form: tilde in a default after text", shown ++ "HOME=/h; s a=${u:-b:~} a=~${u:-a:~} b=${u-~} ${u:-~/x} ${u-a:~}; IFS=a; s ${u:-~a}q ${u:-~ab}"),
    ("form: tilde in arithmetic", shown ++ "HOME=/h; s $((${u:-~}-1)) $((${u-~1})) $((~1))"),
    ("form: tilde and the directory stack", shown ++ "cd /; pushd /bin > /dev/null; pushd /etc > /dev/null; s ~0 ~1 ~2 ~3 ~+1 ~-0 ~-1 ~-3 ~1/x a=~1 \"~1\" ${u-~1}"),
    ("form: brace: a sequence that ends before a comma", shown ++ "s {a..},b}; s {..},}; s {a..}{b,c}; s x{}{a,b} {}x{},b}; s {{},b}; s {a}b,c} {{a}}b,c}; s {$x..},b}; s {\"a\"..},b}; s x{..},}y"),
    ("form: brace: braces inside what looks like a sequence", shown ++ "s {1..3{a,b}}; s {1..x{a,b}}; s {a..c.{x,y}}; s {a..3{x,y}}; s {{a,b}..3}; s {1{a,b}..3} {1{,}..x}; s {1..3{a,b}}{c,d}; s {\"1\"..3{x,y}}; s {a.{x,y}..c}; s {1..{2..3}}"),
    ("form: an index is worked out after the value", shown ++ "c() { printf \"$1\"; printf \"c%s;\" \"$1\" >&2; }; exec 2>&1; a[$(c 1)]=$(c 2); declare -A m; m[$(c 1)]=$(c 2); a[$(c 1)]+=$(c 2); s \"${a[@]}\" \"${m[@]}\"; i=0; b[i++]=$i; s \"${b[@]}\" \"${!b[@]}\""),
    ("form: quotes in an index", shown ++ "t() { (eval \"$1\") 2>/dev/null; echo \"rc $?\"; }; a=(1 2 3); i=1; declare -A m=([k]=v); for j in \"\\${a['1']}\" '${a[\"1\"]}' \"\\${a[\\$'1']}\" \"\\\"\\${a[\\$'1']}\\\"\" \"\\${a['\\$i']}\" \"\\${m['k']}\" \"\\${m[\\$'k']}\" '${a[\\1]}'; do t \"s $j\"; done"),
    ("form: an empty plain variable read as a list in a value", shown ++ "x=; y=${x[@]:-d}; s \"$y\"; y=${x[*]:-d}; s \"$y\"; y=${x[@]:+d}; s \"$y\"; cat <<<${x[@]:-d}; a=('' ''); y=${a[@]:-d}; s \"$y\"; (y=${x[@]:=d}; s \"$y\") 2>/dev/null || echo failed"),
    ("form: a pattern that matches nothing at all", shown ++ "shopt -s extglob; for x in say aab baab baa a.b ''; do s \"${x/*(a)/Z}\" \"${x//*(a)/Z}\" \"${x//?(a)/<&>}\" \"${x/*(a)}\" \"${x//*(a)}\" \"${x//?(.)/-}\" \"${x/%*(a)/Z}\"; done"),
    ("form: a step of zero", shown ++ "s {1..3..0} {3..1..0} {a..c..0} {c..a..-0} {01..3..00}"),
    ("form: control letters and NUL in $'...'", shown ++ "s $'\\cA' $'\\c[' $'\\c?' $'x\\cay' $'\\c' $'a\\c\\\\b' | od -c; s $'a\\0b'c $'\\x00b' $'\\u0000b'd $'a\\0b\\tc'\"z\"; x='a\\0b'; s \"${x@E}\"; printf '%b' 'a\\0b' | od -c"),
    ("form: escaped quotes in backticks inside quotes", shown ++ "s \"`echo \\\"a  b\\\"`\" `echo \\\"a b\\\"` \"${u-`echo \\\"a\\\"`}\" \"`echo \\`echo \\\"a  b\\\"\\``\"; y=\"`x=\\\"a  b\\\"; echo \\\"$x\\\"`\"; s \"$y\"; cat <<<\"`echo \\\"a  b\\\"`\""),
    ("form: an escaped colon in a slice", shown ++ "c() { printf \"$1\"; echo c >&3; }; exec 3>&1; x=abcdef; (s ${x:1\\:2*$(c 1)}) 2>/dev/null; echo $?"),
    ("form: brace: quoted dots in what looks like a sequence", shown ++ "s {1{\"..}\",y}..3}; s {1{'..',y}..3} {1{x,\"..}\"}..3}; s {1\"..\"{x,y}..3}{a,b}; s {1{\"}\",y}..3} {1{\"x\",y}..3}"),
    ("form: tilde inside a default inside :=", shown ++ "HOME=/h; s ${a:=${v:-b:~}} \"$a\"; s ${b:=x:~:${v:-~:${w-c:~}}} ${c=${HOME:+b:~}}; s ${d:=${e:=b:~}}; y=${f:=b:~}; s \"$y\" \"$f\"; y=${v:-${g:=b:~}}; s \"$y\"; s ${v:-${w:-b:~}} ${k:=\"${v:-b:~}\"}"),
    ("form: an unknown user under IFS", shown ++ "IFS=q; s ~qzq/a ~qzq ${u:-~qzq/a} k=~qzq"),
    ("form: a cut of a plain variable read as a list with an empty IFS", shown ++ "IFS=; x='a b:c'; s ${x[@]%c} ${x[*]#a} k${x[@]%c}; y=${x[@]%c}; s \"$y\"; a=('a b:c' d); s ${a[@]%c}"),
    ("form: one plain parameter or whole list as a word", shown ++ "set -- a '' 'b c' '*'; a=(1 '' '*' 'x y'); b=(); x='a:b'; e=; s \"$@\"; s \"${a[@]}\" \"${b[@]}\" \"${x[@]}\" \"${n[@]}\"; IFS=:; s $x \"$x\" $e \"$e\"; IFS=; y=' a b '; s $y \"$y\"; unset IFS; s $y \"$#\" $#; IFS=1; z=212; s $z \"$z\"; shift 4; s \"$@\"; (set -u; s \"$n\") 2>/dev/null; echo $?; (set -u; s \"$@\"); : > g1; g='g?'; IFS=' '; s $g \"$g\"; set -f; s $g"),
    ("form: text straight after a closed descriptor is a word", shown ++ "s a 2>&-z 3>&-\"b c\"; s a 2>&-$HOME; s a <&-z; s a 2>&--; s a 2>&- b; s a 2>& - b; x=1; s a 2>&-; ls"),
    ("form: BASH_ARGV0 names the shell", shown ++ "[ \"$BASH_ARGV0\" = \"$0\" ]; echo $?; BASH_ARGV0=foo; f() { s \"$0\" \"$BASH_ARGV0\" ${0}; }; f; s $(echo \"$0\") \"${0#f}\""),
    ("form: a name goes on after a quoted parameter in a quoted default", shown ++ "v=1; va=2; s \"${u-\"$v\"a}\" \"${u-x\"$v\"a}\" ${u-\"$v\"a} \"${u-\"${v}\"a}\" \"${u-\"$v\"-}\"") ]

def listingCases : List (String × String) :=
  [ ("a plain name after a wildcard must exist", "mkdir -p s/t r .h; : > ab; : > s/x; : > s/t/x; ln -s gone r/x; : > 'r/a*b'; printf '<%s>' */x */y ./*/x */t/x */x/ */t/ */. */.. */*/x */a\\*b $PWD/*/y s/y*/x /et[c]/passwd /et[c]/nope; echo"),
    ("a plain name after a wildcard under nullglob, globstar and failglob", "mkdir -p s/t; : > ab; : > s/t/x; shopt -s nullglob globstar; printf '<%s>' */x **/x **/t/x **/y */t; echo; [ -e */x ] && echo yes; for f in */y; do echo $f; done; shopt -u nullglob; shopt -s failglob; echo */y; echo no"),
    ("lists after every word", ": > a.c; printf '<%s>' *.c $(: > b.c)"),
    ("lists around a quoted substitution", ": > a.c; printf '<%s>' *.c \"$(: > b.c)\" *.c"),
    ("lists after a removal", ": > a.c; printf '<%s>' *.c $(rm a.c)"),
    ("lists after defaults, subscripts and arithmetic", ": > a.c; n=(); printf '<%s>' ./* ${x:-$(: > b.c)} *.c ${n[$(: > c.c; echo 0)]} *.c $(($(: > d.c; echo 1)+1))"),
    ("lists split and braced words late", ": > a.c; f='*.c'; printf '<%s>' $f {a,b}*.c $(: > b.c)"),
    ("lists a loop's words late", ": > a.c; for f in *.c $(: > b.c); do echo $f; done"),
    ("lists an array's words late", ": > a.c; a=(*.c $(: > b.c)); printf '<%s>' \"${a[@]}\"; a+=([9]=$(: > c.c) *.c); declare -p a; declare -a d=([1]=x *.c $(: > d.c)); declare -p d"),
    ("failglob fails after every word", "shopt -s failglob; echo *.d $(: > z.d); echo *.e $(echo ran > out); echo no"),
    ("an expansion error comes before failglob", "shopt -s failglob; echo *.d ${u:?boo}; echo no"),
    ("nullglob after every word", "shopt -s nullglob; printf '<%s>' *.d $(: > z.d) end; : > a.c; printf '<%s>' *.c $(rm a.c) end; set -f; printf '<%s>' *.d $(set +f) end"),
    ("a pattern operator on a lone empty argument in a default", "IFS=:; set -- ''; printf '<%s>' ${u:-${@#$(echo r >> out)}} ${u-x${@%%$(echo s >> out)}}; a=(''); printf '<%s>' ${u:-${a[@]#$(echo t >> out)}}"),
    ("a required list in a default", "IFS=:; set -- ''; printf '<%s>' ${u:-${@:?}}; echo no"),
    ("an open brace inside a default counts", "b=(z); i=0; printf '<%s>' {a,${b[i]-{}}c {a,${n[i]-{}}c q{a,${x-{}}c} ${x-{}{a,b} ${x-{}}{a,b}"),
    ("braces after an open brace in a default", "x=1; printf '<%s>' ${x#{}{a,b} ${x/{/}{a,b} \"${y-{}\"{a,b} ${y-\\{}{a,b} ${y-'{'}{a,b} ${y-${z-{}}{a,b} ${y-{}{a,b}}{c,d} {a,b}${y-{}{c,d} {a..c}${y-{}}") ]

def knownDifferences : List (String × String) := [
    ("a readonly name in {a}> refuses before the file is created", "readonly a; exec {a}>f; echo $?; ls"),
    ("a write to a here-string descriptor reports no error", "echo 1<<<x; echo $?"),
    ("args: a tilde after a colon in a default", "p() { printf '<%s>' \"$@\"; echo; }; HOME=/h; v=q; p ${u:-~:$v} ${u:-~:$(echo ran >&2)}"),
    ("args: a tilde in an argument under POSIXLY_CORRECT", "p() { printf '<%s>' \"$@\"; echo; }; HOME=/h; POSIXLY_CORRECT=1; p a=~")]

def partialCases : List (String × String) :=
  [ ("names: a name ending in part of a character ends", "mkdir a b c; touch a/$'z\\xf4' b/$'\\xf4' c/$'q\\xf4\\x8f'; for d in a b c; do cd $d; echo *; for f in *; do echo \"$f\"; done; cd ..; done | od -An -to1 -v"),
    ("args: a length glued to a name in a sum", "p() { printf '<%s>' \"$@\"; echo; }; x=abc k3=/; p {1..+3}$((k${#x}=5)) \"$k3\""),
    ("args: a list index that changes its own variable", "p() { printf '<%s>' \"$@\"; echo; }; n=0 x='u w'; p $((n[n++]?0:x))")]

def ownLineCases : List (String × String) :=
  [ ("not twice", "! ! true; echo $?; ! ! false; echo $?; ! ! ! true; echo $?; ! ! true | false; echo $?; if ! ! true; then echo y; else echo n; fi; ! ! { false; }; echo $?; ! !; echo $?; ! ! ; echo $?; time ! ! true 2>/dev/null; echo $?; while ! ! false; do echo no; break; done; echo $?; set -e; ! ! true; ! true; echo on; ! ! false; echo no"),
    ("set -e lines: if body", "set -e\nif true; then false; fi\necho end"),
    ("set -e lines: if body two lines", "set -e\nif true; then\n  false\nfi\necho end"),
    ("set -e lines: if body two commands", "set -e\nif true; then\n  echo a\n  false\nfi\necho end"),
    ("set -e lines: if one line", "set -e; if true; then false; fi; echo end"),
    ("set -e lines: else body", "set -e\nif false; then :; else false; fi\necho end"),
    ("set -e lines: elif body", "set -e\nif false; then :; elif true; then false; fi\necho end"),
    ("set -e lines: for body", "set -e\nfor i in 1; do false; done\necho end"),
    ("set -e lines: for one line", "set -e; for i in 1; do false; done; echo end"),
    ("set -e lines: for body two", "set -e\nfor i in 1; do\nfalse\necho x\ndone\necho end"),
    ("set -e lines: while body", "set -e\nwhile true; do false; break; done\necho end"),
    ("set -e lines: while last", "set -e\nn=0\nwhile ((n++ < 1)); do false; done\necho end"),
    ("set -e lines: until body", "set -e\nuntil false; do false; break; done\necho end"),
    ("set -e lines: case body", "set -e\ncase a in a) false;; esac\necho end"),
    ("set -e lines: case one line", "set -e; case a in a) false;; esac; echo end"),
    ("set -e lines: case two", "set -e\ncase a in\na) false\necho x;;\nesac\necho end"),
    ("set -e lines: group", "set -e\n{ false; }\necho end"),
    ("set -e lines: group two", "set -e\n{ false; echo x; }\necho end"),
    ("set -e lines: group redirect", "set -e\n{ false; } > b\necho end"),
    ("set -e lines: group redirect two", "set -e\n{ false; echo x; } > b\necho end"),
    ("set -e lines: if redirect", "set -e\nif true; then false; fi > b\necho end"),
    ("set -e lines: subshell", "set -e\n(false)\necho end"),
    ("set -e lines: subshell two", "set -e\n(false; echo x > a)\necho end"),
    ("set -e lines: function", "set -e\nf() { false; }\nf\necho end"),
    ("set -e lines: function if", "set -e\nf() { if true; then false; fi; }\nf\necho end"),
    ("set -e lines: nested if", "set -e\nif true; then if true; then false; fi; fi\necho end"),
    ("set -e lines: and-or last", "set -e\ntrue && false\necho end"),
    ("set -e lines: and-or first", "set -e\nfalse && true\necho end"),
    ("set -e lines: or last", "set -e\nfalse || false\necho end"),
    ("set -e lines: or if", "set -e\nfalse || if true; then false; fi\necho end"),
    ("set -e lines: pipe last", "set -e\ntrue | false\necho end"),
    ("set -e lines: pipe left", "set -e\n{ false; echo x > a; } | cat\necho end"),
    ("set -e lines: pipe right", "set -e\ntrue | { false; echo x > a; }\necho end"),
    ("set -e lines: pipe left function", "set -e\nf() { false; echo x > a; }\nf | cat\necho end"),
    ("set -e lines: background", "set -e\n{ false; echo x > a; } &\nwait $! || :\necho end"),
    ("set -e lines: background lib", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\n. ./lib > a &\nwait $! || :\necho end"),
    ("set -e lines: source", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\n. ./lib\necho end"),
    ("set -e lines: source in if", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\nif . ./lib; then :; fi\necho end"),
    ("set -e lines: source or", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\n. ./lib || :\necho end"),
    ("set -e lines: source not", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\n! . ./lib\necho end"),
    ("set -e lines: eval lines", "set -e\neval 'false\necho x > a'\necho end"),
    ("set -e lines: eval lines or", "set -e\neval 'false\necho x > a' || :\necho end"),
    ("set -e lines: function source or", "printf 'echo l1\\nfalse\\necho l2\\n' > lib\nset -e\nf() { . ./lib; echo x > a; }\nf || :\necho end"),
    ("set -e lines: subst lines", "set -e\nx=$(false\necho q)\necho $x\necho end"),
    ("set -e lines: subst inherit", "set -e\nshopt -s inherit_errexit\nx=$(false\necho q)\necho $x\necho end"),
    ("set -e lines: not", "set -e\n! true\necho end"),
    ("set -e lines: time", "set -e\ntime false 2>/dev/null\necho end"),
    ("set -e lines: cond", "set -e\n[[ a == b ]]\necho end"),
    ("set -e lines: arith", "set -e\n((0))\necho end"),
    ("set -e lines: arith for", "set -e\nfor ((i=0;i<1;i++)); do false; done\necho end"),
    ("set -e lines: exit trap", "trap 'echo bye $?' EXIT\nset -e\nfalse\necho end"),
    ("set -e lines: err trap", "trap 'echo ERR $?' ERR\nset -e\nfalse\necho end"),
    ("set -e lines: off again", "set -e\nset +e\nfalse\necho end"),
    ("set -e lines: command", "set -e\ncommand false\necho end"),
    ("set -e lines: return", "set -e\nf() { return 3; }\nf\necho end"),
    ("set -e lines: last line", "set -e\nfalse"),
    ("set -e lines: local", "set -e\nf() { local x=$(false); echo l; }\nf\necho end"),
    ("set -e lines: { false && true; }", "set -e\n{ false && true; }\necho go $?\necho end"),
    ("set -e lines: { false && true; } > b", "set -e\n{ false && true; } > b\necho go $?\necho end"),
    ("set -e lines: { echo q; false && true; }", "set -e\n{ echo q; false && true; }\necho go $?\necho end"),
    ("set -e lines: (false && true)", "set -e\n(false && true)\necho go $?\necho end"),
    ("set -e lines: { ! true; }", "set -e\n{ ! true; }\necho go $?\necho end"),
    ("set -e lines: { { false; }; }", "set -e\n{ { false; }; }\necho go $?\necho end"),
    ("set -e lines: if true; then { false && true; }; fi", "set -e\nif true; then { false && true; }; fi\necho go $?\necho end"),
    ("set -e lines: eval 'false && true'", "set -e\neval 'false && true'\necho go $?\necho end"),
    ("set -e lines: { (exit 3); } > b", "set -e\n{ (exit 3); } > b\necho go $?\necho end"),
    ("set -e lines: time { false && true; }", "set -e\ntime { false && true; }\necho go $?\necho end"),
    ("set -e lines: { false && true; } | cat", "set -e\n{ false && true; } | cat\necho go $?\necho end"),
    ("set -e lines: true | { false && true; }", "set -e\ntrue | { false && true; }\necho go $?\necho end"),
    ("set -e lines: true && { false && true; }", "set -e\ntrue && { false && true; }\necho go $?\necho end"),
    ("set -e lines: { echo a; } > /nope/x", "set -e\n{ echo a; } > /nope/x\necho go $?\necho end"),
    ("set -e lines: if true; then :; fi > /nope/x", "set -e\nif true; then :; fi > /nope/x\necho go $?\necho end"),
    ("set -e lines: { false && true; } > /nope/x", "set -e\n{ false && true; } > /nope/x\necho go $?\necho end"),
    ("set -e lines: (echo a) > /nope/x", "set -e\n(echo a) > /nope/x\necho go $?\necho end"),
    ("set -e lines: for i in 1; do false && true; done > b", "set -e\nfor i in 1; do false && true; done > b\necho go $?\necho end"),
    ("set -e lines: while read l; do [ $l = z ] && echo z; done < a", "set -e\nwhile read l; do [ $l = z ] && echo z; done < /etc/passwd\necho go $?\necho end"),
    ("set -e lines: if true; then false; fi > b", "set -e\nif true; then false; fi > b\necho go $?\necho end"),
    ("set -e lines: f() { false && true; } > b; f", "set -e\nf() { false && true; } > b; f\necho go $?\necho end"),
    ("set -e lines: f() (false); f", "set -e\nf() (false); f\necho go $?\necho end"),
    ("set -e lines: f() (false && true); f", "set -e\nf() (false && true); f\necho go $?\necho end"),
    ("set -e lines: x=1 > /nope/x", "set -e\nx=1 > /nope/x\necho go $?\necho end"),
    ("set -e lines: [[ a == b ]] > b", "set -e\n[[ a == b ]] > b\necho go $?\necho end"),
    ("set -e lines: f() { false; }; f && :", "set -e\nf() { false; }; f && :\necho go $?\necho end"),
    ("set -e lines: f() { false; echo in; }; f || :", "set -e\nf() { false; echo in; }; f || :\necho go $?\necho end"),
    ("set -e lines: f() { { false; }; echo in; }; f || :", "set -e\nf() { { false; }; echo in; }; f || :\necho go $?\necho end"),
    ("set -e lines: { { false; }; echo in; } || :", "set -e\n{ { false; }; echo in; } || :\necho go $?\necho end"),
    ("set -e lines: if { { false; }; echo in; }; then :; fi", "set -e\nif { { false; }; echo in; }; then :; fi\necho go $?\necho end"),
    ("set -e lines: ! { { false; }; echo in; }", "set -e\n! { { false; }; echo in; }\necho go $?\necho end"),
    ("set -e lines: ! { false; echo in; } | cat", "set -e\n! { false; echo in; } | cat\necho go $?\necho end"),
    ("set -e lines: while { false; }; do :; done", "set -e\nwhile { false; }; do :; done\necho go $?\necho end"),
    ("set -e lines: eval '{ false; }' || :", "set -e\neval '{ false; }' || :\necho go $?\necho end"),
    ("set -e lines: { false; } || { false; }", "set -e\n{ false; } || { false; }\necho go $?\necho end"),
    ("set -e lines: x=$({ false; })", "set -e\nx=$({ false; })\necho go $?\necho end"),
    ("set -e lines: echo $({ false; echo in; })", "set -e\necho $({ false; echo in; })\necho go $?\necho end"),
    ("set -e lines: for f in *; do [ -d $f ] && echo d; done", "set -e\nfor f in *; do [ -d $f ] && echo d; done\necho go $?\necho end"),
    ("set -e lines: case a in a) [ -d a ] && echo d;; esac", "set -e\ncase a in a) [ -d a ] && echo d;; esac\necho go $?\necho end"),
    ("set -e lines: trap 'false; echo t' EXIT", "set -e\ntrap 'false; echo t' EXIT\necho go $?\necho end"),
    ("set -e lines: false | { false; echo in; } || :", "set -e\nfalse | { false; echo in; } || :\necho go $?\necho end"),
    ("set -e lines: ERR false | true", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nfalse | true\necho go\necho end"),
    ("set -e lines: ERR set -e false | true", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\nfalse | true\necho go\necho end"),
    ("set -e lines: ERR f() { false; echo in; }; f | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nf() { false; echo in; }; f | cat\necho go\necho end"),
    ("set -e lines: ERR set -e f() { false; echo in; }; f | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\nf() { false; echo in; }; f | cat\necho go\necho end"),
    ("set -e lines: ERR { false; echo in; } | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\n{ false; echo in; } | cat\necho go\necho end"),
    ("set -e lines: ERR set -e { false; echo in; } | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\n{ false; echo in; } | cat\necho go\necho end"),
    ("set -e lines: ERR (false) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\n(false) | cat\necho go\necho end"),
    ("set -e lines: ERR set -e (false) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\n(false) | cat\necho go\necho end"),
    ("set -e lines: ERR [[ a == b ]] | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\n[[ a == b ]] | cat\necho go\necho end"),
    ("set -e lines: ERR set -e [[ a == b ]] | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\n[[ a == b ]] | cat\necho go\necho end"),
    ("set -e lines: ERR f() { return 3; }; f | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nf() { return 3; }; f | cat\necho go\necho end"),
    ("set -e lines: ERR set -e f() { return 3; }; f | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\nf() { return 3; }; f | cat\necho go\necho end"),
    ("set -e lines: ERR eval false | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\neval false | cat\necho go\necho end"),
    ("set -e lines: ERR set -e eval false | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\neval false | cat\necho go\necho end"),
    ("set -e lines: ERR . ./lib | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\neval 'echo l1\nfalse\necho l2' | cat\necho go\necho end"),
    ("set -e lines: ERR set -e . ./lib | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\neval 'echo l1\nfalse\necho l2' | cat\necho go\necho end"),
    ("set -e lines: ERR ((0)) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\n((0)) | cat\necho go\necho end"),
    ("set -e lines: ERR set -e ((0)) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\n((0)) | cat\necho go\necho end"),
    ("set -e lines: ERR false | false", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nfalse | false\necho go\necho end"),
    ("set -e lines: ERR set -e false | false", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\nfalse | false\necho go\necho end"),
    ("set -e lines: ERR (false; echo q) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\n(false; echo q) | cat\necho go\necho end"),
    ("set -e lines: ERR set -e (false; echo q) | cat", "exec 2>&1\nset -E\ntrap 'echo ERR' ERR\nset -e\n(false; echo q) | cat\necho go\necho end"),
    ("set -e lines: a cleanup in an ERR trap runs once", "set -E\ntrap 'echo x >> ran' ERR\n(false) | cat\nf() { return 3; }\nf | cat\neval false | cat\nf\nwc -l < ran") ]

def allCases : List (String × String) := ownLineCases ++ argCases ++ partialCases ++ listingCases ++ cases ++ jobCases ++ loopCases ++ arithCases ++ hashCases ++ killCases ++ appendCases ++ exitTrapCases ++ arithErrorCases ++ modeCases ++ timeCases ++ processCases ++ quitCases ++ nameCases ++ printfCases ++ quoteCases ++ allexportCases ++ subscriptCases ++ keptCases ++ smallCases ++ readSignalCases ++ errexitCases ++ failedWriteCases ++ orderCases ++ noclobberCases ++ ambiguousCases ++ umaskCases ++ wordCases ++ procSubCases.map (fun (name, script) => (name, eachMode script)) ++ operatorCases ++ wholeTextCases ++ aliasCases ++ placeCases ++ refusedCases ++ scriptCases ++ restCases ++ formCases

def interruptCases : List (String × String × String) :=
  [ ("external command", "sleep @", "130"),
    ("substitution", "x=$(sleep @)", "130"),
    ("background job in a substitution", "x=$(sleep @ &)", "130"),
    ("nested substitution", "x=$(echo $(sleep @)); touch late", "130"),
    ("pipeline", "sleep @ | cat; touch late", "130"),
    ("wait", "sleep 3 & wait; touch late", "130"),
    ("while loop", "while :; do sleep 0.1; done", "130"),
    ("for loop", "for i in 1 2 3; do sleep @; done", "130"),
    ("pipeline in a loop", "for i in 1 2 3; do sleep @ | cat; done", "130"),
    ("builtin loop", "while :; do :; done", "130"),
    ("function", "f() { sleep @; touch late; }; f", "130"),
    ("group", "{ sleep @; touch late; }", "130"),
    ("subshell", "( sleep @; touch late )", "130"),
    ("read", "read v; touch late", "130"),
    ("here string", "cat <<<\"$(sleep @)\"; touch late", "130"),
    ("program that handles it", "sh -c 'trap \"exit 7\" INT; while :; do sleep 0.1; done'", "7"),
    ("trap", "trap 'echo T >>out' INT; x=$(sleep @)", "T 130"),
    ("endless process substitution", "cat <(yes) >/dev/null; touch late", "130"),
    ("loop over a process substitution", "while read v; do :; done < <(yes); touch late", "130"),
    ("read from a process substitution", "read v < <(sleep @); touch late", "130"),
    ("output process substitution", "sleep @ > >(cat); touch late", "130"),
    ("half-typed line", "true\rtouch late", "130") ]

def interruptCheck (shell : String) (base : System.FilePath) (n : Nat) (cmd key want : String) :
    IO (IO.Process.Child {} × IO Bool) := do
  let dir := base / s!"i{n}"
  IO.FS.createDirAll dir
  let cmd := cmd.replace "@" (toString n)
  let enter := if (cmd.splitOn "\r").length > 1 then "" else "\r"
  IO.FS.writeFile (dir / "typed") (cmd ++ enter)
  IO.FS.writeFile (dir / "after") s!"echo $? >>out; ps -A -o args= | grep -cx 'sleep {n}' >>out; kill %1\r"
  let script := "cd \"$1\" && export HOME=\"$1\" XDG_STATE_HOME=\"$1\" SHELL=/bin/sh LEASH=\"$2\" && " ++
    "{ sleep 2; cat typed; sleep 1.5; printf \"$3\"; sleep 1; cat after; sleep 1.5; printf 'exit\\r'; sleep 0.5; } | " ++
    "env -u NO_COLOR script -qec '\"$LEASH\" -i' /dev/null >log 2>&1"
  let child ← IO.Process.spawn {
    cmd := "timeout", args := #["-k", "1", "30", "sh", "-c", script, "_", dir.toString, shell, key] }
  pure (child, do
    let got ← if ← (dir / "out").pathExists then IO.FS.readFile (dir / "out") else pure ""
    let left := if key == "\\032" then "1" else "0"
    pure ((got.splitOn "\n").filter (!·.isEmpty) == want.splitOn " " ++ [left] && !(← (dir / "late").pathExists)))

def keyCases : List (String × String × String × String) :=
  interruptCases.map (fun (name, cmd, want) => (s!"Ctrl-C: {name}", cmd, "\\003", want)) ++
    [("Ctrl-Z: pipeline", "sleep @ | cat", "\\032", "148"), ("Ctrl-Z: subshell", "(sleep @; touch late)", "\\032", "148")]

def keyFailures (shell : String) (base : System.FilePath) : IO (List String) := do
  let mut failed := []
  let mut rest := (List.range keyCases.length).zip keyCases
  while !rest.isEmpty do
    let running ← (rest.take 7).mapM fun (i, name, cmd, key, want) => do
      pure (name, ← interruptCheck shell base (9000 + i) cmd key want)
    rest := rest.drop 7
    for (name, child, passed) in running do
      let _ ← child.wait
      if !(← passed) then failed := failed ++ [name]
  pure failed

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
    for (name, script) in knownDifferences do
      let want ← observe base bash script
      let got ← observe base leash script
      if want.1.data != got.1.data || want.2.1 != got.2.1 || want.2.2.data != got.2.2.data then
        IO.println s!"KNOWN DIFFERENCE {name}"
      else
        failed := failed + 1
        IO.println s!"FAIL no longer differs from bash, make it a normal case: {name}"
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
    for (name, run) in jobModes do
      if !(← jobCheck leash base run) then
        failed := failed + 1
        IO.println s!"FAIL background jobs: {name}"
    if !(← lateCheck leash base) then
      failed := failed + 1
      IO.println "FAIL repl json late job output"
    if !(← drainCheck leash base) then
      failed := failed + 1
      IO.println "FAIL repl json process substitution output"
    for (name, run, want) in sessionModes do
      if !(← sessionCheck leash base run want) then
        failed := failed + 1
        IO.println s!"FAIL {name}"
    for name in ← keyFailures leash base do
      failed := failed + 1
      IO.println s!"FAIL {name}"
  finally
    wipe base
  let total := allCases.length + knownDifferences.length + 4 + reapModes.length + jobModes.length + sessionModes.length + keyCases.length
  IO.println s!"parity: {total - failed}/{total} passed"
  pure (if failed == 0 then 0 else 1)
