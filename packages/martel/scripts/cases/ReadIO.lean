def grower : String := "truncate -s 150M big; : >ready
begun() {
  for f in /proc/$PPID/fd/*; do
    [ $f -ef big ] && read -r _ pos </proc/$PPID/fdinfo/${f##*/} && [ $pos -gt 0 ] && return
  done
  return 1
}
stopped() {
  for t in /proc/$PPID/task/*/stat; do read -r _ _ state _ <$t; [ $state = T ] || return 1; done
}
kill -STOP $PPID
while :; do
  stopped || continue
  begun && break
  kill -CONT $PPID; kill -STOP $PPID
done
echo tail >>big; kill -CONT $PPID"
def rd (f : String) : IO String := do
  let bin ← try pure (toString (← IO.FS.readBinFile f).size) catch e => pure (toString e)
  let text ← try pure (← IO.FS.readFile f) catch e => pure (toString e)
  return s!"{f} [{bin}] [{text}]\n"
def run (_ : Nat) : IO String := do
  for f in ["big", "ready", "closed"] do
    if ← System.FilePath.pathExists f then IO.FS.removeFile f
  IO.FS.createDirAll "dir"
  IO.FS.writeFile "ok" "é\n"
  IO.FS.writeFile "nothing" ""
  IO.FS.writeFile "closed" "x"
  IO.setAccessRights "closed" {}
  IO.FS.writeBinFile "bytes" ⟨#[255, 10]⟩
  let _ ← IO.Process.output { cmd := "ln", args := #["-sf", "nowhere", "dangling"] }
  let mut r := ""
  for f in ["ok", "nothing", "closed", "bytes", "dangling", "dir", "none", "ok/x", "", "/proc/sys/kernel/ostype", "/proc/self/mem"] do
    r := r ++ (← rd f)
  let c ← IO.Process.spawn { cmd := "bash", args := #["-c", grower] }
  while !(← System.FilePath.pathExists "ready") do IO.sleep 1
  let b ← IO.FS.readBinFile "big"
  return r ++ s!"{b.size} {← c.wait}\n"
