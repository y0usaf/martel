namespace MartelPins

def record : IO Unit := do
  let argv := (← IO.FS.readFile "/proc/self/cmdline").splitOn "\x00"
  let some source := argv.find? (·.endsWith "MartelPins.lean") | return
  let cwd ← IO.currentDir
  let pkg := (cwd / source).parent.getD cwd
  let lake := pkg / ".lake"
  let tool := lake / "build" / "bin" / "martel-pin"
  let sysroot := (← IO.appDir).parent.getD "/"
  let mut text := ""
  if ← tool.pathExists then
    let out ← IO.Process.output {
      cmd := tool.toString
      args := #[sysroot.toString, (lake / "build" / "bin" / "martel-ir-export").toString]
    }
    unless out.exitCode == 0 do throw (IO.userError s!"martel-pin failed: {out.stderr}")
    text := out.stdout
  IO.FS.createDirAll lake
  IO.FS.writeFile (lake / "martel-pins") text

#eval record

def text : String := include_str ".lake/martel-pins"

end MartelPins
