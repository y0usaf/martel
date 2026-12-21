import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    mutableDirs := Gen1.baseMutableDirs ++
      [ { path := "/var/../etc/evil", root := "/var", mode := 0o755 } ] }

theorem invalid : HostValid badHost = true := by decide
