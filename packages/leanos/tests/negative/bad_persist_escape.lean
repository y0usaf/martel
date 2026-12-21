import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    persistPaths := ["/persist/../etc", "/leanos/store/x"] }

theorem invalid : HostValid badHost = true := by decide
