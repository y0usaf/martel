import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    services := Gen1.baseServices ++
      [ { name := "clashd"
          exec := "/leanos/bin/clashd"
          args := []
          deps := ["klogd"]
          ports := [9100]
          cell := none
          readyFile := "/run/clashd.ready" } ] }

theorem invalid : HostValid badHost = true := by decide
