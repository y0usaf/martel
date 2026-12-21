import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    services := Gen1.baseServices ++
      [ { name := "escape-svc"
          exec := "/leanos/bin/escape"
          args := []
          deps := ["klogd"]
          ports := [9200]
          cell := some "sandbox-cell"
          readyFile := "/etc/escape.ready" } ] }

theorem invalid : HostValid badHost = true := by decide
