import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    services :=
      [ { name := "svc-a"
          exec := "/leanos/bin/a"
          args := []
          deps := ["svc-b"]
          ports := [7001]
          cell := none
          readyFile := "/run/a.ready" }
      , { name := "svc-b"
          exec := "/leanos/bin/b"
          args := []
          deps := ["svc-a"]
          ports := [7002]
          cell := none
          readyFile := "/run/b.ready" } ] }

theorem invalid : HostValid badHost = true := by decide
