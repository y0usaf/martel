import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    mounts := Gen1.baseMounts ++ [{ target := "/run", fsType := "tmpfs", readOnly := false }] }

theorem invalid : HostValid badHost = true := by decide
