import LeanOS.Hosts.Gen1

namespace LeanOS
namespace Gen2

def metricsd : Service :=
  { name := "metricsd"
    exec := "/leanos/bin/metricsd"
    args := ["--port", "9101", "--ready", "/run/metricsd.ready"]
    deps := ["statd"]
    ports := [9101]
    cell := none
    readyFile := "/run/metricsd.ready" }

def host : HostConfig :=
  { Gen1.host with
    generation := 2
    services := Gen1.baseServices ++ [metricsd]
    etcFiles :=
      [ { path := "/etc/hostname", content := "leanos-vm\n" }
      , { path := "/etc/leanos-gen", content := "2\n" }
      , { path := "/etc/motd", content := "LeanOS generation 2 (leanos-vm)\n" } ] }

theorem valid : HostValid host = true := by decide

end Gen2
end LeanOS
