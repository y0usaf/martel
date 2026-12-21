import LeanOS.Laws

namespace LeanOS
namespace Gen1

def basePackages : List Package :=
  [ { name := "leash"
      version := "0.1.0"
      source := .git "https://git.leanos.example/leash.git" "v0.1.0"
        "1111111111111111111111111111111111111111111111111111111111111111"
      gcKeep := 1 }
  , { name := "lean-grep"
      version := "0.1.0"
      source := .git "https://git.leanos.example/lean-grep.git" "v0.1.0"
        "2222222222222222222222222222222222222222222222222222222222222222"
      gcKeep := 1 }
  , { name := "lean-stat"
      version := "0.1.0"
      source := .url "https://dist.leanos.example/lean-stat-0.1.0.tar.zst"
        "3333333333333333333333333333333333333333333333333333333333333333"
      gcKeep := 1 }
  , { name := "lean-init"
      version := "0.1.0"
      source := .url "https://dist.leanos.example/lean-init-0.1.0.tar.zst"
        "4444444444444444444444444444444444444444444444444444444444444444"
      gcKeep := 2 }
  , { name := "lean-switch"
      version := "0.1.0"
      source := .url "https://dist.leanos.example/lean-switch-0.1.0.tar.zst"
        "5555555555555555555555555555555555555555555555555555555555555555"
      gcKeep := 2 }
  , { name := "example-store-app"
      version := "1.0.0"
      source := .steamDepot 480 481 1000000000000000001
        "6666666666666666666666666666666666666666666666666666666666666666" 1
      gcKeep := 1 } ]

def baseMounts : List Mount :=
  [ { target := "/proc", fsType := "proc", readOnly := false }
  , { target := "/sys", fsType := "sysfs", readOnly := false }
  , { target := "/dev", fsType := "devtmpfs", readOnly := false }
  , { target := "/tmp", fsType := "tmpfs", readOnly := false }
  , { target := "/run", fsType := "tmpfs", readOnly := false }
  , { target := "/leanos/store", fsType := "ext4", readOnly := true } ]

def baseCells : List SealedCell :=
  [ { name := "sandbox-cell"
      root := "/var/cells/sandbox"
      allowNet := false
      allowPaths := ["/run", "/tmp"] } ]

def baseServices : List Service :=
  [ { name := "klogd"
      exec := "/leanos/bin/klogd"
      args := ["--port", "5140", "--ready", "/run/klogd.ready"]
      deps := []
      ports := [5140]
      cell := none
      readyFile := "/run/klogd.ready" }
  , { name := "statd"
      exec := "/leanos/bin/statd"
      args := ["--port", "9100", "--ready", "/run/statd.ready"]
      deps := ["klogd"]
      ports := [9100]
      cell := none
      readyFile := "/run/statd.ready" }
  , { name := "healthd"
      exec := "/leanos/bin/healthd"
      args := ["--port", "8080", "--ready", "/run/healthd.ready"]
      deps := ["statd"]
      ports := [8080]
      cell := none
      readyFile := "/run/healthd.ready" } ]

def baseMutableDirs : List MutableDir :=
  [ { path := "/var/lib/leanos", root := "/var", mode := 0o755 }
  , { path := "/var/log/leanos", root := "/var", mode := 0o755 } ]

def baseMutableFiles : List MutableFile :=
  [ { path := "/var/lib/leanos/state.txt", root := "/var", mode := 0o644 } ]

def host : HostConfig :=
  { hostname := "leanos-vm"
    generation := 1
    packages := basePackages
    mounts := baseMounts
    cells := baseCells
    services := baseServices
    mutableDirs := baseMutableDirs
    mutableFiles := baseMutableFiles
    etcFiles :=
      [ { path := "/etc/hostname", content := "leanos-vm\n" }
      , { path := "/etc/leanos-gen", content := "1\n" }
      , { path := "/etc/motd", content := "LeanOS generation 1 (leanos-vm)\n" } ]
    gc := { keepGens := 3, keepTagged := true } }

theorem valid : HostValid host = true := by decide

end Gen1
end LeanOS
