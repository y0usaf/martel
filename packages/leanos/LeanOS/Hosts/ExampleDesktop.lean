import LeanOS.Laws

namespace LeanOS
namespace ExampleDesktop

def desktopKernelModules : List String :=
  [ "virtio_net"
  , "virtio_blk"
  , "virtio_pci"
  , "zram"
  , "fuse"
  , "loop"
  , "tun"
  , "ext4"
  , "btrfs" ]

def desktopKernelParams : List String :=
  [ "console=tty0"
  , "panic=30"
  , "oops=panic"
  , "softlockup_panic=1"
  , "quiet" ]

def desktopPersistPaths : List String :=
  [ "/persist/etc/ssh"
  , "/persist/etc/network"
  , "/persist/etc/wireguard"
  , "/persist/var/lib/dbus"
  , "/persist/var/lib/alsa"
  , "/persist/var/log/journal"
  , "/persist/home/user/.ssh"
  , "/persist/home/user/.config/shell"
  , "/persist/home/user/.config/editor"
  , "/persist/home/user/.config/desktop"
  , "/persist/home/user/.local/share/apps"
  , "/persist/home/user/.local/state/shell"
  , "/persist/home/user/.local/state/sandbox"
  , "/persist/home/user/.local/state/audio"
  , "/persist/home/user/.local/state/backup"
  , "/persist/home/user/.cache/mesa" ]

def desktopPackages : List Package :=
  [ { name := "leash"
      version := "0.2.0"
      source := .git "https://git.leanos.example/leash.git" "v0.2.0"
        "1111111111111111111111111111111111111111111111111111111111111111"
      gcKeep := 2 }
  , { name := "lean-grep"
      version := "0.2.0"
      source := .git "https://git.leanos.example/lean-grep.git" "v0.2.0"
        "2222222222222222222222222222222222222222222222222222222222222222"
      gcKeep := 2 }
  , { name := "lean-stat"
      version := "0.2.0"
      source := .url "https://dist.leanos.example/lean-stat-0.2.0.tar.zst"
        "3333333333333333333333333333333333333333333333333333333333333333"
      gcKeep := 2 }
  , { name := "lean-init"
      version := "0.2.0"
      source := .url "https://dist.leanos.example/lean-init-0.2.0.tar.zst"
        "4444444444444444444444444444444444444444444444444444444444444444"
      gcKeep := 3 }
  , { name := "lean-switch"
      version := "0.2.0"
      source := .url "https://dist.leanos.example/lean-switch-0.2.0.tar.zst"
        "5555555555555555555555555555555555555555555555555555555555555555"
      gcKeep := 3 }
  , { name := "martel"
      version := "0.2.0"
      source := .git "https://git.leanos.example/martel.git" "v0.2.0"
        "7777777777777777777777777777777777777777777777777777777777777777"
      gcKeep := 2 }
  , { name := "cleanker"
      version := "0.2.0"
      source := .git "https://git.leanos.example/cleanker.git" "v0.2.0"
        "8888888888888888888888888888888888888888888888888888888888888888"
      gcKeep := 2 } ]

def desktopMounts : List Mount :=
  [ { target := "/", fsType := "tmpfs", readOnly := false }
  , { target := "/proc", fsType := "proc", readOnly := false }
  , { target := "/sys", fsType := "sysfs", readOnly := false }
  , { target := "/dev", fsType := "devtmpfs", readOnly := false }
  , { target := "/tmp", fsType := "tmpfs", readOnly := false }
  , { target := "/run", fsType := "tmpfs", readOnly := false }
  , { target := "/leanos/store", fsType := "btrfs", readOnly := true }
  , { target := "/persist", fsType := "btrfs", readOnly := false }
  , { target := "/var", fsType := "btrfs", readOnly := false }
  , { target := "/boot", fsType := "vfat", readOnly := false } ]

def desktopCells : List SealedCell :=
  [ { name := "sandbox-cell"
      root := "/var/cells/sandbox"
      allowNet := false
      allowPaths := ["/run", "/tmp", "/persist/home/user/.local/state/sandbox"] } ]

def desktopServices : List Service :=
  [ { name := "udev"
      exec := "/leanos/bin/udev"
      args := ["--port", "5141", "--ready", "/run/udev.ready"]
      deps := []
      ports := [5141]
      cell := none
      readyFile := "/run/udev.ready" }
  , { name := "persist-binds"
      exec := "/leanos/bin/persist-binds"
      args := ["--port", "5142", "--ready", "/run/persist-binds.ready"]
      deps := ["udev"]
      ports := [5142]
      cell := none
      readyFile := "/run/persist-binds.ready" }
  , { name := "nftables"
      exec := "/leanos/bin/nftables"
      args := ["--port", "5143", "--ready", "/run/nftables.ready"]
      deps := ["persist-binds"]
      ports := [5143]
      cell := none
      readyFile := "/run/nftables.ready" }
  , { name := "wireguard-wg0"
      exec := "/leanos/bin/wireguard-wg0"
      args := ["--port", "51820", "--ready", "/run/wireguard-wg0.ready"]
      deps := ["nftables"]
      ports := [51820]
      cell := none
      readyFile := "/run/wireguard-wg0.ready" }
  , { name := "dbus"
      exec := "/leanos/bin/dbus"
      args := ["--port", "5144", "--ready", "/run/dbus.ready"]
      deps := ["udev"]
      ports := [5144]
      cell := none
      readyFile := "/run/dbus.ready" }
  , { name := "pipewire"
      exec := "/leanos/bin/pipewire"
      args := ["--port", "5145", "--ready", "/run/pipewire.ready"]
      deps := ["dbus"]
      ports := [5145]
      cell := none
      readyFile := "/run/pipewire.ready" }
  , { name := "networkmanager"
      exec := "/leanos/bin/networkmanager"
      args := ["--port", "5146", "--ready", "/run/networkmanager.ready"]
      deps := ["dbus", "nftables"]
      ports := [5146]
      cell := none
      readyFile := "/run/networkmanager.ready" }
  , { name := "display-session"
      exec := "/leanos/bin/display-session"
      args := ["--port", "5147", "--ready", "/run/display-session.ready"]
      deps := ["dbus", "pipewire"]
      ports := [5147]
      cell := none
      readyFile := "/run/display-session.ready" }
  , { name := "sshd"
      exec := "/leanos/bin/sshd"
      args := ["--port", "2222", "--ready", "/run/sshd.ready"]
      deps := ["networkmanager", "persist-binds"]
      ports := [2222]
      cell := none
      readyFile := "/run/sshd.ready" }
  , { name := "sandbox-worker"
      exec := "/leanos/bin/sandbox-worker"
      args := ["--port", "8788", "--ready", "/run/sandbox-worker.ready"]
      deps := ["sshd", "persist-binds"]
      ports := [8788]
      cell := some "sandbox-cell"
      readyFile := "/run/sandbox-worker.ready" } ]

def backupSync : Service :=
  { name := "backup-sync"
    exec := "/leanos/bin/backup-sync"
    args := ["--port", "8790", "--ready", "/run/backup-sync.ready"]
    deps := ["networkmanager", "persist-binds"]
    ports := [8790]
    cell := none
    readyFile := "/run/backup-sync.ready" }

def desktopMutableDirs : List MutableDir :=
  [ { path := "/var/lib/leanos", root := "/var", mode := 0o755 }
  , { path := "/var/log/leanos", root := "/var", mode := 0o755 }
  , { path := "/var/cells/sandbox", root := "/var", mode := 0o755 }
  , { path := "/persist/etc/ssh", root := "/persist", mode := 0o700 }
  , { path := "/persist/etc/network", root := "/persist", mode := 0o700 }
  , { path := "/persist/etc/wireguard", root := "/persist", mode := 0o700 }
  , { path := "/persist/var/lib/dbus", root := "/persist", mode := 0o755 }
  , { path := "/persist/home/user/.ssh", root := "/persist", mode := 0o700 }
  , { path := "/persist/home/user/.config/shell", root := "/persist", mode := 0o700 }
  , { path := "/persist/home/user/.local/state/sandbox", root := "/persist", mode := 0o700 }
  , { path := "/persist/home/user/.local/state/audio", root := "/persist", mode := 0o700 }
  , { path := "/persist/home/user/.local/state/backup", root := "/persist", mode := 0o700 } ]

def desktopMutableFiles : List MutableFile :=
  [ { path := "/var/lib/leanos/state.txt", root := "/var", mode := 0o644 }
  , { path := "/persist/home/user/.local/state/sandbox/status.json", root := "/persist", mode := 0o644 } ]

def desktopEtcFiles (gen : Nat) : List EtcFile :=
  [ { path := "/etc/hostname", content := "martel-desktop\n" }
  , { path := "/etc/leanos-gen", content := s!"{gen}\n" }
  , { path := "/etc/motd", content := s!"LeanOS generation {gen} (martel-desktop)\n" }
  , { path := "/etc/modprobe.d/martel-desktop.conf"
      content := "options loop max_loop=8\n" }
  , { path := "/etc/wireguard/wg0.conf"
      content := "[Interface]\nAddress = 198.51.100.2/24\nMTU = 1420\n" }
  , { path := "/etc/nftables.conf"
      content := "table inet filter {\n  chain input {\n    type filter hook input priority 0; policy drop;\n    iifname \"lo\" accept\n    iifname \"wg0\" accept\n  }\n}\n" } ]

def host : HostConfig :=
  { hostname := "martel-desktop"
    generation := 1
    packages := desktopPackages
    mounts := desktopMounts
    cells := desktopCells
    services := desktopServices
    mutableDirs := desktopMutableDirs
    mutableFiles := desktopMutableFiles
    etcFiles := desktopEtcFiles 1
    gc := { keepGens := 5, keepTagged := true }
    kernelModules := desktopKernelModules
    kernelParams := desktopKernelParams
    persistPaths := desktopPersistPaths }

def hostGen2 : HostConfig :=
  { host with
    generation := 2
    services := desktopServices ++ [backupSync]
    etcFiles := desktopEtcFiles 2 }

theorem valid : HostValid host = true := by decide

theorem validGen2 : HostValid hostGen2 = true := by decide

end ExampleDesktop
end LeanOS
