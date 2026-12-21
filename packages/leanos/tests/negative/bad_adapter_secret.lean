import LeanOS.Hosts.Gen1

open LeanOS

def badHost : HostConfig :=
  { Gen1.host with
    packages := Gen1.basePackages ++
      [ { name := "leaky-pkg"
          version := "1.0.0"
          source := .url "https://example.com/pkg.tar.gz?token=supersecret"
            "6666666666666666666666666666666666666666666666666666666666666666"
          gcKeep := 1 } ] }

theorem invalid : HostValid badHost = true := by decide
