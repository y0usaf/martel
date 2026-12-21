namespace LeanOS.VmScripts

def x86Section : String := r#"has_line() {
  case "
$1
" in
    *"
$2
"*) return 0 ;;
  esac
  return 1
}
for b in lean-x86-hello lean-x86-arith lean-x86-stat lean-x86-grep; do
  test -x "/leanos/bin/$b"
done
echo "X86_BINS_PRESENT_OK=1"

X86_H=$(lean-x86-hello)
echo "X86_HELLO=$X86_H"
test "$X86_H" = "LEANOS_X86_ELF_VERIFIED: 0_C 0_GCC 0_LIBC"
X86_A=$(lean-x86-arith)
echo "X86_ARITH=$X86_A"
test "$X86_A" = "LEANOS_X86_ARITH_OK"

printf 'leanos\n' > /tmp/x86probe.txt
X86_STAT_OUT=$(lean-x86-stat /tmp/x86probe.txt)
has_line "$X86_STAT_OUT" 'type=file'
has_line "$X86_STAT_OUT" 'size=7'
has_line "$X86_STAT_OUT" 'uid=0'
X86_STAT_DIR=$(lean-x86-stat /leanos/store)
has_line "$X86_STAT_DIR" 'type=dir'
X86_STAT_MISSING_RC=0
lean-x86-stat /leanos/no-such-path > /dev/null 2>&1 || X86_STAT_MISSING_RC=$?
echo "X86_STAT_MISSING_RC=$X86_STAT_MISSING_RC"
test "$X86_STAT_MISSING_RC" = "1"
echo "X86_STAT_OK=1"

printf 'alpha\nLeanOS proved kernel\nbeta\n' > /tmp/x86sample.txt
X86_GREP_OUT=$(lean-x86-grep "proved" /tmp/x86sample.txt)
echo "X86_GREP_OUT=$X86_GREP_OUT"
test "$X86_GREP_OUT" = "LeanOS proved kernel"
X86_GREP_NOMATCH_RC=0
lean-x86-grep "zzz_absent" /tmp/x86sample.txt > /dev/null 2>&1 || X86_GREP_NOMATCH_RC=$?
test "$X86_GREP_NOMATCH_RC" = "1"
X86_GREP_MISSING_RC=0
lean-x86-grep "proved" /leanos/no-such-file > /dev/null 2>&1 || X86_GREP_MISSING_RC=$?
test "$X86_GREP_MISSING_RC" = "2"
echo "X86_GREP_RC=0/$X86_GREP_NOMATCH_RC/$X86_GREP_MISSING_RC"
echo "X86_GREP_OK=1"
"#

def vmScript : String := r#"#!/bin/sh
set -eu
export PATH=/leanos/bin:/bin
echo "=== LEANOS_E2E_START ==="
read -r GEN_BEFORE < /etc/leanos-gen
echo "GEN_BEFORE=$GEN_BEFORE"
test "$GEN_BEFORE" = "1"
echo "STAT_CURRENT=$(lean-stat /leanos/current)"
echo "STORE_STAT=$(lean-stat --store --json)"

test -f /run/klogd.ready
test -f /run/statd.ready
test -f /run/healthd.ready
test ! -f /run/metricsd.ready
echo "DAG_GEN1_OK=1"

if (echo x > /leanos/store/ro_breach) 2>/dev/null; then
  echo "RO_STORE_FAIL=writable"
  exit 11
fi
echo "RO_STORE_ENFORCED=1"

echo "mutable_ok" > /var/lib/leanos/probe.txt
read -r PROBE < /var/lib/leanos/probe.txt
test "$PROBE" = "mutable_ok"
echo "MUTABLE_DIR_OK=1"

"# ++ x86Section ++ r#"
printf 'alpha\nLeanOS proved kernel\nbeta\n' > /tmp/sample.txt
GREP_OUT=$(lean-grep -F -i "leanos proved" /tmp/sample.txt)
echo "LEAN_GREP_OUT=$GREP_OUT"
test "$GREP_OUT" = "LeanOS proved kernel"

REPL_JSON=$(printf '{"code":"cd /var/lib/leanos"}\n{"code":"write /var/lib/leanos/r.txt hello_lean"}\n{"code":"patch /var/lib/leanos/r.txt hello_lean hello_leanos"}\n{"code":"read /var/lib/leanos/r.txt"}\n' | leash-core --json --sandbox /var/lib/leanos)
printf '%s\n' "$REPL_JSON" | lean-grep -F "hello_leanos" > /dev/null
BAD_SANDBOX=$(printf '{"code":"write /tmp/escape.txt pwned"}\n' | leash-core --json --sandbox /var/lib/leanos)
printf '%s\n' "$BAD_SANDBOX" | lean-grep -F '"ok":false' > /dev/null
test ! -f /tmp/escape.txt
echo "LEAN_REPL_OK=1"

lean-switch activate 2
read -r GEN_AFTER_SWITCH < /etc/leanos-gen
echo "GEN_AFTER_SWITCH=$GEN_AFTER_SWITCH"
test "$GEN_AFTER_SWITCH" = "2"
test -f /run/metricsd.ready
test -f /run/klogd.ready
test -f /run/statd.ready
test -f /run/healthd.ready
echo "SWITCH_GEN2_OK=1"

lean-switch rollback
read -r GEN_AFTER_ROLLBACK < /etc/leanos-gen
echo "GEN_AFTER_ROLLBACK=$GEN_AFTER_ROLLBACK"
test "$GEN_AFTER_ROLLBACK" = "1"
test ! -f /run/metricsd.ready
test ! -f /run/svc/metricsd.pid
test -f /run/klogd.ready
test -f /run/statd.ready
test -f /run/healthd.ready
echo "ROLLBACK_GEN1_ZERO_RESIDUE_OK=1"

echo "LEANOS_E2E_PASS"
"#

def desktopScript : String := r#"#!/bin/sh
set -eu
export PATH=/leanos/bin:/bin
echo "=== LEANOS_DESKTOP_E2E_START ==="
read -r LIVE_HOST < /proc/sys/kernel/hostname
read -r ETC_HOST < /etc/hostname
echo "HOSTNAME_LIVE=$LIVE_HOST"
echo "HOSTNAME_ETC=$ETC_HOST"
test "$LIVE_HOST" = "martel-desktop"
test "$ETC_HOST" = "martel-desktop"
echo "HOSTNAME_OK=1"

read -r GEN_BEFORE < /etc/leanos-gen
echo "GEN_BEFORE=$GEN_BEFORE"
test "$GEN_BEFORE" = "1"

test -s /leanos/current/kernel-modules.spec
test -s /leanos/current/persist.spec
test -s /leanos/current/services.order
echo "SPECS_PRESENT_OK=1"

for s in udev persist-binds nftables wireguard-wg0 dbus pipewire networkmanager display-session sshd sandbox-worker; do
  test -f "/run/$s.ready"
done
test ! -f /run/backup-sync.ready
echo "DESKTOP_DAG_GEN1_OK=1"

if (echo x > /leanos/store/ro_breach) 2>/dev/null; then
  echo "RO_STORE_FAIL=writable"
  exit 11
fi
echo "RO_STORE_ENFORCED=1"

MUT_COUNT=0
while read -r kind mpath mmode; do
  [ -n "$kind" ] || continue
  if [ "$kind" = "dir" ]; then
    test -d "$mpath"
    echo "ok" > "$mpath/.probe"
    read -r pv < "$mpath/.probe"
    test "$pv" = "ok"
  elif [ "$kind" = "file" ]; then
    test -f "$mpath"
    echo "ok" > "$mpath"
    read -r pv < "$mpath"
    test "$pv" = "ok"
  fi
  MUT_COUNT=$((MUT_COUNT + 1))
done < /leanos/current/mutable.spec
echo "MUTABLE_CHECKED=$MUT_COUNT"
test "$MUT_COUNT" -ge 10
echo "MUTABLE_PATHS_OK=1"

PERSIST_COUNT=0
while IFS= read -r pp; do
  [ -n "$pp" ] || continue
  test -d "$pp"
  echo "persist_ok" > "$pp/.persist_probe"
  read -r pv < "$pp/.persist_probe"
  test "$pv" = "persist_ok"
  PERSIST_COUNT=$((PERSIST_COUNT + 1))
done < /leanos/current/persist.spec
echo "PERSIST_CHECKED=$PERSIST_COUNT"
test "$PERSIST_COUNT" -ge 15
echo "PERSIST_ALLOWLIST_OK=1"

"# ++ x86Section ++ r#"
lean-switch activate 2
read -r GEN_AFTER_SWITCH < /etc/leanos-gen
echo "GEN_AFTER_SWITCH=$GEN_AFTER_SWITCH"
test "$GEN_AFTER_SWITCH" = "2"
for s in udev persist-binds nftables wireguard-wg0 dbus pipewire networkmanager display-session sshd sandbox-worker backup-sync; do
  test -f "/run/$s.ready"
done
echo "DESKTOP_SWITCH_GEN2_OK=1"

lean-switch rollback
read -r GEN_AFTER_ROLLBACK < /etc/leanos-gen
echo "GEN_AFTER_ROLLBACK=$GEN_AFTER_ROLLBACK"
test "$GEN_AFTER_ROLLBACK" = "1"
test ! -f /run/backup-sync.ready
test ! -f /run/svc/backup-sync.pid
for s in udev persist-binds nftables wireguard-wg0 dbus pipewire networkmanager display-session sshd sandbox-worker; do
  test -f "/run/$s.ready"
done
echo "DESKTOP_ROLLBACK_GEN1_ZERO_RESIDUE_OK=1"

echo "LEANOS_DESKTOP_E2E_PASS"
"#

end LeanOS.VmScripts
