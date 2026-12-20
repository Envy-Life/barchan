#!/usr/bin/env bash
# Negative controls for the RFC 0008 token theorems.
#
#   verification/token-mutants.sh <token-dir> <token-deployment.json> <token_alt-dir> <token_alt-deployment.json>
#
# Four runtime mutants, each one of the bugs RFC 0008's fixture table names:
#
#   allowance-keys  approve writes allowance[spender][owner]   (0x1f2 CALLER→DUP6, 0x1f8 DUP5→CALLER)
#   omitted-debit   transfer writes the debit under root 3     (0x328 PUSH1 0x01 → 0x03)
#   self-credit     a self-transfer takes the two-slot path    (0x267 PUSH0 → DUP1)
#   zero-log        transfer skips its log for amount zero     (0x2c4 jumps to a block appended at 0x5e8)
#
# Each must (a) fail check.sh with RUNTIME_NOT_PROVED, (b) disagree with the token record when
# replayed through the model, and (c) break the kernel proof when its bytes replace the literal in a
# copy of the proof project. The copy regenerates the decode facts from the mutant bytes, so the
# failure is in the path proofs, not in a stale fact. The deployment controls: a record with one
# changed constructor argument, one with a shortened argument, one with no steps, one without the
# storage after each step, the token_alt record for the token, and token_alt itself. The binding
# controls change one file or field of a resealed copy of the token: its creation code, the ABI,
# an endpoint, the plan's roots, its events, the wrapper kind and the crate name.
# Exit 0 only when every control behaves as expected. The kernel part rebuilds the token proofs
# four times and takes several minutes each.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
usage="usage: token-mutants.sh <token-dir> <token-deployment.json> <token_alt-dir> <token_alt-deployment.json>"
(($# == 4)) || { echo "$usage" >&2; exit 1; }
token=$(cd "$1" && pwd); record=$(realpath -- "$2")
token_alt=$(cd "$3" && pwd); record_alt=$(realpath -- "$4")

if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
fi
for tool in lake jq python3 sha256sum; do
  command -v "$tool" >/dev/null || { echo "$tool is not installed" >&2; exit 1; }
done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$here" && lake build >"$work/build.log" 2>&1) || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/rattle-verify
failures=0

sha() { sha256sum "$1" | cut -d' ' -f1; }

# Rewrite every output digest, and the input digests, from the files as they now are.
reseal() {
  local d=$1 tmp
  tmp=$(mktemp)
  jq --arg mir "$(sha "$d/mir.txt")" --arg evm "$(sha "$d/EVM.json")" \
    '.inputs.mir_export.sha256 = $mir | .inputs["EVM.json"].sha256 = $evm' "$d/build.json" >"$tmp"
  for f in $(jq -r '.outputs | keys[]' "$tmp"); do
    jq --arg f "$f" --arg h "$(sha "$d/$f")" '.outputs[$f].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  done
  mv "$tmp" "$d/build.json"
}

# mutate <dir> <name>: write runtime.hex and creation.hex of mutant <name> into <dir>.
# The creation code is the 0x8c-byte constructor followed by the runtime; a longer runtime also
# moves the three PUSH2 operands that hold its length.
mutate() {
  python3 - "$1" "$2" <<'EOF'
import sys
d, name = sys.argv[1], sys.argv[2]
read = lambda f: bytearray.fromhex(open(f"{d}/{f}").read().strip().removeprefix("0x"))
rt, cr = read("runtime.hex"), read("creation.hex")
assert cr[0x8c:] == rt, "creation.hex does not end with runtime.hex"
ctor = cr[:0x8c]
def patch(off, old, new):
    assert rt[off:off + len(old)] == bytes(old), f"{name}: byte 0x{off:x} is {rt[off:off+len(old)].hex()}"
    rt[off:off + len(old)] = bytes(new)
if name == "allowance-keys":
    patch(0x1f2, [0x33], [0x85]); patch(0x1f8, [0x84], [0x33])
elif name == "omitted-debit":
    patch(0x328, [0x01], [0x03])
elif name == "self-credit":
    patch(0x267, [0x5f], [0x80])
elif name == "zero-log":
    end = len(rt)
    patch(0x2c4, [0x60, 0x20, 0x5f, 0xa3], [0x61, end >> 8, end & 0xff, 0x56])
    tail = [0x60, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]          # return the word 1
    skip = end + 12 + len(tail)
    rt += bytes([0x5b, 0x60, 0x20, 0x5f, 0x5f, 0x51, 0x15, 0x61, skip >> 8, skip & 0xff, 0x57, 0xa3] + tail
                + [0x5b, 0x50, 0x50, 0x50, 0x50, 0x50] + tail)
    for off in (0x07, 0x63, 0x6b):
        assert ctor[off:off + 2] == bytes([end >> 8, end & 0xff])
        ctor[off:off + 2] = bytes([len(rt) >> 8, len(rt) & 0xff])
else:
    sys.exit(f"unknown mutant {name}")
open(f"{d}/runtime.hex", "w").write("0x" + rt.hex() + "\n")
open(f"{d}/creation.hex", "w").write("0x" + (ctor + rt).hex() + "\n")
EOF
}

# literal <TokenBytes.lean> <runtime.hex> <creation.hex>: replace both literals.
literal() {
  python3 - "$@" <<'EOF'
import re, sys
path, rt, cr = sys.argv[1:]
src = open(path).read()
def lst(f):
    b = bytes.fromhex(open(f).read().strip().removeprefix("0x"))
    rows = [", ".join(f"0x{x:02x}" for x in b[i:i + 16]) for i in range(0, len(b), 16)]
    return "[\n  " + ",\n  ".join(rows) + "]"
for name, f in (("token", rt), ("tokenCreation", cr)):
    src, n = re.subn(rf"(def {name} : List UInt8 := )\[[^\]]*\]", lambda m: m.group(1) + lst(f), src)
    assert n == 1, name
open(path, "w").write(src)
EOF
}

# The copy of the proof project the kernel controls rebuild. Its literal must round-trip.
kernel=$work/kernel
mkdir "$kernel"
(cd "$here" && tar --exclude=./reports --exclude=./evidence -cf - .) | (cd "$kernel" && tar -xf -)
cp "$kernel/RattleVerify/TokenBytes.lean" "$work/TokenBytes.orig"
literal "$kernel/RattleVerify/TokenBytes.lean" "$token/runtime.hex" "$token/creation.hex"
cmp -s "$kernel/RattleVerify/TokenBytes.lean" "$work/TokenBytes.orig" ||
  { echo "FAIL the literal rewrite does not reproduce TokenBytes.lean" >&2; exit 1; }

# kernel_rejects <dir>: the token proofs fail over these bytes. Prints the first error location.
kernel_rejects() {
  cp "$work/TokenBytes.orig" "$kernel/RattleVerify/TokenBytes.lean"
  literal "$kernel/RattleVerify/TokenBytes.lean" "$1/runtime.hex" "$1/creation.hex"
  "$verify" decode-facts "$1/runtime.hex" >"$kernel/RattleVerify/Proof/TokenDecode.lean"
  if (cd "$kernel" && lake build RattleVerify.Proof.TokenCreate >"$work/kernel.log" 2>&1); then
    return 1
  fi
  grep -oE 'RattleVerify/[A-Za-z/]+\.lean:[0-9]+' "$work/kernel.log" | head -1
}

# replay_disagrees <dir>: the model, run on these bytes, disagrees with the token record.
replay_disagrees() {
  local status=0
  "$verify" replay "$1/creation.hex" "$record" 0 1 2 >"$work/replay.tsv" 2>"$work/replay.err" || status=$?
  ((status == 2)) || return 1
  local cx
  cx=$(awk -F'\t' '$2 !~ /^deploy/ && !($3 == $4 && $4 == $5 && $6 == "ok") { print $1 " " $2; exit }' "$work/replay.tsv")
  [[ -n $cx ]] && echo "$cx"
}

# bind_code <dir>: the MISMATCH code the binder exits 2 with, `bound` for exit 0, or `exit N`.
bind_code() {
  local status=0 err
  (cd "$1" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) >"$work/sums"
  err=$("$verify" bind "$1" "$work/sums" 2>&1 >/dev/null) || status=$?
  case $status in
    0) echo bound ;;
    2) grep -oE 'MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 ;;
    *) echo "exit $status" ;;
  esac
}

# check_code <dir> [check.sh args…]: the MISMATCH code check.sh exits 2 with, or `exit N`.
check_code() {
  local d=$1 status=0 err
  shift
  err=$("$here/check.sh" "$d" "$@" --out "$work/report-$RANDOM" 2>&1 >/dev/null) || status=$?
  if ((status == 2)); then grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2
  else echo "exit $status"; fi
}

report() {
  if (($1)); then echo "ok   $2"; else echo "FAIL $2"; failures=$((failures + 1)); fi
}

for m in allowance-keys omitted-debit self-credit zero-log; do
  d=$work/$m
  cp -r "$token" "$d"
  mutate "$d" "$m"
  reseal "$d"
  ok=1
  got=$(check_code "$d" --deployment "$record")
  line="$m: check.sh $got"
  [[ $got == RUNTIME_NOT_PROVED ]] || ok=0
  if cx=$(replay_disagrees "$d"); then line+="; model disagrees with the record at line $cx"
  else line+="; MODEL AGREES"; ok=0; fi
  if at=$(kernel_rejects "$d"); then line+="; kernel rejects ($at)"
  else line+="; KERNEL ACCEPTS"; ok=0; fi
  report $ok "$line"
done

# A constructor argument the record says was deployed but was not: the supply of the first
# successful deployment, plus one.
bad=$work/bad-args.json
python3 - "$record" >"$bad" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
step = next(s for s in r["steps"] if s["kind"] == "deploy" and s["status"] == 1)
step["args"] = step["args"][:-1] + "%x" % ((int(step["args"][-1], 16) + 1) % 16)
json.dump(r, sys.stdout)
EOF
got=$(check_code "$token" --deployment "$bad")
report "$([[ $got == DEPLOYMENT_MISMATCH ]] && echo 1 || echo 0)" "constructor-argument: check.sh $got (expected DEPLOYMENT_MISMATCH)"
# record_control <name> <jq or python3 edit of the record>: check.sh rejects the edited record.
record_control() {
  local f=$work/$1.json
  python3 -c "$2" "$record" >"$f"
  got=$(check_code "$token" --deployment "$f")
  report "$([[ $got == DEPLOYMENT_MISMATCH ]] && echo 1 || echo 0)" "$1: check.sh $got (expected DEPLOYMENT_MISMATCH)"
}
record_control short-argument '
import json, sys
r = json.load(open(sys.argv[1]))
step = next(s for s in r["steps"] if s["kind"] == "deploy" and s["status"] == 1)
step["args"] = step["args"][:-2]
json.dump(r, sys.stdout)'
record_control no-steps '
import json, sys
r = json.load(open(sys.argv[1])); r["steps"] = []; json.dump(r, sys.stdout)'
record_control no-storage '
import json, sys
r = json.load(open(sys.argv[1]))
for s in r["steps"]: s.pop("storage_after", None)
json.dump(r, sys.stdout)'
got=$(check_code "$token" --deployment "$record_alt")
report "$([[ $got == DEPLOYMENT_MISMATCH ]] && echo 1 || echo 0)" "alt-record: check.sh $got (expected DEPLOYMENT_MISMATCH)"
got=$(check_code "$token_alt" --deployment "$record_alt")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" "token_alt: check.sh $got (expected RUNTIME_NOT_PROVED)"
got=$(check_code "$token")
report "$([[ $got == "exit 1" ]] && echo 1 || echo 0)" "no-record: check.sh $got (expected exit 1)"

# binding_control <name> <expected code> <python3 edit of the copy's directory>: the binder rejects a
# resealed copy of the token with one change.
binding_control() {
  local d=$work/bind-$1
  rm -rf "$d"; cp -r "$token" "$d"
  python3 -c "$3" "$d" "$token_alt"
  reseal "$d"
  got=$(bind_code "$d")
  report "$([[ $got == "$2" ]] && echo 1 || echo 0)" "$1: bind $got (expected $2)"
}
edit_json='
import json, sys
d = sys.argv[1]
def edit(name, f):
    j = json.load(open(f"{d}/{name}")); f(j); json.dump(j, open(f"{d}/{name}", "w"), indent=2)
def plan(f):
    edit("EVM.json", f); edit("build.json", lambda b: f(b["wrapper"]))
'
got=$(bind_code "$token")
report "$([[ $got == bound ]] && echo 1 || echo 0)" "token: bind $got (expected bound)"
binding_control alt-creation CREATION_MISMATCH '
import shutil, sys; shutil.copy(sys.argv[2] + "/creation.hex", sys.argv[1] + "/creation.hex")'
binding_control abi-payable ABI_MISMATCH "$edit_json"'
edit("abi.json", lambda a: [f.update(stateMutability="payable") for f in a if f.get("name") == "transfer"])'
binding_control endpoint-pure ABI_MISMATCH "$edit_json"'
edit("build.json", lambda b: [e.update(mutability="pure") for e in b["endpoints"] if e["name"] == "transfer"])'
binding_control plan-root PLAN_MISMATCH "$edit_json"'
plan(lambda w: w["state"][2].update(root=5))'
binding_control plan-events PLAN_MISMATCH "$edit_json"'
plan(lambda w: w.update(events=[]))'
binding_control wrapper-kind WRAPPER_MISMATCH "$edit_json"'
plan(lambda w: w.update(kind="library"))'
binding_control crate-name MANIFEST_FIELD "$edit_json"'
edit("build.json", lambda b: b["contract"].update(crate="not_token"))'

# The primary report cannot be reused or overwritten.
"$here/check.sh" "$token" --deployment "$record" --out "$work/primary" >/dev/null
status=0
err=$("$here/check.sh" "$token" --deployment "$record" --out "$work/primary" 2>&1 >/dev/null) || status=$?
report "$([[ $status == 2 && $err == *REPORT_EXISTS* ]] && echo 1 || echo 0)" "report-reuse: exit $status (expected REPORT_EXISTS)"

if ((failures)); then echo "$failures control(s) misbehaved" >&2; exit 1; fi
echo "all token controls behave as expected"
