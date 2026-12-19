#!/bin/bash
# RFC 0001 acceptance: each broken input must exit nonzero with a diagnostic and publish no artifacts.
# Builds throwaway crates under rattle/scratch/ (git-ignored). Run after `cargo build` and
# `eval "$(scripts/setup-toolchain.sh --env)"`.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
bin=$root/target/debug/rattle-evm
scratch=$root/rattle/scratch
work=$root/.toolchain/failure-cases
out=$work/out          # must stay empty: no case may publish artifacts
rm -rf "$work"; mkdir -p "$out"
trap 'rm -rf "$work" "$scratch" "$root"/rattle/gen/{false_post,narrow_pre,wraps}_evm_*' EXIT
rm -rf "$scratch"
failures=0

crate() { # NAME BODY-OF-lib.rt
  mkdir -p "$scratch/$1/src" "$scratch/$1/proofs"
  sed "s/counter/$1/" rattle/examples/counter/BUILD.bazel > "$scratch/$1/BUILD.bazel"
  cp rattle/examples/counter/proofs/Lib.antt "$scratch/$1/proofs/"
  printf '%s\n' "$2" > "$scratch/$1/src/lib.rt"
}

expect_failure() { # NAME PATTERN COMMAND...
  local name=$1 pattern=$2; shift 2
  local log=$out/$name.log
  "$@" > "$log" 2>&1
  local status=$?
  local published=$(find "$out" -mindepth 1 -maxdepth 1 -type d | wc -l)
  if [ $status -ne 0 ] && grep -qE "$pattern" "$log" && [ "$published" -eq 0 ]; then
    echo "PASS $name: $(grep -E "$pattern" "$log" | head -1 | cut -c1-160)"
  else
    echo "FAIL $name (exit $status, $published artifact dirs, pattern /$pattern/)"; tail -5 "$log"; failures=$((failures + 1))
  fi
}

crate false_post '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 2 }
{
    x + 1
}'
expect_failure "false postcondition" 'ERROR|bazel build .* failed' "$bin" build rattle/scratch/false_post --out "$out"

crate narrow_pre '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 100 }
    ensures { result ≡ x + 1 }
{
    x + 1
}'
expect_failure "precondition stricter than the guard" 'Checking the theorem of //gen/narrow_pre_evm_guard' "$bin" build rattle/scratch/narrow_pre --out "$out"

crate wraps '#[total]
pub fn increment(x: u8) -> u8
    ensures { result ≡ (x + 1) % 256 }
{
    x.wrapping_add(1)
}'
expect_failure "unsupported operation" 'wraps::increment: .*unsupported' "$bin" build rattle/scratch/wraps --out "$out"

# Corrupt and foreign MIR, read by the exporter itself.
rtm=$(cd rattle && bazelisk cquery --output=files //examples/counter:increment.export --output_groups=mir 2>/dev/null | head -1)
rtm=$root/rattle/$rtm
# Bazel builds the exporter as a tool, in its exec configuration.
exporter=$(find -L "$(cd rattle && bazelisk info output_path 2>/dev/null)" -path '*exec*/bin/export/rattle_evm_export' -type f | head -1)
head -c 100 "$rtm" > "$work/truncated.rtm"
expect_failure "truncated MIR" 'damaged' "$exporter" --crate counter --function increment --output "$work/x" "$work/truncated.rtm"
python3 -I -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[-3] ^= 0x40; open(sys.argv[2], "wb").write(b)' "$rtm" "$work/flipped.rtm"
expect_failure "MIR with a flipped byte" 'damaged' "$exporter" --crate counter --function increment --output "$work/x" "$work/flipped.rtm"
sed 's/^rattle [0-9a-f]\{4\}/rattle ffff/' "$rtm" > "$work/otherc.rtm"
expect_failure "MIR from another compiler" 'another version of the compiler' "$exporter" --crate counter --function increment --output "$work/x" "$work/otherc.rtm"
expect_failure "missing function" 'has no function counter::nope' "$exporter" --crate counter --function nope --output "$work/x" "$rtm"
rm -f "$work"/*.rtm "$work/x"

# A different compiler than the one pinned in rattle/COMPILER_HASH.
cp rattle/COMPILER_HASH "$work/pin"
echo 0123456789abcdef > rattle/COMPILER_HASH
expect_failure "wrong compiler version" 'pins compiler 0123456789abcdef' "$bin" build rattle/examples/counter --out "$out"
mv "$work/pin" rattle/COMPILER_HASH

# solc: the wrong release, and a pinned-looking solc whose JSON reports an error.
printf '#!/bin/sh\necho "Version: 0.8.29+commit.ab55807c.Linux.g++"\n' > "$work/solc-old"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "Version: 0.8.30+commit.73712a01.Linux.g++"; exit; }\ncat >/dev/null\necho '"'"'{"errors":[{"severity":"error","formattedMessage":"injected failure"}]}'"'"'\n' > "$work/solc-bad"
chmod +x "$work/solc-old" "$work/solc-bad"
expect_failure "wrong solc version" 'requires solc 0.8.30' "$bin" build rattle/examples/counter --out "$out" --solc "$work/solc-old"
expect_failure "failed solc invocation" 'injected failure' "$bin" build rattle/examples/counter --out "$out" --solc "$work/solc-bad"
rm -f "$work/solc-old" "$work/solc-bad"

echo "failure cases: $failures failed"
exit $((failures > 0))
