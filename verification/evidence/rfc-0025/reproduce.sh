#!/bin/bash
# RFC 0025: rebuild counter, add_two, token, token_alt and pool in both solc profiles, in both profile
# orders, warm and (with --clean) after `bazel clean`, into fresh output directories, and show that every
# profile reproduces the same bytes. Default bytes must also equal the committed rfc-0020 evidence.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   verification/evidence/rfc-0025/reproduce.sh OUT [--clean]
#
# Passes (each into OUT/<pass>/<profile>/):
#   without --clean: warm-AB (default then optimized), warm-BA (optimized then default)
#   with --clean:    clean-AB, warm-BA, clean-BA, warm-AB; a clean pass runs `bazel clean` in rattle/ first.
#                    The Rattle compiler cache in ~/.cache/rattle-evm is kept, so no Rattle bootstrap.
#
# Writes OUT/provenance.tsv (one row per pass, profile and crate: compiler identity, target, settings,
# input digest, raw creation/runtime SHA-256 and sizes, build.json digest), OUT/builds.tsv (wall time and
# peak RSS of every build), OUT/tools.txt (full `solc --version`) and OUT/checks.txt. Exits 0 only when
# every check holds: one byte set per profile and crate, default bytes and build.json equal to
# verification/evidence/rfc-0020/digests.tsv, each profile's exact settings, and an unsupported profile
# rejected with a nonzero exit before building.
set -uo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
cd "$root" || exit 1
# shellcheck source=verification/lib.sh
source verification/lib.sh
require_tools jq xxd sha256sum realpath

usage="usage: verification/evidence/rfc-0025/reproduce.sh OUT [--clean]"
out="" clean=0
for arg in "$@"; do
  case $arg in
    --clean) clean=1 ;;
    -*) die "$usage" ;;
    *) [ -z "$out" ] || die "$usage"; out=$arg ;;
  esac
done
[ -n "$out" ] || die "$usage"
out=$(realpath -m -- "$out")
[ ! -e "$out" ] || die "$out already exists"
mkdir -p "$out" || exit 1

bin=$root/target/debug/rattle-evm
solc_bin=${RATTLE_EVM_SOLC:-solc}
bazel_bin=${RATTLE_EVM_BAZEL:-bazel}
cargo build --locked --quiet || die "cargo build failed"
crates=(counter add_two token token_alt pool)
committed=verification/evidence/rfc-0020/digests.tsv
default_evm='{"target":"cancun","optimizer":false}'
optimized_evm='{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}'
if ((clean)); then passes=(clean-AB warm-BA clean-BA warm-AB); else passes=(warm-AB warm-BA); fi

{
  echo "revision $(git rev-parse HEAD)"
  echo "dirty $(git status --porcelain | wc -l | tr -d ' ') paths"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  "$bin" --version
  echo "rattle $(git -C vendor/rattle rev-parse HEAD)"
  echo "compiler_hash $(cat rattle/COMPILER_HASH)"
  "$solc_bin" --version | sed 's/^/solc /'
  echo "bazel $("$bazel_bin" --version)"
} > "$out/tools.txt"

failures=0
note() { echo "$*" | tee -a "$out/checks.txt"; }
flunk() { note "FAIL $*"; failures=$((failures + 1)); }

# raw_digest HEXFILE: "sha256 size" of the decoded bytes.
raw_digest() {
  local hex
  hex=$(tr -d '\n' < "$1")
  hex=${hex#0x}
  printf '%s %d' "$(xxd -r -p <<< "$hex" | sha256sum | cut -d' ' -f1)" $((${#hex} / 2))
}

printf 'pass\tprofile\tcrate\tsolc\ttarget\tevm\tinputs_sha256\tcrate_mir_sha256\tcreation_sha256\tcreation_bytes\truntime_sha256\truntime_bytes\tbuild_json_sha256\n' > "$out/provenance.tsv"
printf 'pass\tprofile\tcrate\twall_s\tpeak_rss_kib\n' > "$out/builds.tsv"
for pass in "${passes[@]}"; do
  case $pass in
    *-AB) profiles=(default optimized) ;;
    *-BA) profiles=(optimized default) ;;
  esac
  if [[ $pass == clean-* ]]; then
    note "$pass: bazel clean in rattle/"
    (cd rattle && "$bazel_bin" clean) > "$out/$pass-bazel-clean.log" 2>&1 || flunk "$pass: bazel clean"
  fi
  for profile in "${profiles[@]}"; do
    dir=$out/$pass/$profile
    mkdir -p "$dir"
    for c in "${crates[@]}"; do
      log=$out/$pass/$profile-$c.log
      if ! /usr/bin/time -q -f '%e %M' -o "$out/time.tmp" "$bin" build "rattle/examples/$c" --profile "$profile" --out "$dir" > "$log" 2>&1; then
        flunk "$pass $profile $c: build failed (see $log)"
        continue
      fi
      read -r wall rss < "$out/time.tmp"
      printf '%s\t%s\t%s\t%s\t%s\n' "$pass" "$profile" "$c" "$wall" "$rss" >> "$out/builds.tsv"
      a=$dir/$c
      read -r cs cn <<< "$(raw_digest "$a/creation.hex")"
      read -r rs rn <<< "$(raw_digest "$a/runtime.hex")"
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$pass" "$profile" "$c" \
        "$(jq -r .tools.solc "$a/build.json")" "$(jq -r .evm.target "$a/build.json")" "$(jq -c .evm "$a/build.json")" \
        "$(jq -cS .inputs "$a/build.json" | sha256sum | cut -d' ' -f1)" "$(jq -r .inputs.crate_mir.sha256 "$a/build.json")" \
        "$cs" "$cn" "$rs" "$rn" "$(sha256sum < "$a/build.json" | cut -d' ' -f1)" >> "$out/provenance.tsv"
    done
  done
done
rm -f "$out/time.tmp"

# 1. One byte set, one build.json, one settings object per profile and crate across every pass and order.
for profile in default optimized; do
  want_evm=$default_evm
  [ "$profile" = optimized ] && want_evm=$optimized_evm
  for c in "${crates[@]}"; do
    rows=$(awk -F'\t' -v p="$profile" -v c="$c" '$2 == p && $3 == c { print $4, $6, $7, $9, $10, $11, $12, $13 }' "$out/provenance.tsv" | sort -u)
    n=$(awk -F'\t' -v p="$profile" -v c="$c" '$2 == p && $3 == c' "$out/provenance.tsv" | wc -l)
    if [ "$n" -ne "${#passes[@]}" ]; then
      flunk "$profile $c: $n of ${#passes[@]} passes built"
    elif [ "$(wc -l <<< "$rows")" -ne 1 ]; then
      flunk "$profile $c: passes differ"; printf '%s\n' "$rows" >> "$out/checks.txt"
    else
      note "ok   $profile $c: identical in all $n passes (creation $(cut -d' ' -f4 <<< "$rows" | cut -c1-16)…, runtime $(cut -d' ' -f6 <<< "$rows" | cut -c1-16)…)"
    fi
    evm=$(awk -F'\t' -v p="$profile" -v c="$c" '$2 == p && $3 == c { print $6; exit }' "$out/provenance.tsv")
    [ "$evm" = "$want_evm" ] || flunk "$profile $c: build.json evm is $evm, expected $want_evm"
  done
done

# 2. Default output, build.json included, equals the committed rfc-0020 digests; the optimized bytes differ.
for c in "${crates[@]}"; do
  for f in creation.hex runtime.hex build.json; do
    want=$(awk -F'\t' -v c="$c" -v f="$f" '$1 == c && $2 == f { print $3 }' "$committed")
    got=$(sha256sum < "$out/${passes[0]}/default/$c/$f" | cut -d' ' -f1)
    if [ -n "$want" ] && [ "$got" = "$want" ]; then
      note "ok   default $c/$f equals $committed"
    else
      flunk "default $c/$f is $got, committed ${want:-missing}"
    fi
  done
  if cmp -s "$out/${passes[0]}/default/$c/runtime.hex" "$out/${passes[0]}/optimized/$c/runtime.hex"; then
    flunk "optimized $c runtime equals the default runtime"
  fi
done

# 3. An unsupported profile fails explicitly, and writes nothing.
if "$bin" build rattle/examples/counter --profile fast --out "$out/unsupported" > "$out/unsupported.log" 2>&1; then
  flunk "--profile fast was accepted"
elif [ -e "$out/unsupported" ]; then
  flunk "--profile fast wrote $out/unsupported"
else
  note "ok   --profile fast rejected: $(grep -m1 -i 'invalid value' "$out/unsupported.log" || head -1 "$out/unsupported.log")"
fi

note "passes: ${passes[*]}"
note "failures: $failures"
[ "$failures" -eq 0 ]
