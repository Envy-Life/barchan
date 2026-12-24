#!/bin/bash
# RFC 0031 acceptance for the team workflow, on copies of examples/team-workspace.
#
# Usage:
#   scripts/team-workflow-check.sh [--prefix DIR] [--out DIR]
#
# Options:
#   --prefix DIR  Use this installed prefix for the second developer instead of installing one. It must come from
#                 `scripts/setup-toolchain.sh --rattle --lean --install DIR` in this checkout as it is now.
#   --out DIR     Copy the reports there.
#   -h, --help    Show this help text.
#
#   author   builds, changes the library, is stopped by the lock, updates it, and rebuilds only what changed;
#   sixteen  builds a project with the same name as one of the author's, at the same time, for another constant;
#   second   clones the author's commit, with only an installed prefix, an empty HOME and empty caches, runs ci.sh,
#            and gets the same bytes. The same script then refuses each kind of tampering.
#
# Then both constants are deployed to a disposable Anvil node, and `verify` checks the evidence for x + 17 against each.
# Every expectation is asserted. The exit status is nonzero if any fails. The prefix is installed while the author works.
# One Bazel build runs at a time, except for the two that must be concurrent. Run `scripts/setup-toolchain.sh --rattle --lean` first. Needs network access for Bazel's
# external repositories, and about 10 GB of temporary disk.
set -euo pipefail

usage() { sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; }

prefix=
out=
while [ $# -gt 0 ]; do
  case $1 in
    --prefix) prefix=$(cd "$2" && pwd -P); shift ;;
    --out) mkdir -p "$2"; out=$(cd "$2" && pwd -P); shift ;;
    -h | --help) usage; exit 0 ;;
    *) echo "team-workflow-check: unknown option '$1'" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

root=$(cd "$(dirname "$0")/.." && pwd -P)
eval "$("$root/scripts/setup-toolchain.sh" --env)"
for tool in jq curl git; do
  command -v "$tool" > /dev/null || { echo "team-workflow-check: missing $tool" >&2; exit 1; }
done
cargo build --locked --quiet --manifest-path "$root/Cargo.toml"
bin=${CARGO_TARGET_DIR:-$root/target}/debug/barchan

work=$(mktemp -d "${TMPDIR:-/var/tmp}/barchan-team.XXXXXX")
reports=$work/reports
mkdir "$reports"
: > "$reports/results.txt"
anvil_pid=
started=$SECONDS

# remove_output_bases DIR: stops the Bazel servers of the projects below DIR and removes what they built elsewhere.
# shellcheck disable=SC2329 # Called by `cleanup`.
remove_output_bases() {
  local module base
  for module in "$1"/*/apps/*/.barchan/workspace/rattle; do
    base=$(cd "$module" 2> /dev/null && "$BARCHAN_BAZEL" info output_base 2> /dev/null) || continue
    [ "$(cat "$base/DO_NOT_BUILD_HERE" 2> /dev/null)" = "$module" ] || continue
    (cd "$module" && "$BARCHAN_BAZEL" shutdown) > /dev/null 2>&1 || true
    chmod -R u+w "$base" && rm -rf "$base"
  done
}

# shellcheck disable=SC2329 # Called by the EXIT trap.
cleanup() {
  [ -z "$anvil_pid" ] || kill "$anvil_pid" 2> /dev/null || true
  # What it installs is below the work directory.
  [ -z "$installer" ] || { kill "$installer" && wait "$installer"; } 2> /dev/null || true
  [ -z "$out" ] || cp -r "$reports/." "$out/"
  remove_output_bases "$work"
  # The second developer's are below the work directory. Bazel leaves its output directories read-only.
  local pid
  for pid in $(pgrep -f '^bazel' || true); do
    if tr '\0' '\n' < "/proc/$pid/cmdline" 2> /dev/null | grep -qF "$work/"; then kill "$pid" 2> /dev/null || true; fi
  done
  sleep 1
  chmod -R u+w "$work" 2> /dev/null || true
  rm -rf "$work" || echo "warning: could not remove $work" >&2
}
trap cleanup EXIT

say() { echo "$1 [$((SECONDS - started)) s] $2" | tee -a "$reports/results.txt"; }

# expect NAME WANTED FOUND
expect() { if [ "$2" = "$3" ]; then say PASS "$1: $3"; else say FAIL "$1: expected \`$2\`, found \`$3\`"; fi; }

# run STATUS REPORT COMMAND...: runs barchan in the current directory and keeps its JSON report.
run() {
  local wanted=$1 report=$reports/$2.json status=0
  shift 2
  "$bin" "$@" --format json > "$report" 2> "$report.err" || status=$?
  [ -s "$report.err" ] || rm "$report.err"
  expect "exit status of barchan $*" "$wanted" "$status"
}

# Each member of a workspace report as <directory>=<build>/<call matrix>/<client tests>.
members() { jq -r '[.result.members[] | "\(.path)=\(.build)/\(.matrix)/\(.client_tests)"] | join(" ")' "$reports/$1.json"; }

# The digest of every published file, by path.
artifacts() { (cd "$1" && find apps/*/out -type f | LC_ALL=C sort | xargs sha256sum); }

# The claims that don't pass, with their codes.
claims() {
  jq -r '(.result // .diagnostic.details).claims | "\(length) claims; not passed: " +
    (to_entries | map(select(.value.status != "pass") | "\(.key)=\(.value.code)") | join(" "))' "$reports/$1.json"
}

commit() { git add -A && git -c user.name=team -c user.email=team@example.invalid -c commit.gpgsign=false commit -qm "$1"; }

installer=
if [ -z "$prefix" ]; then
  prefix=$work/prefix
  "$root/scripts/setup-toolchain.sh" --rattle --lean --install "$prefix" > "$reports/install.log" 2>&1 & installer=$!
fi

# --- author
cp -r "$root/examples/team-workspace" "$work/author"
cp -r "$work/author" "$work/sixteen"
cd "$work/author"
git init -q -b main && commit "The workspace"
run 0 lock-committed workspace lock --check

# sixteen: the project is named beacon too, and builds at the same time.
sed -i 's/x < 239/x < 240/; s/x + 17/x + 16/' "$work/sixteen/apps/beacon/src/lib.rt"
sed -i 's/17/16/' "$work/sixteen/apps/beacon/ORACLE"
(cd "$work/sixteen" && exec "$bin" test apps/beacon --format json) > "$reports/sixteen.json" 2>&1 &
sixteen=$!
run 0 seventeen test apps/beacon
wait "$sixteen" && status=0 || status=$?
expect "exit status of the concurrent build of x + 16" 0 "$status"
constant() { sed -n 's/.*add(p_0, \([0-9]*\)).*/\1/p' "$1/apps/beacon/out/beacon/beacon.yul"; }
expect "concurrent projects of one name keep their constants" "17 16" "$(constant .) $(constant ../sixteen)"

run 0 first workspace test
expect "a first run builds and tests all" "apps/gate=built/none/passed apps/till=built/none/passed apps/beacon=built/passed/none" "$(members first)"
run 0 unchanged workspace test
expect "the builds of an unchanged workspace are reused, and every test runs" \
  "apps/gate=reused/none/passed apps/till=reused/none/passed apps/beacon=reused/passed/none" "$(members unchanged)"
artifacts . > "$reports/artifacts-before.txt"

# The library change: another limit, and another proved way to borrow.
sed -i 's/= 1000;/= 2000;/' libs/limits/limits.barchan
sed -i 's/xh - ah - 1/xh - 1 - ah/' libs/limits/src/lib.rt
git diff > "$reports/library-change.diff"
run 12 refused-build build apps/gate
run 12 refused-test workspace test
run 0 refused-watch watch apps/till --max-runs 1
expect "exit code that watch reports" 12 "$(jq .exit_code "$reports/refused-watch.json")"
run 12 refused-evidence evidence apps/gate --out "$work/none"
run 12 refused-verify verify apps/gate --evidence apps/gate/out/gate --skip-lean
expect "the refusal names the library and its files" "limits:libs/limits/limits.barchan limits:libs/limits/src/lib.rt" \
  "$(jq -r '[.diagnostic.details.changes[] | "\(.library):\(.path)"] | join(" ")' "$reports/refused-build.json")"
artifacts . | cmp -s - "$reports/artifacts-before.txt" && same=yes || same=no
expect "the refused commands left the artifacts alone" yes "$same"
run 0 lock-updated workspace lock
run 0 incremental workspace test
expect "both dependents are rebuilt, the build of the unrelated project is reused, and all are tested" \
  "apps/gate=built/none/passed apps/till=built/none/passed apps/beacon=reused/passed/none" "$(members incremental)"
artifacts . > "$reports/artifacts-incremental.txt"
runtimes() { grep 'runtime.hex' "$reports/$1" | sort; }
changed=$(comm -13 <(runtimes artifacts-before.txt) <(runtimes artifacts-incremental.txt) | sed 's/.*apps/apps/' | sort | tr '\n' ' ')
expect "the runtimes that changed" "apps/gate/out/gate/runtime.hex apps/till/out/till/runtime.hex " "$changed"
commit "Raise the limit"

# A consumer's evidence covers the library, except that no Lean theorem states a contract without a SPEC.
run 0 gate-evidence evidence apps/gate --out "$work/gate-evidence"
run 0 gate-verify verify apps/gate --evidence "$work/gate-evidence" --deployed-code-file apps/gate/out/gate/runtime.hex
say NOTE "evidence of a library's consumer: $(claims gate-verify)"

# --- second: nothing but the commit and an installed prefix
[ -z "$installer" ] || wait "$installer"
installer=
expect "the prefix has this checkout's version" "$("$bin" --version)" "$("$prefix/bin/barchan" --version)"
mkdir "$work/home"
git clone -q "$work/author" "$work/second"
cd "$work/second"
expect "the clone has no build state" "" "$(find . -name .barchan -o -name out)"
# ci LOG [ARGUMENT]: ci.sh as a CI runner would start it. Prints its exit status.
ci() {
  # shellcheck disable=SC2016 # Expanded by the inner shell.
  env -i HOME="$work/home" TMPDIR="$work" PATH=/usr/bin:/bin bash -c 'source "$1/env.sh" && shift && exec ./ci.sh "$@"' \
    _ "$prefix" "${@:2}" > "$reports/$1.log" 2>&1 && echo 0 || echo $?
}
ci_started=$SECONDS
expect "exit status of ci.sh in a clone with empty caches" 0 "$(ci ci-clean "$work/evidence")"
say NOTE "ci.sh with empty caches took $((SECONDS - ci_started)) s"
artifacts . > "$reports/artifacts-second.txt"
cmp -s "$reports/artifacts-incremental.txt" "$reports/artifacts-second.txt" && same=yes || same=no
expect "the clean build gives the incremental build's $(wc -l < "$reports/artifacts-second.txt") files" yes "$same"

# tamper NAME WANTED: runs ci.sh on the changed clone, then restores it.
tamper() {
  expect "exit status of ci.sh after: $1" "$2" "$(ci "ci-$3" "$work/no-evidence")"
  say NOTE "$(grep -m1 '^error' "$reports/ci-$3.log" || echo 'no error line')"
  git checkout -q . && git clean -fdq
}
echo '// edited' >> libs/limits/limits.barchan
tamper "an edited library" 12 edited-library
sed -i 's/\("src\/lib.rt": "\)..../\10000/' barchan.lock
tamper "an edited lock" 12 edited-lock
echo 'const EXTRA: uint256 = 1;' > libs/extra.barchan
sed -i '1a import { EXTRA } from "../../libs/extra.barchan";' apps/till/contract.barchan
tamper "an import from outside the libraries" 12 new-import
rm libs/limits/src/lib.rt
tamper "a removed library file" 12 removed-file
mv libs/limits/src/lib.rt "$work/lib.rt" && ln -s "$work/lib.rt" libs/limits/src/lib.rt
tamper "a library file that is a link" 4 link
sed -i 's/"limits":/"bounds":/' barchan-workspace.json
tamper "a renamed library" 12 renamed-library
sed -i 's/"apps\/till", //' barchan-workspace.json
status=0
(cd apps/till && "$bin" build) > "$reports/not-a-member.log" 2>&1 || status=$?
expect "exit status of building a consumer that is not a member" 12 "$status"
git checkout -q .
sed -i 's/result ≡ x + 17/result ≡ x + 18/' apps/beacon/src/lib.rt
tamper "a false claim in a member" 5 false-proof

# --- deployment
port=$(python3 -I -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
"$BARCHAN_ANVIL" --port "$port" --silent > "$work/anvil.log" 2>&1 & anvil_pid=$!
url=http://127.0.0.1:$port
rpc() { curl --silent --fail --header 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" "$url"; }
for _ in $(seq 100); do rpc eth_chainId '[]' > /dev/null 2>&1 && break; sleep 0.1; done
sender=$(rpc eth_accounts '[]' | jq -r '.result[0]')
deploy() {
  local code hash
  code=$(tr -d '\n' < "$work/$1/apps/beacon/out/beacon/creation.hex")
  hash=$(rpc eth_sendTransaction "[{\"from\":\"$sender\",\"gas\":\"0x100000\",\"data\":\"0x${code#0x}\"}]" | jq -r .result)
  # Anvil answers before it has mined the transaction.
  for _ in $(seq 100); do
    rpc eth_getTransactionReceipt "[\"$hash\"]" | jq -er '.result.contractAddress // empty' && return
    sleep 0.1
  done
  echo "team-workflow-check: the deployment of $1 was not mined" >&2
  return 1
}
seventeen_at=$(deploy second)
sixteen_at=$(deploy sixteen)
run 0 verify-17 verify apps/beacon --evidence "$work/evidence" --rpc-url "$url" --address "$seventeen_at"
expect "x + 17 evidence against x + 17" "7 claims; not passed: " "$(claims verify-17)"
run 8 verify-16 verify apps/beacon --evidence "$work/evidence" --rpc-url "$url" --address "$sixteen_at"
expect "x + 17 evidence against x + 16" "7 claims; not passed: deployment_check=DEPLOYMENT_CODE_MISMATCH" "$(claims verify-16)"

echo "team workflow: $(grep -c '^PASS' "$reports/results.txt") passed, $(grep -c '^FAIL' "$reports/results.txt" || true) failed in $((SECONDS - started)) s" | tee -a "$reports/results.txt"
! grep -q '^FAIL' "$reports/results.txt"
