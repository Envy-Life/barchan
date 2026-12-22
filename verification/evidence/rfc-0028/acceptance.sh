#!/bin/bash
# RFC 0028 acceptance: Barchan from an installed prefix, outside the compiler checkout.
#
#   verification/evidence/rfc-0028/acceptance.sh OUT
#
# OUT must not exist. Run `scripts/setup-toolchain.sh --rattle --lean` in the checkout first: installing a
# prefix builds `barchan` there and copies the Rattle compiler from ~/.cache/barchan. The author's builds use
# Bazel's default output bases and ~/.cache/barchan/bazel-cache; the reviewer's use only OUT. It:
#
#   1. installs an author prefix and a separate reviewer prefix with
#      `scripts/setup-toolchain.sh --install DIR --rattle --lean`;
#   2. runs the author workflow: `barchan init my-counter`, build, test and evidence;
#   3. writes a second project with the same crate name and a step of two in the pre-rename form
#      (`rattle-evm.json`, schema `rattle-evm.project/1`, `/.rattle-evm/` ignored), checks that every
#      command refuses it without changing a file, then migrates it with the guide's commands;
#   4. deletes the first project's build and overlay, builds both projects concurrently, and checks that the
#      first project's published files match its isolated build;
#   5. deploys both to one loopback Anvil node: 254 gives 255 on the first and reverts on the second;
#   6. as a clean reviewer (its own prefix, `env -i`, empty HOME and cache, `--no-cache --require-lean-proof`),
#      verifies the
#      first project's evidence against its deployment (all seven claims) and against the second deployment
#      (only `deployment_check` fails);
#   7. checks that a second manifest, a pre-rename schema or a `RATTLE_EVM_*` variable fails the second
#      project's build and leaves its last good build intact;
#   8. repeats build, evidence, deployment and clean-reviewer verification for the other two automatic-proof
#      families: a piecewise `u16` quote and a stored counter;
#   9. runs scripts/check-names.py over every project, build, bundle and report it produced.
#
# The exchange lifecycle and optimized swap proofs, their negative controls, and the byte comparison with the
# baseline revision are checks of `scripts/evidence-report.sh`; the RFC 0028 README reports both runs.
#
# Each step appends `check<TAB>pass|fail<TAB>detail` to OUT/results.tsv; logs go to OUT/logs/. Exits 1 if any
# check failed.
set -euo pipefail

die() {
  echo "acceptance: $*" >&2
  exit 2
}

[ $# -eq 1 ] || die "usage: $0 OUT"
[ ! -e "$1" ] || die "$1 exists; choose a fresh directory"
root=$(cd "$(dirname "$0")/../../.." && pwd)
mkdir -p "$1/logs"
out=$(cd "$1" && pwd)
results=$out/results.tsv
printf 'check\tstatus\tdetail\n' > "$results"
failed=0

pass() { printf '%s\tpass\t%s\n' "$1" "$2" >> "$results"; }
fail() {
  printf '%s\tfail\t%s\n' "$1" "$2" >> "$results"
  failed=1
}
# check NAME DETAIL CMD...: records pass or fail by CMD's exit status, logging to OUT/logs/NAME.txt.
check() {
  local name=$1 detail=$2
  shift 2
  if "$@" > "$out/logs/$name.txt" 2>&1; then pass "$name" "$detail"; else fail "$name" "$detail (see logs/$name.txt)"; fi
}
# refuses NAME EXPECTED DIR CMD...: CMD must fail, print EXPECTED, and leave DIR byte-for-byte unchanged.
refuses() {
  local name=$1 expected=$2 dir=$3 before after
  shift 3
  before=$(tree_digest "$dir")
  if "$@" > "$out/logs/$name.txt" 2>&1; then
    fail "$name" "succeeded; expected a refusal"
    return
  fi
  after=$(tree_digest "$dir")
  if ! grep -qF -- "$expected" "$out/logs/$name.txt"; then
    fail "$name" "refused without \`$expected\`"
  elif [ "$before" != "$after" ]; then
    fail "$name" "refused but changed $dir"
  else
    pass "$name" "refused with \`$expected\`; nothing changed"
  fi
}
# tree_digest DIR: digest of every entry's type, mode, path and symlink target, and every regular file's bytes.
tree_digest() {
  (
    cd "$1"
    find . -printf '%y %m %p %l\n' | LC_ALL=C sort
    find . -type f -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum
  ) | sha256sum | cut -d' ' -f1
}

# 1. Install the prefix.
prefix=$out/prefix
"$root/scripts/setup-toolchain.sh" --install "$prefix" --rattle --lean > "$out/logs/install.txt" 2>&1 ||
  die "prefix install failed; see $out/logs/install.txt"
pass install "$(cat "$prefix/REVISION")"
reviewer_prefix=$out/reviewer-prefix
"$root/scripts/setup-toolchain.sh" --install "$reviewer_prefix" --rattle --lean > "$out/logs/install-reviewer.txt" 2>&1 ||
  die "reviewer prefix install failed; see $out/logs/install-reviewer.txt"
pass install-reviewer "separate prefix for the clean reviewer"
# shellcheck source=/dev/null
source "$prefix/env.sh"
bz=$(command -v barchan)
[ "$bz" = "$prefix/bin/barchan" ] || die "barchan resolves to $bz, not the prefix"
for v in $(compgen -e); do
  case $v in RATTLE_EVM_*) die "the author environment still exports $v" ;; esac
done
anvil_bin=$BARCHAN_ANVIL
cast_bin=$prefix/.toolchain/bin/cast
work=$out/work
mkdir -p "$work"

# 2. Author workflow.
p1=$work/my-counter
check author-init "barchan init my-counter" bash -c "cd '$work' && barchan init my-counter"
check author-files "barchan.json and /.barchan/ in .gitignore" bash -c \
  "test -f '$p1/barchan.json' && grep -qx '/.barchan/' '$p1/.gitignore' && grep -q 'barchan.project/1' '$p1/barchan.json'"
check author-build "barchan build" bash -c "cd '$p1' && barchan build"
check author-test "barchan test" bash -c "cd '$p1' && barchan test"
check author-evidence "barchan evidence . --out ../counter-evidence" bash -c "cd '$p1' && barchan evidence . --out ../counter-evidence"
cp -a "$p1/out/my_counter" "$out/isolated-my_counter"

# 3. A second project with the same crate name and a step of two, in the pre-rename form.
p2=$work/my-counter-two
barchan init "$p2" --name my_counter > "$out/logs/second-init.txt" 2>&1
cat > "$p2/src/lib.rt" << 'EOF'
//! Checked u8 step of two.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 2
}
EOF
echo 'increment add 2' > "$p2/ORACLE"
mv "$p2/barchan.json" "$p2/rattle-evm.json"
sed -i 's|"barchan.project/1"|"rattle-evm.project/1"|' "$p2/rattle-evm.json"
sed -i 's|^/\.barchan/$|/.rattle-evm/|' "$p2/.gitignore"
for cmd in build status test evidence; do
  extra=()
  [ "$cmd" = evidence ] && extra=(--out "$out/never")
  refuses "legacy-project-$cmd" "is a project manifest from before the Barchan rename" "$p2" \
    barchan "$cmd" "$p2" "${extra[@]}"
done
refuses legacy-project-init "is a project manifest from before the Barchan rename" "$p2" barchan init "$p2"

# The guide's commands (with mv for git mv: this project is not a repository).
check migrate "manifest, schema and .gitignore moved with docs/migrating-to-barchan.md" bash -c "
  set -e
  cd '$p2'
  mv rattle-evm.json barchan.json
  sed -i 's|\"rattle-evm.project/1\"|\"barchan.project/1\"|' barchan.json
  sed -i 's|^/\\.rattle-evm/\$|/.barchan/|' .gitignore
  rm -rf .rattle-evm out
  grep -q 'barchan.project/1' barchan.json && grep -qx '/.barchan/' .gitignore"

# 4. Concurrent builds of both same-name projects, the first from scratch.
rm -rf "$p1/out" "$p1/.barchan"
(cd "$p1" && barchan build) > "$out/logs/concurrent-1.txt" 2>&1 &
c1=$!
(cd "$p2" && barchan build) > "$out/logs/concurrent-2.txt" 2>&1 &
c2=$!
s1=0 s2=0
wait $c1 || s1=$?
wait $c2 || s2=$?
if [ $s1 -eq 0 ] && [ $s2 -eq 0 ]; then pass concurrent-build "both same-name projects built at once"; else fail concurrent-build "exit $s1 and $s2"; fi
check concurrent-matches-isolated "first project's build.json, mir.txt, Yul, ABI, creation and runtime match its isolated build" \
  diff -r "$out/isolated-my_counter" "$p1/out/my_counter"
check second-test "barchan test on the migrated project" bash -c "cd '$p2' && barchan test"

# 5. Deploy both on one Anvil node.
port=$((20000 + RANDOM % 20000))
rpc=http://127.0.0.1:$port
"$anvil_bin" --port "$port" --silent > "$out/logs/anvil.txt" 2>&1 &
anvil_pid=$!
trap 'kill $anvil_pid 2>/dev/null || true' EXIT
for _ in $(seq 50); do
  if "$cast_bin" block-number --rpc-url "$rpc" > /dev/null 2>&1; then break; fi
  sleep 0.2
done
key=0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80 # Anvil's first dev account
deploy() {
  "$cast_bin" send --rpc-url "$rpc" --private-key "$key" --json --create "0x$(tr -d '\n' < "$1/creation.hex" | sed 's/^0x//')" |
    jq -r .contractAddress
}
# deployed NAME ADDRESS: records whether a deployment produced an address.
deployed() {
  if [[ $2 =~ ^0x[0-9a-fA-F]{40}$ ]]; then pass "deploy-$1" "$2"; else fail "deploy-$1" "no address"; fi
}
a1=$(deploy "$p1/out/my_counter" 2> "$out/logs/deploy-my-counter.txt" || true)
deployed my-counter "$a1"
a2=$(deploy "$p2/out/my_counter" 2> "$out/logs/deploy-my-counter-two.txt" || true)
deployed my-counter-two "$a2"
echo "my-counter $a1" > "$out/deployments.txt"
echo "my-counter-two $a2" >> "$out/deployments.txt"
r1=$("$cast_bin" call --rpc-url "$rpc" "$a1" 'increment(uint8)(uint8)' 254 2> /dev/null || echo reverted)
if [ "$r1" = 255 ]; then pass first-at-254 "increment(254) = 255"; else fail first-at-254 "increment(254) gave $r1"; fi
if "$cast_bin" call --rpc-url "$rpc" "$a2" 'increment(uint8)(uint8)' 254 > "$out/logs/second-at-254.txt" 2>&1; then
  fail second-at-254 "increment(254) returned $(cat "$out/logs/second-at-254.txt")"
else
  pass second-at-254 "increment(254) reverts"
fi

# 6. Clean reviewer verification.
reviewer() {
  env -i HOME="$out/reviewer-home" XDG_CACHE_HOME="$out/reviewer-cache" \
    PATH="$reviewer_prefix/bin:$reviewer_prefix/.toolchain/bin:/usr/bin:/bin" "$reviewer_prefix/bin/barchan" "$@"
}
mkdir -p "$out/reviewer-home" "$out/reports"
claims=(artifact_integrity source_proof verdict_mir_correspondence guard_proof artifact_reproduction lean_runtime_proof deployment_check)
# expect_claims NAME REPORT FAILING: every claim passes except FAILING (a claim name or "none").
expect_claims() {
  local name=$1 report=$2 failing=$3 c want got bad=""
  for c in "${claims[@]}"; do
    want=pass
    [ "$c" = "$failing" ] && want=fail
    got=$(jq -r ".claims.$c.status" "$report" 2> /dev/null || echo missing)
    [ "$got" = "$want" ] || bad="$bad $c=$got"
  done
  if [ -z "$bad" ]; then pass "$name" "$(jq -r '[.claims[] | .status] | group_by(.) | map("\(length) \(.[0])") | join(", ")' "$report")"; else fail "$name" "unexpected:$bad"; fi
}
reviewer verify "$p1" --evidence "$work/counter-evidence" --no-cache --require-lean-proof \
  --rpc-url "$rpc" --address "$a1" --out "$out/reports/u8-own.json" > "$out/logs/reviewer-u8-own.txt" 2>&1 || true
expect_claims reviewer-u8-own-deployment "$out/reports/u8-own.json" none
reviewer verify "$p1" --evidence "$work/counter-evidence" --require-lean-proof \
  --rpc-url "$rpc" --address "$a2" --out "$out/reports/u8-other-deployment.json" > "$out/logs/reviewer-u8-other.txt" 2>&1 || true
expect_claims reviewer-u8-other-deployment "$out/reports/u8-other-deployment.json" deployment_check

# 7. Manifest conflict, mixed schema and stale environment leave the last good build intact.
cp "$p2/barchan.json" "$p2/rattle-evm.json"
refuses conflict-both-manifests "both exist" "$p2" barchan build "$p2"
rm "$p2/rattle-evm.json"
cp "$p2/barchan.json" "$out/barchan.json.good"
sed -i 's|"barchan.project/1"|"rattle-evm.project/1"|' "$p2/barchan.json"
refuses mixed-schema "predates the Barchan rename" "$p2" barchan build "$p2"
cp "$out/barchan.json.good" "$p2/barchan.json"
refuses stale-environment "RATTLE_EVM_SOLC -> BARCHAN_SOLC" "$p2" env RATTLE_EVM_SOLC="$BARCHAN_SOLC" barchan build "$p2"
check last-good-build-intact "status reports the second project's build current" bash -c "barchan status '$p2' --format json | jq -e '.result.status == \"current\"'"

# 8. The other two automatic-proof families.
family() {
  local tag=$1 dir=$2
  check "$tag-build" "barchan build" barchan build "$dir"
  check "$tag-test" "barchan test" barchan test "$dir"
  check "$tag-evidence" "barchan evidence" barchan evidence "$dir" --out "$work/$tag-evidence"
}
q=$work/rfc-u16-branch
barchan init "$q" --name rfc_u16_branch > "$out/logs/u16-init.txt" 2>&1
cat > "$q/src/lib.rt" << 'EOF'
//! A piecewise quote: below 7 add 3, otherwise subtract 7 and multiply by 5.

#[total]
pub fn quote(x: u16) -> u16
    requires { x ≤ 13114 }
    ensures { x < 7 → result ≡ x + 3 }
    ensures { x ≥ 7 → result ≡ (x - 7) * 5 }
{
    if x < 7 { x + 3 } else { (x - 7) * 5 }
}
EOF
echo 'quote piecewise 7 3 5' > "$q/ORACLE"
jq '.functions = ["quote"]' "$q/barchan.json" > "$q/barchan.json.new" && mv "$q/barchan.json.new" "$q/barchan.json"
family u16 "$q"

s=$work/rfc-stored-counter
barchan init "$s" --name rfc_stored_counter > "$out/logs/stored-init.txt" 2>&1
cat > "$s/src/lib.rt" << 'EOF'
//! The next stored counter value, in steps of 17.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 239 }
    ensures { result ≡ x + 17 }
{
    x + 17
}
EOF
echo 'increment add 17' > "$s/ORACLE"
echo '{"version":1,"kind":"stored-counter","step":"increment","slot":0}' > "$s/EVM.json"
family stored "$s"

aq=$(deploy "$q/out/rfc_u16_branch" 2> "$out/logs/deploy-u16.txt" || true)
deployed rfc-u16-branch "$aq"
as=$(deploy "$s/out/rfc_stored_counter" 2> "$out/logs/deploy-stored.txt" || true)
deployed rfc-stored-counter "$as"
echo "rfc-u16-branch $aq" >> "$out/deployments.txt"
echo "rfc-stored-counter $as" >> "$out/deployments.txt"
# cast prints values of 10,000 and more with a trailing `[6.553e4]`; keep the number.
quote() { "$cast_bin" call --rpc-url "$rpc" "$aq" 'quote(uint16)(uint16)' "$1" 2> /dev/null | awk '{print $1}'; }
got=$(quote 6),$(quote 13114)
if [ "$got" = "9,65535" ] && ! "$cast_bin" call --rpc-url "$rpc" "$aq" 'quote(uint16)(uint16)' 13115 > /dev/null 2>&1; then
  pass u16-live "quote(6) = 9, quote(13114) = 65535, quote(13115) reverts"
else
  fail u16-live "got $got"
fi
for _ in $(seq 15); do "$cast_bin" send --rpc-url "$rpc" --private-key "$key" "$as" 'increment()' > /dev/null 2>&1 || true; done
got=$("$cast_bin" call --rpc-url "$rpc" "$as" 'get()(uint8)' 2> /dev/null || echo none)
if [ "$got" = 255 ] && ! "$cast_bin" send --rpc-url "$rpc" --private-key "$key" "$as" 'increment()' > /dev/null 2>&1; then
  pass stored-live "15 increments reach 255 and the 16th reverts"
else
  fail stored-live "get() = $got"
fi
for tag in u16 stored; do
  dir=$q address=$aq
  [ $tag = stored ] && dir=$s address=$as
  reviewer verify "$dir" --evidence "$work/$tag-evidence" --require-lean-proof \
    --rpc-url "$rpc" --address "$address" --out "$out/reports/$tag-own.json" > "$out/logs/reviewer-$tag.txt" 2>&1 || true
  expect_claims "reviewer-$tag-own-deployment" "$out/reports/$tag-own.json" none
done

# 9. No former name in anything produced.
check generated-names "check-names over projects, builds, bundles and reports" \
  python3 -I "$root/scripts/check-names.py" "$work" "$out/reports"

column -t -s $'\t' "$results"
exit $failed
