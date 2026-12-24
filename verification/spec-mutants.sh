#!/usr/bin/env bash
# Positive and negative controls for verification/spec.sh, the automatic proofs against a SPEC (RFC 0033).
#
#   verification/spec-mutants.sh [--barchan <bin>] [--solc <bin>] [--only <regex>]
#
# Each control states what it expects: a proof, or the code and the entry point that must fail. It needs no Bazel:
# Payroll takes its items from the committed MIR export, and every other contract has none. --only runs the controls
# whose names match, for work on one of them. RATTLE_JOBS sets how many processes run at once (6, at least 3).
#
# The treasury with another imported policy (batch_alt) and the locker hall (lockers) are not here: each proof alone takes
# minutes. Run spec.sh on them.
#
# Exit 0 only when every control behaves as expected.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

barchan=$repo/target/debug/barchan
solc=${BARCHAN_SOLC:-$repo/.toolchain/bin/solc-0.8.30}
only=.
while (($#)); do
  case "$1" in
    --barchan) barchan=${2:?--barchan needs a path}; shift 2 ;;
    --solc) solc=${2:?--solc needs a path}; shift 2 ;;
    --only) only=${2:?--only needs a regular expression}; shift 2 ;;
    *) die "usage: verification/spec-mutants.sh [--barchan <bin>] [--solc <bin>] [--only <regex>]" ;;
  esac
done
[[ -x $barchan ]] || die "$barchan is missing; run 'cargo build --locked' or pass --barchan"
[[ -x $solc ]] || die "$solc is missing; run scripts/setup-toolchain.sh or pass --solc"
use_pinned_lean
require_tools python3 jq sha256sum xxd

work=$(mktemp -d)
trap 'kill $(jobs -p) 2>/dev/null || true; rm -rf "$work"' EXIT
jobs=${RATTLE_JOBS:-6}
((jobs >= 3)) || die "RATTLE_JOBS must be at least 3"
prover=$here/.lake/build/bin/barchan-prove
env=$work/env
"$here/check.sh" --prepare-env "$env" >"$work/env.log" 2>&1 || { cat "$work/env.log" >&2; exit 1; }

# --- Contracts and their mutants. ---------------------------------------------------------------

# A contract is a directory $work/NAME with the sources and SPEC in c/, and its builds in default/c and optimized/c.
copy_example() { # NAME EXAMPLE
  mkdir "$work/$1"
  cp -r "$repo/rattle/examples/$2" "$work/$1/c"
  cp -r "$repo/rattle/examples/batch_lib" "$work/$1/batch_lib"
  # The library's path would lead out of $work, so the copy has its own beside it, as it has batch_lib.
  if grep -qF '"../../../lib/' "$work/$1/c/contract.barchan"; then
    cp -r "$repo/lib" "$work/$1/lib"
    sed -i 's|"\.\./\.\./\.\./lib/|"../lib/|' "$work/$1/c/contract.barchan"
  fi
}

# Replaces OLD, which FILE must contain exactly once, with NEW.
edit() { # FILE OLD NEW
  python3 -I - "$@" <<'PY'
import pathlib, sys
path, old, new = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
text = path.read_text()
if text.count(old) != 1:
    sys.exit(f"{path} contains {old!r} {text.count(old)} times, not once")
path.write_text(text.replace(old, new))
PY
}

build() { # NAME [PROFILE]
  local profile=${2:-default}
  if grep -q 'batch_lib\|^item ' "$work/$1/c/contract.barchan"; then
    "$barchan" translate "$repo/tests/fixtures/lang/real-batch_lib.txt" --program "$work/$1/c" \
      --out "$work/$1/$profile" --profile "$profile" --solc "$solc"
  else
    "$barchan" build "$work/$1/c" --out "$work/$1/$profile" --profile "$profile" --solc "$solc"
  fi >"$work/$1/$profile.log" 2>&1 || { cat "$work/$1/$profile.log" >&2; die "could not build $1"; }
}

# A build of EXAMPLE whose Yul has OLD replaced by NEW, compiled again and with fresh digests.
patch_yul() { # NAME EXAMPLE OLD NEW
  copy_example "$1" "$2"
  build "$1"
  local d=$work/$1/default/c
  recompile "$d"
  cmp -s "$d/creation.hex" "$work/$2/default/c/creation.hex" || die "solc does not reproduce $2's creation code"
  edit "$d/c.yul" "$3" "$4"
  recompile "$d"
  reseal "$d"
}

recompile() { # ARTIFACT_DIR, of a default build
  local evm
  evm=$(jq -n --rawfile yul "$1/c.yul" '{language: "Yul", sources: {"c.yul": {content: $yul}}, settings: {
      evmVersion: "cancun", optimizer: {enabled: false},
      outputSelection: {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object"]}}}}' |
    "$solc" --standard-json | jq '.contracts["c.yul"][].evm')
  jq -er '"0x" + .bytecode.object' <<<"$evm" >"$1/creation.hex"
  jq -er '"0x" + .deployedBytecode.object' <<<"$evm" >"$1/runtime.hex"
}

# A copy of a build with the files of another build in place of its own, and fresh digests.
swap() { # NAME DIR OTHER_DIR FILE...
  local name=$1 dir=$2 other=$3
  shift 3
  cp -r "$dir" "$work/$name"
  (cd "$other" && cp "$@" "$work/$name/")
  reseal "$work/$name"
}

# A copy of a saved proof that claims to be about SPEC and the build in DIR.
readdress() { # NAME PROOF SPEC DIR
  cp -r "$2" "$work/$1"
  jq --arg s "$(sha "$3")" --arg r "$(bytes_sha "$4/runtime.hex")" --arg c "$(bytes_sha "$4/creation.hex")" \
    '.spec_sha256 = $s | .runtime_bytes_sha256 = $r | .creation_bytes_sha256 = $c' "$2/proof.json" >"$work/$1/proof.json"
}

# --- Controls, run side by side and reported in the order they are listed. -----------------------

names=()
# Starts one control when a process is free. EXPECT is `proved`, or a regular expression that starts every reason:
# the MISMATCH code, and for a search the entry points that fail. BECAUSE must also appear in the output.
control() { # NAME EXPECT BECAUSE ARTIFACT_DIR SPEC [spec.sh option...]
  [[ $1 =~ $only ]] || return 0
  names+=("$1")
  while (($(jobs -rp | wc -l) >= jobs)); do wait -n || true; done
  run_control "$@" &
}

run_control() {
  local name=$1 expect=$2 because=$3 dir=$4 spec=$5 status=0 err verdict=FAIL said
  shift 5
  local report=$work/report-$name
  err=$("$here/spec.sh" "$dir" --spec "$spec" --out "$report" --prepared-env "$env" --jobs "${parts:-1}" "$@" 2>&1 >"$work/$name.log") ||
    status=$?
  said=$(sed -n 's/^MISMATCH //p' <<<"$err")
  if [[ $expect == proved ]]; then
    said=$(jq -r '"\(.covers.entries | length) entries, \(.cost.parts) parts, search \(.cost.search_seconds) s, check \(
      .cost.check_seconds) s with \(.cost.jobs) at once, peak \(.cost.peak_process_kilobytes / 1000 | round) MB"' "$report/report.json" 2>/dev/null) &&
      ((status == 0)) && verdict=ok
  elif ((status == 2)) && [[ -n $said && ! -e $report ]] && ! grep -qvE "^$expect" <<<"$said" && grep -qE "$because" <<<"$err"; then
    verdict=ok
    said=$(cut -d: -f1,2 <<<"$said" | sort -u | paste -sd';')
  fi
  printf '%-4s %s: %s\n' "$verdict" "$name" "$said" >"$work/$name.out"
  [[ $verdict == ok ]] || printf '     expected %s, exit %s\n%s\n' "$expect" "$status" "$(head -c 3000 <<<"$err")" >>"$work/$name.out"
}

finish() {
  local name failures=0
  ((${#names[@]})) || die "--only $only selects no control"
  wait
  for name in "${names[@]}"; do
    cat "$work/$name.out" 2>/dev/null || echo "FAIL $name: did not finish"
    grep -q '^ok' "$work/$name.out" 2>/dev/null || failures=$((failures + 1))
  done
  ((failures == 0)) || { echo "$failures control(s) failed" >&2; exit 1; }
  echo "all ${#names[@]} controls behaved as expected"
}

payroll=$work/batch/default/c
tariff=$work/tariff/default/c
tariff_opt=$work/tariff/optimized/c
token=$work/allowance_token/default/c
token_opt=$work/allowance_token/optimized/c
for e in batch tariff allowance_token; do copy_example "$e" "$e"; build "$e"; done
build tariff optimized
build allowance_token optimized

# --- 1. Payroll. Its search is slow, so it runs beside the other controls. The last section uses the proof. ------
payroll_spec=$work/batch/c/SPEC
if [[ payroll-proof =~ $only ]]; then
  LEAN_NUM_THREADS=1 /usr/bin/time -o "$work/payroll-search" -f 'searched in %e s, peak %M kB' \
    "$prover" search "$payroll_spec" "$payroll" "$work/payroll-proof" >"$work/payroll.log" 2>&1 &
fi

# The contract itself is a third party: the supply still balances, and only the specified recipient is wrong.
copy_example payroll-wrong-recipient batch
edit "$work/payroll-wrong-recipient/batch_lib/ledger.barchan" \
  '(balances[from], balances[to]) = move_balance(balances[from], balances[to], amount);' \
  '(balances[from], balances[this]) = move_balance(balances[from], balances[this], amount);'
build payroll-wrong-recipient
control payroll-wrong-recipient 'PROOF_DIFFERS: pay: ' . "$work/payroll-wrong-recipient/default/c" "$payroll_spec"

third=$work/third-party.SPEC
cp "$payroll_spec" "$third"
edit "$third" 'balances[to] := balances[to] + amount' 'balances[this] := balances[this] + amount'
control payroll-other-recipient-expected 'PROOF_DIFFERS: pay: ' . "$payroll" "$third"

# --- 2. Tariff. ----------------------------------------------------------------------------------
spec=$work/tariff/c/SPEC
saved=$work/tariff-proof
"$prover" search "$spec" "$tariff" "$saved" >/dev/null
control tariff proved . "$tariff" "$spec"
control tariff-optimized proved . "$tariff_opt" "$spec"

swap swap-runtime "$tariff" "$tariff_opt" runtime.hex
control tariff-optimized-runtime CREATION_MISMATCH . "$work/swap-runtime" "$spec"
swap swap-creation "$tariff" "$tariff_opt" creation.hex
control tariff-optimized-creation CREATION_MISMATCH . "$work/swap-creation" "$spec"
swap swap-both "$tariff" "$tariff_opt" runtime.hex creation.hex
control tariff-optimized-both PROOF_RUNTIME . "$work/swap-both" "$spec" --proof "$saved"

mutant() { # NAME EXAMPLE OLD NEW EXPECT: one edit of the contract, with the example's SPEC
  copy_example "$1" "$2"
  edit "$work/$1/c/contract.barchan" "$3" "$4"
  build "$1"
  control "$1" "$5" . "$work/$1/default/c" "$work/$2/c/SPEC"
}
mutant tariff-branch tariff 'if units >= BULK {' 'if units > BULK {' 'PROOF_DIFFERS: (quote|affordable): '
mutant tariff-threshold tariff 'LIMIT: uint64 = 50_000' 'LIMIT: uint64 = 50_001' 'PROOF_DIFFERS: (quote|affordable): '
mutant tariff-selector tariff 'fn surcharge(' 'fn surcharges(' SPEC_ABI

# The ABI in build.json is unchanged, and the code answers to another selector.
cp -r "$tariff" "$work/patched-selector"
for f in runtime creation; do edit "$work/patched-selector/$f.hex" 638c8ecd08 638c8ecd09; done
reseal "$work/patched-selector"
control tariff-patched-selector 'PROOF_DIFFERS: (surcharge|any other selector): ' . "$work/patched-selector" "$spec"

# shellcheck disable=SC2016 # Yul names contain dollar signs.
quote='let r_0, r_1 := fn$Tariff$quote('
patch_yul tariff-writes tariff "$quote" "sstore(0, 1) $quote"
control tariff-writes 'PROOF_DIFFERS: quote: ' . "$work/tariff-writes/default/c" "$spec"
patch_yul tariff-logs tariff "$quote" "log0(0, 0) $quote"
control tariff-logs 'PROOF_DIFFERS: quote: ' . "$work/tariff-logs/default/c" "$spec"

# --- 3. A token with allowances. -----------------------------------------------------------------
spec=$work/allowance_token/c/SPEC
control token proved . "$token" "$spec"
control token-optimized proved . "$token_opt" "$spec"

mutant token-other-owner allowance_token 'allowances[from][caller] = allowed - amount;' \
  'allowances[to][caller] = allowed - amount;' 'PROOF_DIFFERS: transferFrom: '
# A call that reverts cannot keep the reduced allowance, so this one reports success without a transfer.
mutant token-keeps-debit allowance_token $'- amount;\n        move(from' \
  $'- amount;\n        if from == to {\n            return true;\n        }\n        move(from' 'PROOF_DIFFERS: transferFrom: '
mutant token-swapped-approval allowance_token 'allowances[caller][spender] = amount;' \
  'allowances[spender][caller] = amount;' 'PROOF_DIFFERS: approve: '
mutant token-swapped-approval-event allowance_token 'emit Approval(caller, spender, amount);' \
  'emit Approval(spender, caller, amount);' 'PROOF_DIFFERS: approve: '
copy_example token-mints allowance_token
edit "$work/token-mints/c/contract.barchan" 'storage private balances' 'storage balances'
edit "$work/token-mints/c/contract.barchan" 'emit Approval(caller, spender, amount);' \
  $'emit Approval(caller, spender, amount);\n        balances[caller] += 1;'
build token-mints
control token-mints 'PROOF_DIFFERS: approve: ' . "$work/token-mints/default/c" "$spec"
# The same mint, described. Only the invariant is left to refuse it.
minting=$work/minting.SPEC
cp "$spec" "$minting"
edit "$minting" $'emit Approval(caller, spender, amount)\n' \
  $'emit Approval(caller, spender, amount)\n  panic 0x11 unless balances[caller] + 1 <= MAX\n  balances[caller] := balances[caller] + 1\n'
control token-mints-as-specified 'PROOF_INVARIANT: approve: ' . "$work/token-mints/default/c" "$minting"

# The same kind of mistake in the library that the contract imports: minting does not raise the supply. The constructor
# mints too.
for e in managed_supply supply-not-raised; do copy_example "$e" managed_supply; done
edit "$work/supply-not-raised/lib/erc20.barchan" $'        supply += value;\n' ''
build managed_supply
build supply-not-raised
supply_spec=$work/managed_supply/c/SPEC
control managed-supply proved . "$work/managed_supply/default/c" "$supply_spec"
control supply-not-raised 'PROOF_DIFFERS: (create|mint): ' 'PROOF_DIFFERS: mint: ' "$work/supply-not-raised/default/c" "$supply_spec"
unraised=$work/unraised.SPEC
cp "$supply_spec" "$unraised"
edit "$unraised" $'  supply := initial\n' ''
edit "$unraised" $'  supply := supply + value\n' ''
control supply-not-raised-as-specified 'PROOF_INVARIANT: (create|mint): ' 'PROOF_INVARIANT: mint: ' \
  "$work/supply-not-raised/default/c" "$unraised"

# --- 4. Variants that the unchanged tool must prove. ---------------------------------------------
copy_example token-reordered allowance_token
edit "$work/token-reordered/c/contract.barchan" \
  $'    storage private minted: uint256;\n    storage private balances: address => uint256;' \
  $'    storage private balances: address => uint256;\n    storage private minted: uint256;'
build token-reordered
control token-reordered proved . "$work/token-reordered/default/c" "$spec"

copy_example token-renamed allowance_token
sed -i 's/\bbalances\b/holdings/g; s/\ballowances\b/permits/g' "$work/token-renamed/c/contract.barchan" "$work/token-renamed/c/SPEC"
edit "$work/token-renamed/c/contract.barchan" 'storage private minted' $'storage private unused: uint64;\n    storage private minted'
edit "$work/token-renamed/c/SPEC" 'field minted' $'field unused: uint64\nfield minted'
build token-renamed
control token-renamed-and-added-field proved . "$work/token-renamed/default/c" "$work/token-renamed/c/SPEC"

# The supply is fixed in the code, and the creator holds a quarter of it.
copy_example token-distribution allowance_token
edit "$work/token-distribution/c/contract.barchan" \
  $'constructor(first: address, amount: uint256, second: address, rest: uint256) {\n        mint(first, amount);\n        mint(second, rest);' \
  $'constructor(holder: address) {\n        mint(caller, 250_000);\n        mint(holder, 750_000);'
python3 -I - "$work/token-distribution/c/SPEC" <<'PY'
import pathlib, re, sys
path = pathlib.Path(sys.argv[1])
text, n = re.subn(r"create\(.*?\n}\n", """create(holder: address) {
  require caller != 0
  minted := 250_000
  balances[caller] := 250_000
  emit Transfer(0, caller, 250_000)
  require holder != 0
  minted := 1_000_000
  balances[holder] := balances[holder] + 750_000
  emit Transfer(0, holder, 750_000)
}
""", path.read_text(), flags=re.S)
assert n == 1
path.write_text(text)
PY
build token-distribution
control token-distribution proved . "$work/token-distribution/default/c" "$work/token-distribution/c/SPEC"

copy_example tariff-varied tariff
sed -i 's/\bquote\b/offer/; s/uint64/uint40/g; s/BASE: uint256 = 250/BASE: uint256 = 170/; s/price -= 50;/price -= 70;/
  s/1_000;/2_500;/; s/\bsurcharge\b/withExtra/; s/uint16/uint24/; s/int16/int24/; s/> 30 ? int32(degrees) - 30/> 45 ? int32(degrees) - 45/
  s/\* -3/* -7/' "$work/tariff-varied/c/contract.barchan"
sed -i 's/\bquote\b/offer/; s/uint64/uint40/g; s/200 : 250/100 : 170/; s/1_000/2_500/; s/budget \/ 250/budget \/ 170/g; s/budget \/ 200/budget \/ 100/
  s/\bsurcharge\b/withExtra/; s/uint16/uint24/; s/int16/int24/; s/\b30\b/45/g; s/return 3 \*/return 7 */; s/-3 \*/-7 */' "$work/tariff-varied/c/SPEC"
build tariff-varied
control tariff-varied proved . "$work/tariff-varied/default/c" "$work/tariff-varied/c/SPEC"

# --- 4b. Specifications that would not mean what they say. ----------------------------------------
wrong_text() { # NAME EXAMPLE OLD NEW BECAUSE: one edit of the example's SPEC
  cp "$work/$2/c/SPEC" "$work/$1.SPEC"
  edit "$work/$1.SPEC" "$3" "$4"
  control "$1" SPEC_INVALID "$5" "$work/$2/default/c" "$work/$1.SPEC"
}
wrong_text spec-const-from-storage allowance_token 'const MAX = 2 ** 256 - 1' 'const MAX = minted' 'is not a number'
wrong_text spec-const-from-caller allowance_token 'const MAX = 2 ** 256 - 1' 'const MAX = caller' 'is not a number'
wrong_text spec-second-event allowance_token 'event Approval(' $'event Transfer(uint256)\nevent Approval(' 'a second event'
wrong_text spec-int-compared tariff 'let d = signed(degrees)' $'require degrees < 100\n  let d = signed(degrees)' 'word of an .int.'
wrong_text spec-int-computed tariff 'let d = signed(degrees)' 'let d = degrees + 0' 'word of an .int.'
wrong_text spec-negative-divisor tariff 'price / 100 * hundredths' 'price / -100 * hundredths' 'must be positive'
wrong_text spec-zero-divisor tariff 'price % 100 *' 'price % 0 *' 'must be positive'
wrong_text spec-no-return tariff $'  return price + whole + part\n' '' 'can end without .return.'
wrong_text spec-extra-result tariff 'return price + whole + part' 'return price + whole + part, 0' 'returns 2 values'
wrong_text spec-inner-var tariff 'let d = signed(degrees)' \
  $'if degrees == 1 { var d = 2 }\n  let d = signed(degrees)\n  d := 5' 'is not a .var.'

# A build that says two fields have one slot. The fields would overwrite each other, whatever the specification says.
cp -r "$token" "$work/shared-slot"
jq '.storage[1].slot = .storage[0].slot' "$token/build.json" >"$work/shared-slot/build.json"
control build-shared-slot BUILD_INVALID 'share slot' "$work/shared-slot" "$work/allowance_token/c/SPEC"

# --- 4c. Ordinary code that a second author wrote and an earlier search could not prove. ----------
# Each contract proves, and a wrong specification of it is refused with a transaction that shows the difference.
contract() { # NAME SOURCE SPEC
  mkdir -p "$work/$1/c"
  printf '%s\n' "$2" >"$work/$1/c/contract.barchan"
  printf '%s\n' "$3" >"$work/$1/c/SPEC"
}
wrong_spec() { # NAME CONTRACT PROFILE OLD NEW ENTRY: one edit of the contract's SPEC, and the entry that fails
  cp "$work/$2/c/SPEC" "$work/$1.SPEC"
  edit "$work/$1.SPEC" "$4" "$5"
  control "$1" "PROOF_DIFFERS: $6: " 'The two ends differ: for example with' "$work/$2/$3/c" "$work/$1.SPEC"
}

# The optimizer keeps one copy of the event's topic after the code. For the constructor it is after the runtime.
contract events 'contract Events {
    storage n: uint256;
    event Changed(who: address indexed, value: uint256);
    constructor(x: uint256) { n = x; emit Changed(caller, x); emit Changed(this, x); }
    fn set(x: uint256) external { n = x; emit Changed(caller, x); }
    fn bump(x: uint256) external { n = x; emit Changed(caller, x + 1); }
}' 'specification Events
field n: uint256
event Changed(address indexed, uint256)
create(x: uint256) { n := x  emit Changed(caller, x)  emit Changed(this, x) }
call set(x: uint256) { n := x  emit Changed(caller, x) }
call bump(x: uint256) {
  panic 0x11 unless x + 1 < 2 ** 256
  n := x
  emit Changed(caller, x + 1)
}'
build events optimized
control events proved . "$work/events/optimized/c" "$work/events/c/SPEC"
wrong_spec events-wrong-topic events optimized 'event Changed(address indexed, uint256)' \
  'event Changed(address indexed, uint128)' '(create|set|bump)'

contract short-bytes 'contract Short {
    fn same(x: bytes4) external pure -> bytes4 { return x; }
    fn known(x: bytes2) external pure -> bool { return x == 0x1234; }
}' 'specification Short
create() { }
call same(x: bytes4) -> (bytes4) { return x }
call known(x: bytes2) -> (bool) { return x == 0x1234 * 2 ** 240 }'
build short-bytes
control short-bytes proved . "$work/short-bytes/default/c" "$work/short-bytes/c/SPEC"
wrong_spec short-bytes-at-low-end short-bytes default '0x1234 * 2 ** 240' 0x1234 known
# The code accepts a `bytes4` with more than four bytes, which the ABI rules out.
cp -r "$work/short-bytes" "$work/dirty-bytes"
edit "$work/dirty-bytes/default/c/c.yul" 'if shl(32, a) { revert(0, 0) }' ''
recompile "$work/dirty-bytes/default/c"
reseal "$work/dirty-bytes/default/c"
control short-bytes-dirty 'PROOF_DIFFERS: same: ' 'The two ends differ: for example with' \
  "$work/dirty-bytes/default/c" "$work/short-bytes/c/SPEC"

contract products 'contract Products {
    fn sum(x: uint8) external pure -> uint256 { return (uint256(x) + 7) * 3; }
    fn twice(x: uint8) external pure -> uint256 { return uint256(x) * 120 * 3; }
}' 'specification Products
create() { }
call sum(x: uint8) -> (uint256) { return 3 * x + 21 }
call twice(x: uint8) -> (uint256) { return 360 * x }'
build products
control products proved . "$work/products/default/c" "$work/products/c/SPEC"
wrong_spec products-wrong-factor products default '360 * x' '361 * x' twice

contract signed-words 'contract SignedWords {
    fn add(a: int256, b: int256) external pure -> int256 { return a + b; }
    fn sub(a: int256, b: int256) external pure -> int256 { return a - b; }
}' 'specification SignedWords
create() { }
call add(a: int256, b: int256) -> (int256) {
  let total = signed(a) + signed(b)
  panic 0x11 unless total >= -(2 ** 255) && total < 2 ** 255
  return low(256, total)
}
call sub(a: int256, b: int256) -> (int256) {
  let rest = signed(a) - signed(b)
  panic 0x11 unless rest >= -(2 ** 255) && rest < 2 ** 255
  return low(256, rest)
}'
build signed-words
control signed-words proved . "$work/signed-words/default/c" "$work/signed-words/c/SPEC"
wrong_spec signed-words-overflow signed-words default '&& total < 2 ** 255' '&& total < 2 ** 256' add
wrong_spec signed-words-underflow signed-words default 'rest >= -(2 ** 255) && ' '' sub

contract joined 'contract Joined {
    fn bits(first: uint8, rest: uint8) external pure -> uint16 { return uint16(first) << 8 | uint16(rest); }
    fn number(first: uint8, rest: uint8) external pure -> uint16 { return uint16(first) << 8 | uint16(rest); }
}' 'specification Joined
create() { }
call bits(first: uint8, rest: uint8) -> (uint16) { return bor(256 * first, rest) }
call number(first: uint8, rest: uint8) -> (uint16) { return 256 * first + rest }'
build joined
control joined proved . "$work/joined/default/c" "$work/joined/c/SPEC"
wrong_spec joined-overlapping joined default '256 * first + rest' '255 * first + rest' number
control joined-names-the-proved PROOF_DIFFERS '^The others prove: create, bits, any other selector\.' \
  "$work/joined/default/c" "$work/joined-overlapping.SPEC"

contract counted 'contract Counted {
    fn count(n: uint8) external pure -> uint256 {
        require(n <= 100);
        let mut s: uint256 = 0;
        while s < n { s += 1; }
        return s;
    }
}' 'specification Counted
create() { }
call count(n: uint8) -> (uint256) {
  require n <= 100
  return n
}'
build counted
control counted proved . "$work/counted/default/c" "$work/counted/c/SPEC"
wrong_spec counted-wrong-once counted default 'return n' 'return n == 77 ? 78 : n' count

# The second author's own contracts, which use all of this.
for e in postage guild_token; do copy_example "$e" "$e"; done
build postage
build guild_token optimized
control postage proved . "$work/postage/default/c" "$work/postage/c/SPEC"
control guild-token proved . "$work/guild_token/optimized/c" "$work/guild_token/c/SPEC"

# --- 4d. Ordinary code that another second author wrote and the search could not prove. ------------
# Every contract proves in both profiles, and each wrong specification is refused in both.
in_both() { # NAME
  local profile
  build "$1"
  build "$1" optimized
  for profile in default optimized; do control "$1-$profile" proved . "$work/$1/$profile/c" "$work/$1/c/SPEC"; done
}
wrong_in_both() { # NAME CONTRACT OLD NEW ENTRY
  local profile
  for profile in default optimized; do wrong_spec "$1-$profile" "$2" "$profile" "$3" "$4" "$5"; done
}

# solc computes `|` and `&` of the bools themselves.
contract flags 'contract Flags {
    storage open: bool;
    fn either(a: bool, n: uint32) external pure -> uint256 { return a || n >= 48 ? 1 : 0; }
    fn both(a: bool, n: uint32) external pure -> uint256 { return a && n >= 48 ? 1 : 0; }
    fn any(a: bool, b: bool) external pure -> bool { return a || b; }
    fn all(a: bool, b: bool) external pure -> bool { return a && b; }
    fn needs(a: bool, n: uint32) external pure { require(a || n >= 48); }
    fn stored(n: uint32) external view -> bool { return open || n >= 48; }
    fn keep(a: bool, b: bool) external { open = a && b; }
    fn neither(a: bool, b: bool) external pure -> uint256 { return !(a && b) ? 1 : 0; }
    fn nested(a: bool, b: bool, c: bool) external pure -> bool { return a && (b || c); }
    fn mixed(a: bool, b: bool, c: bool) external pure -> bool { return !(a && b) || c; }
}' 'specification Flags
field open: bool
create() { }
call either(a: bool, n: uint32) -> (uint256) { return a == 1 || n >= 48 }
call both(a: bool, n: uint32) -> (uint256) { return a == 1 && n >= 48 }
call any(a: bool, b: bool) -> (bool) { return a == 1 || b == 1 }
call all(a: bool, b: bool) -> (bool) { return a == 1 && b == 1 }
call needs(a: bool, n: uint32) { require a == 1 || n >= 48 }
call stored(n: uint32) -> (bool) {
  require open <= 1
  return open == 1 || n >= 48
}
call keep(a: bool, b: bool) { open := a == 1 && b == 1 }
call neither(a: bool, b: bool) -> (uint256) { return a == 0 || b == 0 }
call nested(a: bool, b: bool, c: bool) -> (bool) { return a == 1 && (b == 1 || c == 1) }
call mixed(a: bool, b: bool, c: bool) -> (bool) { return a == 0 || b == 0 || c == 1 }'
in_both flags
wrong_in_both flags-or-as-and flags 'uint256) { return a == 1 || n >= 48 }' 'uint256) { return a == 1 && n >= 48 }' either
wrong_in_both flags-one-ignored flags 'require a == 1 || n >= 48' 'require n >= 48' needs
wrong_in_both flags-dirty-field flags 'require open <= 1' 'require open <= 2' stored
wrong_in_both flags-other-nesting flags 'a == 1 && (b == 1 || c == 1)' 'a == 1 && b == 1 || c == 1' nested

# The optimizer folds the doubling into the mask, which becomes 0x1e. Dividing twice is dividing once. Two shifted halves
# share no bits.
contract digits 'contract Digits {
    fn doubled(x: uint64) external pure -> uint64 { return ((x >> 4) & 0xf) * 2; }
    fn middle(x: uint64) external pure -> uint64 { return x & 0xffff0000; }
    fn cleared(x: uint256) external pure -> uint256 { return x & ~uint256(0xffff0000); }
    fn decimal(x: uint64) external pure -> uint64 { return x / 100 % 10; }
    fn swapped(x: uint8) external pure -> uint8 { return (x & 0xf0) >> 4 | (x & 0x0f) << 4; }
}' 'specification Digits
create() { }
call doubled(x: uint64) -> (uint64) { return 2 * (x / 16 % 16) }
call middle(x: uint64) -> (uint64) { return x / 2 ** 16 % 2 ** 16 * 2 ** 16 }
call cleared(x: uint256) -> (uint256) { return x - x / 2 ** 16 % 2 ** 16 * 2 ** 16 }
call decimal(x: uint64) -> (uint64) { return x / 10 / 10 % 10 }
call swapped(x: uint8) -> (uint8) { return x % 16 * 16 + x / 16 }'
in_both digits
wrong_in_both digits-wider-mask digits 'x / 16 % 16' 'x / 16 % 32' doubled
wrong_in_both digits-short-mask digits 'return x / 2 ** 16 % 2 ** 16 * 2 ** 16' 'return x / 2 ** 16 % 2 ** 15 * 2 ** 16' middle
wrong_in_both digits-one-more-division digits 'x / 10 / 10 % 10' 'x / 10 / 10 / 10 % 10' decimal

contract ceiling 'contract Ceiling {
    fn up(a: uint128, b: uint128, c: uint64) external pure -> uint256 {
        require(c != 0);
        return (uint256(a) * b + c - 1) / c;
    }
}' 'specification Ceiling
create() { }
call up(a: uint128, b: uint128, c: uint64) -> (uint256) {
  require c != 0
  return (a * b + c - 1) / c
}'
in_both ceiling
wrong_in_both ceiling-one-more ceiling '(a * b + c - 1) / c' '(a * b + c) / c' up
cp "$work/ceiling/c/SPEC" "$work/ceiling-too-large.SPEC"
edit "$work/ceiling-too-large.SPEC" '(a * b + c - 1) / c' 'a * b * c'
control ceiling-names-the-value 'SPEC_INVALID: up: ' 'arg0.*could not be shown to fit a word' \
  "$work/ceiling/default/c" "$work/ceiling-too-large.SPEC"

# Each round makes the sum a longer term. The specification is right, but only the budget ends the search.
contract endless 'contract Endless {
    fn run(rounds: uint256) external pure {
        let mut todo = rounds;
        let mut sum: uint256 = 0;
        while todo > 0 {
            todo -= 1;
            sum = (sum + todo % 7) % 1000;
        }
        require(sum > 1000);
    }
}' 'specification Endless
create() { }
call run(rounds: uint256) { require false }'
for profile in default optimized; do
  build endless "$profile"
  control "endless-$profile" 'PROOF_EXHAUSTED: run: ' . "$work/endless/$profile/c" "$work/endless/c/SPEC"
done

copy_example box_office box_office
build box_office optimized
control box-office proved . "$work/box_office/optimized/c" "$work/box_office/c/SPEC"

# --- 4e. What the build says about a field. ------------------------------------------------------
# An enum's field and key are written with the number of variants. The ABI calls both `uint8`, so only this tells a wrong
# number. For an argument the number is part of the theorem: larger values revert.
contract modes 'enum Mode { Off, Slow, Fast }
contract Modes {
    storage mode: Mode;
    storage uses: Mode => uint256;
    fn set(m: Mode) external { mode = m; uses[m] = 1; }
    fn get() external view -> Mode { return mode; }
}' 'specification Modes
field mode: enum 3
field uses: enum 3 => uint256
create() { }
call set(m: enum 3) {
  mode := m
  uses[m] := 1
}
call get() -> (enum 3) {
  require mode < 3
  return mode
}'
in_both modes
wrong_text modes-field-more modes 'field mode: enum 3' 'field mode: enum 4' 'field .mode. is .enum 3. in the contract'
wrong_text modes-field-fewer modes 'field mode: enum 3' 'field mode: enum 2' 'field .mode. is .enum 3. in the contract'
wrong_text modes-field-as-word modes 'field mode: enum 3' 'field mode: uint8' 'field .mode. is .enum 3. in the contract'
wrong_text modes-key-more modes 'field uses: enum 3' 'field uses: enum 4' 'field .uses. is .enum 3 => uint256. in the contract'
wrong_in_both modes-argument-more modes 'set(m: enum 3)' 'set(m: enum 4)' set
wrong_in_both modes-argument-fewer modes 'set(m: enum 3)' 'set(m: enum 2)' set
wrong_in_both modes-stored-more modes 'require mode < 3' 'require mode < 4' get

# Neither path condition mentions the argument or the fields, only what the two ends store and return.
contract limits 'contract Limits {
    storage private fee: uint256;
    storage private cap: uint256;
    fn setFee(x: uint256) external { fee = x; }
    fn getCap() external view -> uint256 { return cap; }
}' 'specification Limits
field fee: uint256
field cap: uint256
create() { }
call setFee(x: uint256) { fee := x }
call getCap() -> (uint256) { return cap }'
in_both limits
wrong_in_both limits-other-field-written limits 'fee := x' 'cap := x' setFee
wrong_in_both limits-other-field-read limits 'return cap' 'return fee' getCap

# A specification names a field without its contract, so it could mean only one of these two and not say which.
contract shadowed 'abstract contract Base {
    storage private x: uint256;
    fn low() external view -> uint256 { return x; }
}
contract Shadowed is Base {
    storage private x: uint256;
    fn set(v: uint256) external { x = v; }
}' 'specification Shadowed
field x: uint256
create() { }
call low() -> (uint256) { return x }
call set(v: uint256) { x := v }'
build shadowed
control shadowed-field 'PROOF_UNSUPPORTED: ' 'two contracts of the program have a field .x.' "$work/shadowed/default/c" "$work/shadowed/c/SPEC"

# --- 5. What is out of scope says so. ------------------------------------------------------------
# `spend` has a Rattle proof. The loop around it has none, although this specification is right.
mkdir -p "$work/loop/c"
cat >"$work/loop/c/contract.barchan" <<'BARCHAN'
item spend(uint256, uint256) -> (uint256);

contract Countdown {
    storage private left: uint256;

    constructor() {}

    fn run(rounds: uint256) external {
        let mut todo = rounds;
        while todo > 0 {
            todo -= 1;
            left = spend(8, 1);
        }
    }
}
BARCHAN
cat >"$work/loop/c/SPEC" <<'SPEC'
specification Countdown
field left: uint256
create() { }
call run(rounds: uint256) { if rounds > 0 { left := 7 } }
SPEC
build loop
control unbounded-loop 'PROOF_EXHAUSTED: run: ' . "$work/loop/default/c" "$work/loop/c/SPEC"

spec=$work/tariff/c/SPEC
patch_yul external-call tariff "$quote" "pop(call(gas(), caller(), 0, 0, 0, 0, 0)) $quote"
control external-call 'PROOF_UNSUPPORTED: quote: ' 'quote: an external call, CALL at byte' "$work/external-call/default/c" "$spec"

# --- 5b. Value and unknown selectors. ------------------------------------------------------------
# A specification says that both revert. A contract that does something else with them is refused by name. If its manifest
# hides that, the search meets the call that shows it, and the proof of the contract without the form does not check.
till() { # NAME CONSTRUCTOR DEPOSIT REST: a contract that proves when nothing in it takes value or other selectors
  contract "$1" "contract Till {
    storage total: uint256;
    $2 { total = first; }
    $3 { total = amount; }
    fn read() external view -> uint256 { return total; }
    $4
}" 'specification Till
field total: uint256
create(first: uint256) { total := first }
call deposit(amount: uint256) { total := amount }
call read() -> (uint256) { return total }'
  build "$1"
}
# The same build with a manifest that lists none of the new forms.
hide() { # NAME
  cp -r "$work/$1/default/c" "$work/$1-hidden"
  jq 'del(.receive, .fallback, .constructor.mutability) | .endpoints[].mutability |= if . == "payable" then "nonpayable" else . end' \
    "$work/$1/default/c/build.json" >"$work/$1-hidden/build.json"
}
refused_till() { # NAME BECAUSE CASE CONSTRUCTOR DEPOSIT REST
  till "$1" "$4" "$5" "$6"
  control "$1" 'PROOF_UNSUPPORTED: ' "$2" "$work/$1/default/c" "$till_spec"
  # The saved proof is not even read.
  control "$1-with-proof" 'PROOF_UNSUPPORTED: ' "$2" "$work/$1/default/c" "$till_spec" --proof "$work/till-proof"
  hide "$1"
  control "$1-hidden" "PROOF_DIFFERS: $3: " 'The two ends differ: for example with' "$work/$1-hidden" "$till_spec"
  readdress "$1-readdressed" "$work/till-proof" "$till_spec" "$work/$1-hidden"
  control "$1-hidden-with-proof" PROOF_REJECTED '^(Build|Parts[0-9]+): ' "$work/$1-hidden" "$till_spec" --proof "$work/$1-readdressed"
}
till_spec=$work/till/c/SPEC
rejecting='constructor(first: uint256)' deposit='fn deposit(amount: uint256) external'
till till "$rejecting" "$deposit" ''
"$prover" search "$till_spec" "$work/till/default/c" "$work/till-proof" >/dev/null
control till proved . "$work/till/default/c" "$till_spec" --proof "$work/till-proof"
refused_till till-payable 'deposit\(uint256\). is payable, and a specification says' deposit "$rejecting" "$deposit payable" ''
refused_till till-payable-constructor 'the constructor is payable, and a specification says' create "$rejecting payable" "$deposit" ''
refused_till till-receive 'receive. takes calls without calldata, and a specification says' 'any other selector' \
  "$rejecting" "$deposit" 'receive() external payable { total += 1; }'
refused_till till-fallback 'fallback. takes calls that no entry point does, and a specification says' 'any other selector' \
  "$rejecting" "$deposit" 'fallback() external { total += 1; }'

# --- 5c. Shapes that a specification has no words for. -------------------------------------------
# A field is the value of a whole slot, and an event's first topic is its signature. A field with a part of its slot and
# an anonymous event are refused by name. If the manifest hides them, the bytes still differ from the specification.
shape() { # NAME CLAUSE ANONYMOUS
  contract "$1" "contract Shape $2{
    storage total: uint128;
    event Set(amount: uint128)$3;
    fn put(amount: uint128) external { total = amount; }
    fn tell(amount: uint128) external { emit Set(amount); }
}" 'specification Shape
field total: uint128
event Set(uint128)
create() { }
call put(amount: uint128) { total := amount }
call tell(amount: uint128) { emit Set(amount) }'
  build "$1"
}
refused_shape() { # NAME BECAUSE CASE CLAUSE ANONYMOUS
  shape "$1" "$4" "$5"
  control "$1" 'PROOF_UNSUPPORTED: ' "$2" "$work/$1/default/c" "$work/shape/c/SPEC"
  cp -r "$work/$1/default/c" "$work/$1-hidden"
  jq 'del(.coverage.lean_runtime_theorem.unmodelled)' "$work/$1/default/c/build.json" >"$work/$1-hidden/build.json"
  control "$1-hidden" "PROOF_DIFFERS: $3: " . "$work/$1-hidden" "$work/shape/c/SPEC"
}
shape shape '' ''
control shape proved . "$work/shape/default/c" "$work/shape/c/SPEC"
refused_shape shape-packed 'the field .total. has only a part of its slot' put 'layout packed ' ''
refused_shape shape-anonymous 'the event .Set\(uint128\). is anonymous' tell '' ' anonymous'
for storage in 'transient lock: uint256' 'note: string'; do
  name=shape-${storage%%:*} name=${name/ /-}
  contract "$name" "contract Shape { storage $storage; }" "$(<"$work/shape/c/SPEC")"
  build "$name"
  control "$name" 'PROOF_UNSUPPORTED: ' 'the field .(lock. is transient|note. holds .string.)' "$work/$name/default/c" "$work/shape/c/SPEC"
done

# An immutable is zero in runtime.hex. So a specification can be right about those bytes, but not about what the
# creation code installs.
contract immutable 'contract Limit {
    immutable cap: uint256;
    constructor() { cap = 5; }
    fn limit() external view -> uint256 { return cap; }
}' 'specification Limit
create() { }
call limit() -> (uint256) { return 0 }'
build immutable
limit=$work/immutable/default/c
control immutable 'PROOF_UNSUPPORTED: ' 'the immutable .cap. is in the code' "$limit" "$work/immutable/c/SPEC"
# Each of the two sections of the manifest is enough for that.
hide_immutable() { # NAME FILTER
  cp -r "$limit" "$work/$1"
  jq "$2" "$limit/build.json" >"$work/$1/build.json"
}
hide_immutable immutable-listed 'del(.coverage.lean_runtime_theorem.unmodelled)'
control immutable-listed 'PROOF_UNSUPPORTED: ' 'the immutable .cap. is in the code' "$work/immutable-listed" "$work/immutable/c/SPEC"
hide_immutable immutable-hidden 'del(.coverage.lean_runtime_theorem.unmodelled, .immutables, .immutableReferences)'
control immutable-hidden 'PROOF_UNSUPPORTED: create: ' . "$work/immutable-hidden" "$work/immutable/c/SPEC"

# --- 6. Saved proofs that are for something else or are damaged. ---------------------------------
"$prover" search "$work/allowance_token/c/SPEC" "$token" "$work/token-proof" >/dev/null
# The constructor checks `first` twice, so only the creation bytes differ, and the specification is still right.
copy_example token-other-creation allowance_token
edit "$work/token-other-creation/c/contract.barchan" 'mint(first, amount);' $'require(first != address(0));\n        mint(first, amount);'
build token-other-creation
control proof-of-other-creation PROOF_CREATION . "$work/token-other-creation/default/c" "$work/allowance_token/c/SPEC" --proof "$work/token-proof"

readdress other-contract "$work/token-proof" "$spec" "$tariff"
control proof-of-other-contract PROOF_REJECTED . "$tariff" "$spec" --proof "$work/other-contract"

damaged() { cp -r "$saved" "$work/$1"; }
damaged half-part
python3 -I - "$work/half-part/Call1.part" <<'PY'
import pathlib, sys
path = pathlib.Path(sys.argv[1])
facts, certificate = path.read_text().splitlines()
path.write_text(f"{facts}\n{certificate[:len(certificate) // 2]}\n")
PY
control proof-truncated-certificate PROOF_REJECTED '^Parts[0-9]+: ' "$tariff" "$spec" --proof "$work/half-part"
damaged no-certificate
sed -i 2d "$work/no-certificate/Call1.part"
control proof-without-certificate PROOF_INVALID . "$tariff" "$spec" --proof "$work/no-certificate"

# The part assumes that 0 ≤ -1, from which anything follows. The part itself checks; nothing supplies its assumption.
damaged forged-fact
python3 -I - "$work/forged-fact/Call1.part" <<'PY'
import pathlib, sys
P = "BarchanVerify.Prove."
path = pathlib.Path(sys.argv[1])
facts = path.read_text().splitlines()[0].split()

def add(nodes, node):
    """Appends a node of the certificate format and returns its number."""
    nodes.append(node)
    return len(nodes) - 1

def const(nodes, name, universes=0):
    return add(nodes, f"c{name},{universes}")

def app(nodes, f, *args):
    for a in args:
        f = add(nodes, f"a{f},{a}")
    return f

old = len(facts) - 1
minus_one = app(facts, const(facts, "Int.negSucc"), add(facts, "n0"))
false = app(facts, const(facts, P + "Lit.ge"), app(facts, const(facts, P + "T.num"), minus_one))
app(facts, const(facts, "List.cons", 1), const(facts, P + "Lit"), false, old)

cert = []
one = app(cert, const(cert, "Int.ofNat"), add(cert, "n1"))
item = const(cert, P + "Item")
hyp = app(cert, const(cert, P + "Item.hyp"), add(cert, "n0"), one)
items = app(cert, const(cert, "List.cons", 1), item, hyp, app(cert, const(cert, "List.nil", 1), item))
just = app(cert, const(cert, P + "Just.mk"), one, items, one)
app(cert, const(cert, P + "Cert.absurd"), const(cert, P + "SState"), just)
path.write_text(" ".join(facts) + "\n" + " ".join(cert) + "\n")
PY
control proof-forged-fact PROOF_REJECTED '^Main: ' "$tariff" "$spec" --proof "$work/forged-fact"

damaged no-parts
jq '.call_parts = 0' "$saved/proof.json" >"$work/no-parts/proof.json"
control proof-without-parts PROOF_INVALID . "$tariff" "$spec" --proof "$work/no-parts"
damaged quote-in-part
sed -i '2s/$/")/' "$work/quote-in-part/Call1.part"
control proof-with-quote PROOF_INVALID . "$tariff" "$spec" --proof "$work/quote-in-part"
damaged newline-in-part
sed -i '2s/ /\n/' "$work/newline-in-part/Call1.part"
control proof-with-newline PROOF_INVALID . "$tariff" "$spec" --proof "$work/newline-in-part"

# --- The replay in a fresh kernel is not a formality: Lean itself accepts this module. ----------
if [[ kernel-skipped =~ $only ]]; then
  names+=(kernel-skipped)
  mkdir "$work/skipped"
  printf 'set_option debug.skipKernelTC true in\ntheorem impossible : False := by decide +kernel\n#print axioms impossible\n' >"$work/skipped/Skipped.lean"
  lean -R "$work/skipped" -o "$work/skipped/Skipped.olean" "$work/skipped/Skipped.lean" >"$work/skipped/lean.log" 2>&1 ||
    die "Lean refuses a module that skips its kernel, so the control proves nothing: $(<"$work/skipped/lean.log")"
  if LEAN_PATH=$work/skipped leanchecker Skipped >"$work/skipped/replay.log" 2>&1; then
    echo "FAIL kernel-skipped: leanchecker accepts a proof of False" >"$work/kernel-skipped.out"
  elif ! grep -q "while replaying declaration 'impossible" "$work/skipped/replay.log"; then
    echo "FAIL kernel-skipped: leanchecker fails for another reason: $(<"$work/skipped/replay.log")" >"$work/kernel-skipped.out"
  else
    echo "ok   kernel-skipped: leanchecker refuses a proof of False that Lean accepts without axioms" >"$work/kernel-skipped.out"
  fi
fi

# --- Payroll's proof, for its own specification and for the other recipient. ---------------------
if [[ payroll-proof =~ $only ]]; then
  wait
  [[ -f $work/payroll-proof/proof.json ]] || { cat "$work/payroll.log" >&2; die "there is no Payroll proof to check"; }
  parts=$((jobs - 2)) control payroll-proof proved . "$payroll" "$payroll_spec" --proof "$work/payroll-proof"
  control payroll-proof-other-recipient PROOF_SPEC . "$payroll" "$third" --proof "$work/payroll-proof"
  readdress payroll-readdressed "$work/payroll-proof" "$third" "$payroll"
  parts=2 control payroll-proof-readdressed PROOF_REJECTED '^Parts[0-9]+: ' "$payroll" "$third" --proof "$work/payroll-readdressed"
  wait
  echo "Payroll: $(<"$work/payroll-search")"
fi

finish
