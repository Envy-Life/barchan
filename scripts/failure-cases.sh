#!/bin/bash
# RFC 0001–0003 and later acceptance: each broken input must exit nonzero with a diagnostic and publish no
# artifacts.
#
# Run after `eval "$(scripts/setup-toolchain.sh --env)"`, with no other rattle-evm run in progress. It builds
# throwaway crates under rattle/scratch/ and works in .toolchain/failure-cases/, deleting both. It changes no
# tracked file. A wrong compiler pin is covered by `the_compiler_pin_admits_only_its_compiler` in
# tests/translator.rs.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
bazel=${RATTLE_EVM_BAZEL:-bazel}
bin=$root/target/debug/rattle-evm
scratch=$root/rattle/scratch
work=$root/.toolchain/failure-cases
out=$work/out # must stay empty: no case may publish artifacts

crates=() # every scratch crate, so cleanup removes the guard packages generated for each one

# shellcheck disable=SC2329 # Called by the EXIT trap.
cleanup() {
  rm -rf "$work" "$scratch"
  local name
  for name in "${crates[@]}"; do
    rm -rf "$root/rattle/gen/${name}"_evm_*
  done
}
trap cleanup EXIT
rm -rf "$work" "$scratch"
mkdir -p "$out"
cargo build --locked --quiet || exit 1
failures=0

fail() { # MESSAGE [LOG]
  echo "FAIL $1"
  if [ -n "${2-}" ]; then tail -5 "$2"; fi
  failures=$((failures + 1))
}

crate() { # NAME BODY-OF-lib.rt [CRATE-ATTRIBUTE]
  crates+=("$1")
  mkdir -p "$scratch/$1/src" "$scratch/$1/proofs"
  sed "s/counter/$1/" rattle/examples/counter/BUILD.bazel > "$scratch/$1/BUILD.bazel"
  if [ -n "${3-}" ]; then sed -i "s|crate = \":$1\"|crate = \"$3\"|" "$scratch/$1/BUILD.bazel"; fi
  cp rattle/examples/counter/proofs/Lib.antt "$scratch/$1/proofs/"
  printf '%s\n' "$2" > "$scratch/$1/src/lib.rt"
}

expect_failure() { # NAME PATTERN COMMAND...
  local name=$1 pattern=$2
  shift 2
  local log=$work/$name.log
  "$@" > "$log" 2>&1
  local status=$?
  local published
  published=$(find "$out" -mindepth 1 -maxdepth 1 -not -name '.*' | wc -l)
  if [ $status -ne 0 ] && grep -qE "$pattern" "$log" && [ "$published" -eq 0 ]; then
    echo "PASS $name: $(grep -E "$pattern" "$log" | head -1 | cut -c1-160)"
  else
    fail "$name (exit $status, $published artifact dirs, pattern /$pattern/)" "$log"
  fi
}

increment='#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    x + 1
}'

crate false_post '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 2 }
{
    x + 1
}'
expect_failure "false postcondition" 'theorem of //scratch/false_post:false_post' "$bin" build rattle/scratch/false_post --out "$out"

crate narrow_pre '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 100 }
    ensures { result ≡ x + 1 }
{
    x + 1
}'
expect_failure "precondition stricter than the guard" 'theorem of //gen/narrow_pre_evm_guard' "$bin" build rattle/scratch/narrow_pre --out "$out"

crate wraps '#[total]
pub fn increment(x: u8) -> u8
    ensures { result ≡ (x + 1) % 256 }
{
    x.wrapping_add(1)
}'
expect_failure "unsupported operation" 'wraps::increment: .*unsupported' "$bin" build rattle/scratch/wraps --out "$out"

crate constant '#[total]
pub fn increment(x: u8) -> u8
    ensures { result ≡ 5 }
{
    5
}'
expect_failure "result the guard proof can't state" 'constant::increment: returns a constant' "$bin" build rattle/scratch/constant --out "$out"

crate unproved "$increment"
sed -i 's/visibility = \["\/\/visibility:public"\],/&\n    proved = False,/' "$scratch/unproved/BUILD.bazel"
# The export rule needs ProofInfo, and the harness that it declares refuses to depend on an unproved crate.
expect_failure "crate built without proofs" "mandatory providers|can't depend on .*//scratch/unproved:unproved, which isn't proved" "$bin" build rattle/scratch/unproved --out "$out"

crate elsewhere "$increment" "//examples/counter:counter"
expect_failure "export of another package's crate" 'which is not in scratch/elsewhere' "$bin" build rattle/scratch/elsewhere --out "$out"

# RFC 0017: the export is printed from the MIR that a verdict checked, and the crate's .rtm must match it. A
# forwarding rule pairs one crate's proof with another's .rtm; the donor is also named `counter`, so its items
# have the same ids, and it differs only in two copies, which the guard proof can't see.
mkdir -p "$scratch/subst" "$scratch/subst_donor/src" "$scratch/subst_donor/proofs"
cat > "$scratch/subst/defs.bzl" << 'EOF_BZL'
"""A crate with the proof of one crate and a copy of another's .rtm, owned by this target."""

load("@rattle//bazel:foreign.bzl", "ForeignInfo")
load("@rattle//bazel:proofs.bzl", "ProofInfo")
load("@rattle//bazel:rules.bzl", "CrateInfo")

def _impl(ctx):
    crate = ctx.attr.mir_from[CrateInfo]
    rtm = [f for f in crate.mir.to_list() if f.extension == "rtm" and f.owner == ctx.attr.mir_from.label]
    copy = ctx.actions.declare_file(ctx.label.name + ".rtm")
    ctx.actions.symlink(output = copy, target_file = rtm[0])
    fields = {k: getattr(crate, k) for k in dir(crate) if k not in ["mir", "to_json", "to_proto"]}
    proof = ctx.attr.proof_from
    return [CrateInfo(mir = depset([copy]), **fields), proof[ProofInfo], proof[ForeignInfo]]

substituted = rule(implementation = _impl, attrs = {
    "mir_from": attr.label(providers = [CrateInfo]),
    "proof_from": attr.label(providers = [ProofInfo, ForeignInfo]),
})
EOF_BZL
printf 'exports_files(["defs.bzl"])\n' > "$scratch/subst/BUILD.bazel"
cp rattle/examples/counter/BUILD.bazel "$scratch/subst_donor/"
cp rattle/examples/counter/proofs/Lib.antt "$scratch/subst_donor/proofs/"
printf '%s\n' '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    let y = x + 1;
    let z = y;
    z
}' > "$scratch/subst_donor/src/lib.rt"
substituted() { # NAME MIR-FROM PROOF-FROM
  mkdir -p "$scratch/$1/src"
  cp rattle/examples/counter/src/lib.rt "$scratch/$1/src/"
  printf '%s\n' 'load("//:defs.bzl", "rattle_evm_export")' 'load("//scratch/subst:defs.bzl", "substituted")' '' \
    "substituted(name = \"counter\", mir_from = \"$2\", proof_from = \"$3\")" '' \
    'rattle_evm_export(name = "evm", crate = ":counter", functions = ["increment"])' > "$scratch/$1/BUILD.bazel"
}
substituted subst_mir //scratch/subst_donor:counter //examples/counter:counter
expect_failure "MIR substituted after the check" 'counter::increment in .*differs from the MIR that the verdict checked' "$bin" build rattle/scratch/subst_mir --out "$out"
substituted subst_proof //examples/counter:counter //scratch/subst_donor:counter
expect_failure "proof substituted under the MIR" 'counter::increment in .*differs from the MIR that the verdict checked' "$bin" build rattle/scratch/subst_proof --out "$out"
crate other_harness "$increment"
cat >> "$scratch/other_harness/BUILD.bazel" << 'EOF_BUILD'

rattle_library(
    name = "counter_harness",
    root = "//export:harness.rt",
    srcs = ["//export:harness.rt"],
    proofs = [],
    specs = [],
    deps = ["//examples/counter"],
)
EOF_BUILD
sed -i 's|    functions = \["increment"\],|&\n    harness = ":counter_harness",|' "$scratch/other_harness/BUILD.bazel"
expect_failure "harness over another crate" "the harness .*//scratch/other_harness:counter_harness doesn't cover the theorem of .*//scratch/other_harness:other_harness" "$bin" build rattle/scratch/other_harness --out "$out"

# RFC 0002 wrappers. A wrapper's guard is proved like a pure one's, and its EVM.json must fit the export.
stored() { # NAME STEP SLOT BODY-OF-lib.rt
  crate "$1" "$4"
  printf '{"version":1,"kind":"stored-counter","step":"%s","slot":%s}\n' "$2" "$3" > "$scratch/$1/EVM.json"
}
narrow='#[total]
pub fn increment(x: u8) -> u8
    requires { x < 100 }
    ensures { result ≡ x + 1 }
{
    x + 1
}'
stored stored_narrow increment 0 "$narrow"
expect_failure "wrapped precondition stricter than the guard" 'theorem of //gen/stored_narrow_evm_guard' "$bin" build rattle/scratch/stored_narrow --out "$out"
stored stored_slot increment 1 "$increment"
expect_failure "unsupported storage slot" 'stored_slot.*field .slot.: unsupported slot 1' "$bin" build rattle/scratch/stored_slot --out "$out"
stored stored_step decrement 0 "$increment"
expect_failure "unknown step" 'stored_step.*field .step.: .decrement. is not exported' "$bin" build rattle/scratch/stored_step --out "$out"

# RFC 0003: a caller policy is checked before any proof. (`caller` is a Bash builtin.)
caller_policy() { # NAME STEP ALLOWED
  crate "$1" "$increment"
  printf '{"version":1,"kind":"caller","step":"%s","allowed":"%s"}\n' "$2" "$3" > "$scratch/$1/EVM.json"
}
caller_policy caller_short increment 0x111111111111111111111111111111111111111
expect_failure "truncated caller address" 'caller_short.*field .allowed.: expected 40 hex digits' "$bin" build rattle/scratch/caller_short --out "$out"
caller_policy caller_zero increment 0x0000000000000000000000000000000000000000
expect_failure "zero caller address" 'caller_zero.*field .allowed.: the zero address' "$bin" build rattle/scratch/caller_zero --out "$out"
caller_policy caller_step decrement 0x1111111111111111111111111111111111111111
expect_failure "unknown caller step" 'caller_step.*field .step.: .decrement. is not exported' "$bin" build rattle/scratch/caller_step --out "$out"

# RFC 0004: u16 piecewise crates, from rattle/examples/quote.
piecewise() { # NAME BODY-OF-lib.rt
  crates+=("$1")
  mkdir -p "$scratch/$1/src" "$scratch/$1/proofs"
  sed -e "s/name = \"quote\"/name = \"$1\"/" -e "s/crate = \":quote\"/crate = \":$1\"/" \
    rattle/examples/quote/BUILD.bazel > "$scratch/$1/BUILD.bazel"
  cp rattle/examples/quote/proofs/Lib.antt "$scratch/$1/proofs/"
  printf '%s\n' "$2" > "$scratch/$1/src/lib.rt"
}
piecewise quote_narrow '#[total]
pub fn quote(x: u16) -> u16
    requires { x ≤ 21000 }
    ensures { x < 10 → result ≡ x + 1 }
    ensures { x ≥ 10 → result ≡ (x - 10) * 3 }
{
    if x < 10 { x + 1 } else { (x - 10) * 3 }
}'
expect_failure "piecewise precondition stricter than the guard" 'theorem of //gen/quote_narrow_evm_guard' "$bin" build rattle/scratch/quote_narrow --out "$out"
# The export prints the inner branch in full (schema 5, RFC 0017), but u16 keeps RFC 0004's single branch: the
# validator rejects the arm's comparison, at op 1.then.0.
piecewise quote_nested '#[total]
pub fn quote(x: u16) -> u16
    requires { x ≤ 21855 }
    ensures { x ≥ 10 → result ≡ (x - 10) * 3 }
{
    if x < 10 { if x < 5 { x + 1 } else { x + 2 } } else { (x - 10) * 3 }
}'
expect_failure "nested branch" 'quote_nested::quote: op 1\.then\.0: a comparison is supported only as the branch.s test' "$bin" build rattle/scratch/quote_nested --out "$out"
# Wrappers keep the RFC 0001 subset: a branching u16 step is refused by the wrapper, and a branching u8
# step by validation, since u8 has no comparison.
piecewise stored_quote "$(cat rattle/examples/quote/src/lib.rt)"
printf '{"version":1,"kind":"stored-counter","step":"quote","slot":0}\n' > "$scratch/stored_quote/EVM.json"
expect_failure "stored counter around a branching u16 step" 'stored_quote.*field .step.: stored_quote::quote must take one u8 and return u8' "$bin" build rattle/scratch/stored_quote --out "$out"
stored stored_branch increment 0 '#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    if x < 10 { x + 1 } else { (x - 10) + 11 }
}'
expect_failure "stored counter around a branching u8 step" 'stored_branch::increment: op 0: binary operator .lt. on u8 is unsupported' "$bin" build rattle/scratch/stored_branch --out "$out"

# RFC 0010: word crates, from rattle/examples/balance_math, with their EVM.json plan.
words() { # NAME SED-EXPRESSION-FOR-lib.rt [SED-EXPRESSION-FOR-EVM.json]
  crates+=("$1")
  mkdir -p "$scratch/$1"
  cp -r rattle/examples/balance_math/. "$scratch/$1/"
  sed -i "s/balance_math/$1/g" "$scratch/$1/BUILD.bazel"
  sed -i "$2" "$scratch/$1/src/lib.rt"
  if [ -n "${3-}" ]; then sed -i "$3" "$scratch/$1/EVM.json"; fi
}
# A strict `<` admits a = s nowhere, but the EVM code does: the guard proof finds s = a.
words words_narrow '/requires/s/ah ≤ sl/ah < sl/'
expect_failure "word precondition stricter than the guard" 'theorem of //gen/words_narrow_evm_guard' "$bin" build rattle/scratch/words_narrow --out "$out"
# RFC 0006: two fields at one root would alias; the plan is rejected before any proof.
words words_state 's/x/x/' 's/"kind": "contract",/"kind": "contract", "state": [{"name": "a", "root": 0, "keys": [], "type": "uint256"}, {"name": "b", "root": 0, "keys": [], "type": "uint256"}],/'
expect_failure "state fields share a root" '.b. repeats the name or root 0 of .a.' "$bin" build rattle/scratch/words_state --out "$out"
words words_item 's/x/x/' 's/"item": "covers"/"item": "uncovered"/'
expect_failure "plan item not exported" 'item .uncovered. is not exported' "$bin" build rattle/scratch/words_item --out "$out"

# RFC 0017: checked word arithmetic, from rattle/examples/word_math with its CONTRACT.
word_math() { # NAME SED-EXPRESSION-FOR-lib.rt [SED-EXPRESSION-FOR-BUILD.bazel] [SED-EXPRESSION-FOR-CONTRACT]
  crates+=("$1")
  mkdir -p "$scratch/$1"
  cp -r rattle/examples/word_math/. "$scratch/$1/"
  sed -i "s/word_math/$1/g" "$scratch/$1/BUILD.bazel"
  sed -i "$2" "$scratch/$1/src/lib.rt"
  if [ -n "${3-}" ]; then sed -i "$3" "$scratch/$1/BUILD.bazel"; fi
  if [ -n "${4-}" ]; then sed -i "$4" "$scratch/$1/CONTRACT"; fi
}
# Without `_below`, the EVM code admits divisors of 2⁶⁴ and more whose remainders stay small, which the
# precondition `d < 2⁶⁴` excludes: the guard proof fails.
word_math wm_unbounded '/let _below/d'
expect_failure "divisor bound the EVM code does not check" 'theorem of //gen/wm_unbounded_evm_guard' "$bin" build rattle/scratch/wm_unbounded --out "$out"
# A helper must be exported with its callers, so its body is checked and translated too.
word_math wm_hidden 's/x/x/' 's/"wide_mul", //'
expect_failure "call of a function the export omits" 'wm_hidden::mul_words: op 0: statement Call is unsupported unless it calls another function the crate exports' "$bin" build rattle/scratch/wm_hidden --out "$out"
# A uint64 divisor is one limb; declaring it a word gives the item one limb too many.
word_math wm_limbs 's/x/x/' '' 's/^item div_words(uint256, uint64)/item div_words(uint256, uint256)/'
expect_failure "uint64 item parameter declared as a word" 'wm_limbs/CONTRACT: [0-9]+:[0-9]+: expected uint256, found uint64' "$bin" build rattle/scratch/wm_limbs --out "$out"

# RFC 0017: declarations, from rattle/examples/ledger. A broken CONTRACT fails before any proof, names the
# conflict, and leaves the last good build in place.
declared() { # NAME SED-EXPRESSION-FOR-CONTRACT
  crates+=("$1")
  mkdir -p "$scratch/$1"
  cp -r rattle/examples/ledger/. "$scratch/$1/"
  sed -i "s/ledger/$1/g" "$scratch/$1/BUILD.bazel"
  sed -i "$2" "$scratch/$1/CONTRACT"
}
declared declared_dup 's/^storage balances:/storage covers:/; s/balances\[/covers[/g'
expect_failure "declared name used twice" '7:9: duplicate name .covers.: already declared at 4:6 as an item' "$bin" build rattle/scratch/declared_dup --out "$out"
declared declared_both 's/x/x/'
cp tests/fixtures/declare/ledger.json "$scratch/declared_both/EVM.json"
expect_failure "declarations beside an EVM.json" 'has both EVM.json and CONTRACT' "$bin" build rattle/scratch/declared_both --out "$out"
declared declared_kept 's/x/x/'
kept=$work/kept
if "$bin" build rattle/scratch/declared_kept --out "$kept" > "$work/kept.log" 2>&1; then
  before=$(sha256sum "$kept"/declared_kept/* | sha256sum)
  sed -i 's/^item covers(uint256, uint256) -> (bool)$/item covers(uint256, uint256) -> (uint256)/' "$scratch/declared_kept/CONTRACT"
  expect_failure "declared result of the wrong type" 'expected uint256, found a bool' "$bin" build rattle/scratch/declared_kept --out "$kept"
  if [ "$(sha256sum "$kept"/declared_kept/* | sha256sum)" = "$before" ]; then
    echo "PASS the last good declared build is unchanged"
  else
    fail "the last good declared build changed after a failed build"
  fi
else
  fail "could not build rattle/scratch/declared_kept for the preservation case" "$work/kept.log"
fi

# RFC 0018: external calls and the `divmod` builtin, from rattle/examples/pool. The crate is renamed, proofs
# included, so its generated packages do not clash with the example's. Each broken CONTRACT fails before any proof.
pooled() { # NAME SED-EXPRESSION-FOR-CONTRACT
  crates+=("$1")
  mkdir -p "$scratch/$1"
  cp -r rattle/examples/pool/. "$scratch/$1/"
  sed -i "s/pool/$1/g" "$scratch/$1/BUILD.bazel" "$scratch/$1/proofs/"*.antt
  sed -i "$2" "$scratch/$1/CONTRACT"
}
pooled pool_unknown '0,/input\.transferFrom(/s//input.transferForm(/'
expect_failure "call of an undeclared extern" 'CONTRACT: [0-9]+:[0-9]+: unknown extern .transferForm.' "$bin" build rattle/scratch/pool_unknown --out "$out"
pooled pool_arity '0,/output\.transfer(caller, out)/s//output.transfer(out)/'
expect_failure "extern call with too few arguments" 'CONTRACT: [0-9]+:[0-9]+: extern .transfer. \(declared at [0-9]+:[0-9]+\) takes 2 arguments, found 1' "$bin" build rattle/scratch/pool_arity --out "$out"
pooled pool_argument '0,/output\.transfer(caller, out)/s//output.transfer(out, out)/'
expect_failure "extern argument of the wrong type" 'CONTRACT: [0-9]+:[0-9]+: expected address, found uint256 .out., as argument 1 of extern .transfer.' "$bin" build rattle/scratch/pool_argument --out "$out"
pooled pool_param 's/^extern transfer(to: address, value: uint256)/extern transfer(to: address, value: uint64)/'
expect_failure "extern parameter of an unsupported type" 'CONTRACT: [0-9]+:[0-9]+: extern .transfer. uses uint64' "$bin" build rattle/scratch/pool_param --out "$out"
pooled pool_results '0,/let paid = output\.transfer(/s//let (paid, more) = output.transfer(/'
expect_failure "extern results bound to too many names" 'CONTRACT: [0-9]+:[0-9]+: extern .transfer. \(declared at [0-9]+:[0-9]+\) returns 1 value.*binds 2' "$bin" build rattle/scratch/pool_results --out "$out"
pooled pool_result_type 's/^extern transfer(to: address, value: uint256) -> (bool)/extern transfer(to: address, value: uint256) -> (uint256)/'
expect_failure "extern result of the wrong type" 'CONTRACT: [0-9]+:[0-9]+: .*(expected|found) (a )?bool' "$bin" build rattle/scratch/pool_result_type --out "$out"
pooled pool_discard '0,/let paid = output\.transfer(/s//let _ = output.transfer(/'
expect_failure "discarded extern result" 'CONTRACT: [0-9]+:[0-9]+: ._. discards what extern .transfer.' "$bin" build rattle/scratch/pool_discard --out "$out"
pooled pool_divmod '0,/^    return out$/s//    return q/'
expect_failure "divmod result used outside an item" 'CONTRACT: [0-9]+:[0-9]+: .q. is a result of .divmod. at [0-9]+:[0-9]+; divmod results must be checked by an item' "$bin" build rattle/scratch/pool_divmod --out "$out"
pooled pool_kept 's/x/x/'
if "$bin" build rattle/scratch/pool_kept --out "$kept" > "$work/pool_kept.log" 2>&1; then
  before=$(sha256sum "$kept"/pool_kept/* | sha256sum)
  sed -i '0,/^    return out$/s//    return q/' "$scratch/pool_kept/CONTRACT"
  expect_failure "divmod result returned from the built pool" 'divmod results must be checked by an item' "$bin" build rattle/scratch/pool_kept --out "$kept"
  if [ "$(sha256sum "$kept"/pool_kept/* | sha256sum)" = "$before" ]; then
    echo "PASS the last good pool build is unchanged"
  else
    fail "the last good pool build changed after a failed build"
  fi
else
  fail "could not build rattle/scratch/pool_kept for the preservation case" "$work/pool_kept.log"
fi

# A saved configuration edited after the build fails replay before any node starts.
good=$work/good
if "$bin" build rattle/examples/stored_counter --out "$good" > "$work/good.log" 2>&1; then
  sed -i 's/"slot":0/"slot":1/' "$good/stored_counter/EVM.json"
  expect_failure "edited saved EVM.json" 'EVM.json does not match its digest' "$bin" test-artifacts "$good/stored_counter" --oracle rattle/examples/stored_counter/ORACLE --anvil /nonexistent/anvil
else
  fail "could not build rattle/examples/stored_counter for the replay case" "$work/good.log"
fi

# Corrupt and foreign MIR, read by the exporter itself. Bazel builds it as a tool (exec configuration) of the
# counter's export, so ask Bazel for that configured target's file rather than searching the output tree.
rtm=$(cd rattle && "$bazel" cquery --output=files --output_groups=mir //examples/counter:evm 2> /dev/null | head -1)
rtm=$root/rattle/$rtm
verified=$(cd rattle && "$bazel" cquery --output=files --output_groups=verified //examples/counter:evm 2> /dev/null | head -1)
verified=$root/rattle/$verified
exporter=$(cd rattle && "$bazel" cquery --output=files 'filter("^//export:rattle_evm_export$", deps(//examples/counter:evm))' 2> /dev/null)
exporter=$root/rattle/$exporter
if [ ! -f "$rtm" ] || [ ! -f "$verified" ] || [ "$(printf '%s\n' "$exporter" | wc -l)" -ne 1 ] || [ ! -x "$exporter" ]; then
  fail "could not find the counter's .rtm ($rtm), verified MIR ($verified) or the exporter ($exporter); run \`rattle-evm build rattle/examples/counter\` first"
else
  export_args=(--crate counter --target //examples/counter:counter --function increment --verified "$verified" --output "$work/x")
  head -c 100 "$rtm" > "$work/truncated.rtm"
  expect_failure "truncated MIR" 'damaged' "$exporter" "${export_args[@]}" "$work/truncated.rtm"
  python3 -I -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[-3] ^= 0x40; open(sys.argv[2], "wb").write(b)' "$rtm" "$work/flipped.rtm"
  expect_failure "MIR with a flipped byte" 'damaged' "$exporter" "${export_args[@]}" "$work/flipped.rtm"
  sed 's/^rattle [0-9a-f]\{4\}/rattle ffff/' "$rtm" > "$work/otherc.rtm"
  expect_failure "MIR from another compiler" 'another version of the compiler' "$exporter" "${export_args[@]}" "$work/otherc.rtm"
  expect_failure "missing function" 'has no function counter::nope' "$exporter" --crate counter --target //examples/counter:counter --function nope --verified "$verified" --output "$work/x" "$rtm"
  expect_failure "export without a verdict" 'no --verified FILE' "$exporter" --crate counter --target //examples/counter:counter --function increment --output "$work/x" "$rtm"
  head -c "$(($(wc -c < "$verified") / 2))" "$verified" > "$work/truncated.mir"
  expect_failure "truncated verdict MIR" "isn't a file of MIR that a verdict wrote" "$exporter" --crate counter --target //examples/counter:counter --function increment --verified "$work/truncated.mir" --output "$work/x" "$rtm"
fi

# solc: the wrong release, and a pinned-looking solc whose JSON reports an error.
printf '#!/bin/sh\necho "Version: 0.8.29+commit.ab55807c.Linux.g++"\n' > "$work/solc-old"
# shellcheck disable=SC2016 # The single-quoted text is the fake solc's own script.
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "Version: 0.8.30+commit.73712a01.Linux.g++"; exit; }\ncat >/dev/null\necho '"'"'{"errors":[{"severity":"error","formattedMessage":"injected failure"}]}'"'"'\n' > "$work/solc-bad"
chmod +x "$work/solc-old" "$work/solc-bad"
expect_failure "wrong solc version" 'requires solc 0.8.30' "$bin" build rattle/examples/counter --out "$out" --solc "$work/solc-old"
expect_failure "failed solc invocation" 'injected failure' "$bin" build rattle/examples/counter --out "$out" --solc "$work/solc-bad"

echo "failure cases: $failures failed"
exit $((failures > 0))
