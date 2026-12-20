# shellcheck shell=bash
# Sourced by anvil-compare.sh and opcodes.sh: a private Anvil node on loopback and a JSON-RPC helper.
#
#   start_node <log-file>   starts `anvil` on 127.0.0.1 with an OS-chosen port, sets anvil_pid and url
#   rpc <method> <params>   prints the JSON-RPC response; fails if the request fails
#
# The caller must define `die` and kill "$anvil_pid" on exit.

start_node() {
  anvil --host 127.0.0.1 --port 0 --hardfork cancun >"$1" 2>&1 &
  anvil_pid=$!
  local port="" _
  for _ in $(seq 100); do
    port=$(sed -n 's/^Listening on 127\.0\.0\.1:\([0-9]*\)$/\1/p' "$1" | head -1)
    [[ -z $port ]] || break
    kill -0 "$anvil_pid" 2>/dev/null || break
    sleep 0.1
  done
  [[ -n $port ]] || { cat "$1" >&2; die "could not start anvil on loopback"; }
  url=http://127.0.0.1:$port
}

rpc() {
  curl -sf -H 'content-type: application/json' "$url" \
    -d "$(jq -cn --arg m "$1" --argjson p "$2" '{jsonrpc:"2.0",id:1,method:$m,params:$p}')"
}

# The outcome of the eth_call response on stdin: `return <data>`, `revert <data>`, or `error <message>`.
call_outcome() {
  jq -r '
    if has("result") then "return " + .result
    elif (.error.message // "" | test("revert")) then "revert " + ((.error.data // "0x") | if type == "string" then . else "0x" end)
    else "error " + (.error.message // "unknown") end'
}
