// SPDX-License-Identifier: Apache-2.0
// The RFC 0032 measuring harness: a hand-written contract that makes one call twice in one transaction and
// reports what each cost. The first call finds every account and slot cold; the repeat finds them warm. The
// same bytes measure both sides of a comparison, so the harness's own overhead cancels. It holds no state and
// emits no log. Build with the pinned solc 0.8.30.
pragma solidity 0.8.30;

contract AccessHarness {
    /// Makes `data` to `target` twice. Each `gas` covers the CALL with its account access and the few stack
    /// operations around it, before any refund. Each `word` is the call's return data.
    function twice(address target, bytes calldata data)
        external
        returns (uint256 firstGas, uint256 firstWord, uint256 repeatGas, uint256 repeatWord)
    {
        bytes memory input = data;
        (firstGas, firstWord) = _call(target, input);
        (repeatGas, repeatWord) = _call(target, input);
    }

    /// Makes `data` to `target` once: how a test gives the harness its allowances.
    function relay(address target, bytes calldata data) external {
        _call(target, data);
    }

    /// The call must succeed and return exactly one word, which lands in scratch memory.
    function _call(address target, bytes memory input) private returns (uint256 used, uint256 word) {
        assembly ("memory-safe") {
            let start := gas()
            let ok := call(gas(), target, 0, add(input, 32), mload(input), 0, 32)
            used := sub(start, gas())
            if iszero(and(ok, eq(returndatasize(), 32))) { revert(0, 0) }
            word := mload(0)
        }
    }
}
