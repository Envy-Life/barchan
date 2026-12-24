// SPDX-License-Identifier: Apache-2.0
// Two recipients without a receiver callback.
pragma solidity 0.8.30;

/// Answers every unknown call with the bytes it was given, without any encoding around them.
contract RawAnswer {
    bytes private answer;

    function set(bytes calldata answer_) external {
        answer = answer_;
    }

    fallback(bytes calldata) external returns (bytes memory) {
        return answer;
    }
}

/// Has code and no function.
contract NoCallback { }
