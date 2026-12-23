// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Every way into a contract, each with a log that says which code ran: 1 the constructor, 2 pay, 3 plain, 4 receive and
/// 5 fallback. `value` is the wei received and `size` the length of the calldata.
contract Entry {
    event Ran(uint256 indexed entry, uint256 value, uint256 size);

    constructor() payable {
        emit Ran(1, msg.value, 0);
    }

    function pay(uint256 x) external payable returns (uint256) {
        emit Ran(2, msg.value, msg.data.length);
        return x;
    }

    function plain(uint8 x) external returns (uint8) {
        emit Ran(3, 0, msg.data.length);
        return x;
    }

    receive() external payable {
        emit Ran(4, msg.value, 0);
    }

    fallback() external payable {
        emit Ran(5, msg.value, msg.data.length);
    }
}

/// Neither its constructor nor its function accepts Ether, and it has nothing for another call.
contract Closed {
    function answer() external pure returns (uint256) {
        return 42;
    }
}

/// Returns the calldata that selects no function.
contract Echo {
    function twice(uint256 x) external pure returns (uint256) {
        return 2 * x;
    }

    fallback(bytes calldata input) external returns (bytes memory) {
        return input;
    }
}
