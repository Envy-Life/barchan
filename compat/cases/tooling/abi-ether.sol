// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract PayableFunction {
    function pay() external payable {}
}

contract PayableConstructor {
    constructor() payable {}
}

contract Receiver {
    receive() external payable {}
}

contract Fallback {
    fallback() external {}
}

contract PayableFallback {
    fallback(bytes calldata input) external payable returns (bytes memory) {
        return input;
    }
}
