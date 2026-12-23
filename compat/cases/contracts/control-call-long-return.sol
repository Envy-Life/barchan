// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface IToken {
    function transfer(address to, uint256 value) external returns (bool);
}

contract C {
    uint256 paid;

    event Paid(uint256 value);

    function pay(address token, address to, uint256 value) external returns (bool) {
        paid = value;
        bool ok = IToken(token).transfer(to, value);
        require(ok);
        emit Paid(value);
        return ok;
    }
}

contract Peer {
    bytes answer;

    constructor(bytes memory data) {
        answer = data;
    }

    fallback(bytes calldata) external returns (bytes memory) {
        return answer;
    }
}
