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
    bool withReason;

    constructor(bool reason) {
        withReason = reason;
    }

    function transfer(address, uint256) external view returns (bool) {
        if (withReason) {
            revert("peer says no");
        }
        revert();
    }
}

contract Good {
    function transfer(address, uint256) external pure returns (bool) {
        return true;
    }
}
