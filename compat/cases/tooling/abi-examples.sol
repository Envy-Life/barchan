// SPDX-License-Identifier: Apache-2.0
// The contracts of the ABI specification's worked examples. The functions that return nothing there return their
// arguments here, so that a case can see what was decoded.
pragma solidity 0.8.30;

contract Foo {
    function baz(uint32 x, bool y) external pure returns (bool r) {
        r = x > 32 || y;
    }

    function bar(bytes3[2] memory x) external pure returns (bytes3[2] memory) {
        return x;
    }

    function sam(bytes memory a, bool b, uint256[] memory c)
        external
        pure
        returns (bytes memory, bool, uint256[] memory)
    {
        return (a, b, c);
    }

    function f(uint256 a, uint32[] memory b, bytes10 c, bytes memory d)
        external
        pure
        returns (uint256, uint32[] memory, bytes10, bytes memory)
    {
        return (a, b, c, d);
    }

    function g(uint256[][] memory a, string[] memory b) external pure returns (uint256[][] memory, string[] memory) {
        return (a, b);
    }
}

contract TestToken {
    error InsufficientBalance(uint256 available, uint256 required);

    function transfer(address, uint256 amount) external pure returns (bool) {
        if (amount > 0) revert InsufficientBalance(0, amount);
        return true;
    }
}
