// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface Token {
    function transfer(address to, uint256 value) external;
}

contract C {
    function standard() external pure returns (bytes memory) {
        return abi.encode(uint256(1), "ab");
    }

    function packed() external pure returns (bytes memory) {
        return abi.encodePacked(uint8(1), uint16(2), "ab");
    }

    function calls(address to) external pure returns (bytes memory, bool, bool) {
        bytes memory x = abi.encodeWithSelector(0xa9059cbb, to, 5);
        bytes memory y = abi.encodeWithSignature("transfer(address,uint256)", to, 5);
        bytes memory z = abi.encodeCall(Token.transfer, (to, 5));
        return (x, keccak256(x) == keccak256(y), keccak256(y) == keccak256(z));
    }
}
