// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function () external returns (uint256) saved;

    function ten() external pure returns (uint256) {
        return 10;
    }

    function parts() external view returns (bool, bytes4, bool) {
        function () external returns (uint256) f = this.ten;
        bool packed = abi.decode(abi.encode(f), (bytes32)) == bytes32(abi.encodePacked(address(this), this.ten.selector));
        return (f.address == address(this), f.selector, packed);
    }

    function save() external {
        saved = this.ten;
    }

    function run() external returns (uint256) {
        return saved();
    }
}
