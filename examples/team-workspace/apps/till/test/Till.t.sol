// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface ITill {
    function limit() external pure returns (uint256);
    function change(uint256 first, uint256 second) external pure returns (uint256);
}

interface Vm {
    function envAddress(string calldata name) external view returns (address);
}

contract TillTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ITill till;

    function setUp() public {
        till = ITill(vm.envAddress("BARCHAN_ADDRESS"));
        require(address(till).code.length > 0, "no deployment at BARCHAN_ADDRESS");
    }

    function testAddsUpTheChange() public view {
        require(till.change(10, 20) == 2 * till.limit() - 30, "each item leaves its own change");
    }

    function testLimitsEachItem() public view {
        uint256 limit = till.limit();
        require(till.change(limit, limit) == 0, "both items may reach the limit");
        (bool ok,) = address(till).staticcall(abi.encodeCall(till.change, (0, limit + 1)));
        require(!ok, "neither may pass it");
    }
}
