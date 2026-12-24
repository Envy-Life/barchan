// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface IGate {
    function limit() external pure returns (uint256);
    function total() external view returns (uint256);
    function enter(uint256 amount) external returns (uint256);
}

interface Vm {
    function envAddress(string calldata name) external view returns (address);
}

contract GateTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IGate gate;

    function setUp() public {
        gate = IGate(vm.envAddress("BARCHAN_ADDRESS"));
        require(address(gate).code.length > 0, "no deployment at BARCHAN_ADDRESS");
    }

    function testCountsWhatPasses() public {
        uint256 limit = gate.limit();
        require(gate.enter(10) == limit - 10 && gate.enter(20) == limit - 30, "each entry uses up the limit");
        require(gate.total() == 30, "the total is stored");
    }

    function testStopsAtTheLimit() public {
        require(gate.enter(gate.limit()) == 0, "the limit itself may pass");
        (bool ok,) = address(gate).call(abi.encodeCall(gate.enter, (1)));
        require(!ok && gate.total() == gate.limit(), "one more may not, and changes nothing");
    }
}
