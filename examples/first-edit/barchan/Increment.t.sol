// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

import {Assertions} from "./Assertions.sol";

interface Vm {
    function envAddress(string calldata name) external view returns (address);
}

/// Runs the assertions against the deployment that `barchan client-test` made from the current build.
contract IncrementTest is Assertions {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function deployed() internal view override returns (address) {
        return vm.envAddress("BARCHAN_ADDRESS");
    }
}
