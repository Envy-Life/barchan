// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {ArtifactHarness} from "../test/ArtifactHarness.sol";

/// @notice Broadcasts deployment of `creation.hex` to a live loopback Anvil node and checks
///         deployed runtime bytes, valid calls, and reverts using the selector from `abi.json`.
contract DeployAndVerify is ArtifactHarness {
    function run() external returns (address deployed, bytes4 selector) {
        ContractArtifacts memory artifacts = loadArtifacts();
        uint256 step = expectedStep();

        vm.startBroadcast();
        deployed = deployCreationCode(artifacts.creationCode);
        vm.stopBroadcast();

        verifyContractBehavior(deployed, artifacts, step);
        selector = artifacts.selector;
    }
}
