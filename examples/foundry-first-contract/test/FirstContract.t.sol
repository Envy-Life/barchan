// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {ArtifactHarness} from "./ArtifactHarness.sol";

/// @notice Verifies rattle-evm published artifacts (creation.hex, runtime.hex, abi.json)
///         for both step=1 (`x + 1`, `x < 255`) and step=2 (`x + 2`, `x < 254`).
contract FirstContractTest is ArtifactHarness {
    ContractArtifacts internal artifacts;
    address internal deployed;
    uint256 internal step;

    function setUp() public {
        artifacts = loadArtifacts();
        step = expectedStep();
        deployed = deployCreationCode(artifacts.creationCode);
    }

    function test_deployedRuntimeMatchesPublishedArtifact() public view {
        assertRuntimeMatches(deployed, artifacts.runtimeCode);
    }

    function test_validCallsReturnExpectedResult() public view {
        if (step == 1) {
            assertCallReturnsUint8(deployed, artifacts.selector, 41, 42);
            assertCallReturnsUint8(deployed, artifacts.selector, 254, 255);
        } else {
            assertCallReturnsUint8(deployed, artifacts.selector, 41, 43);
            assertCallReturnsUint8(deployed, artifacts.selector, 253, 255);
        }
    }

    function test_overflowCallsRevertWithEmptyData() public view {
        if (step == 1) {
            assertCallRevertsEmpty(deployed, artifacts.selector, 255);
        } else {
            assertCallRevertsEmpty(deployed, artifacts.selector, 254);
            assertCallRevertsEmpty(deployed, artifacts.selector, 255);
        }
    }
}
