// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {ArtifactHarness} from "./ArtifactHarness.sol";

/// @notice Verifies barchan published artifacts (creation.hex, runtime.hex, abi.json)
///         of a contract that returns `x + step` and reverts where that does not fit in a `uint8`.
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
        assertValidCalls(deployed, artifacts.selector, step);
    }

    function test_overflowCallsRevertWithEmptyData() public view {
        assertOverflowReverts(deployed, artifacts.selector, step);
    }
}
