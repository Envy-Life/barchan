// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// @notice Minimal Foundry cheatcode surface used by this example (no forge-std dependency).
interface Vm {
    function envString(string calldata name) external view returns (string memory value);
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256 value);
    function readFile(string calldata path) external view returns (string memory data);
    function parseBytes(string calldata stringifiedValue) external pure returns (bytes memory parsedValue);
    function keyExistsJson(string calldata json, string calldata key) external pure returns (bool);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function startBroadcast() external;
    function startBroadcast(uint256 privateKey) external;
    function stopBroadcast() external;
}

/// @notice Shared loader and verifier for barchan artifacts (`creation.hex`, `runtime.hex`, `abi.json`).
/// @dev Contains no Solidity re-implementation of the contract under test; every deployment and call uses
///      the published creation bytes, runtime bytes, and ABI JSON directly.
abstract contract ArtifactHarness {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    struct ContractArtifacts {
        bytes creationCode;
        bytes runtimeCode;
        string functionName;
        string inputType;
        string outputType;
        string signature;
        bytes4 selector;
    }

    function loadArtifacts() internal view returns (ContractArtifacts memory artifacts) {
        string memory artifactDir = trimAsciiWhitespace(vm.envString("BARCHAN_ARTIFACT_DIR"));
        require(bytes(artifactDir).length > 0, "BARCHAN_ARTIFACT_DIR must be set");

        artifacts.creationCode = readHexArtifact(string.concat(artifactDir, "/creation.hex"));
        artifacts.runtimeCode = readHexArtifact(string.concat(artifactDir, "/runtime.hex"));
        require(artifacts.creationCode.length > 0, "creation.hex is empty");
        require(artifacts.runtimeCode.length > 0, "runtime.hex is empty");

        string memory abiJson = vm.readFile(string.concat(artifactDir, "/abi.json"));
        require(vm.keyExistsJson(abiJson, "$[0]"), "abi.json must contain at least one entry");
        string memory entryType = vm.parseJsonString(abiJson, "$[0].type");
        require(keccak256(bytes(entryType)) == keccak256("function"), "abi.json[0].type must be function");

        artifacts.functionName = vm.parseJsonString(abiJson, "$[0].name");
        require(bytes(artifacts.functionName).length > 0, "abi.json[0].name must be non-empty");

        require(
            vm.keyExistsJson(abiJson, "$[0].inputs[0]") && !vm.keyExistsJson(abiJson, "$[0].inputs[1]"),
            "abi.json[0].inputs must have length 1"
        );
        require(
            vm.keyExistsJson(abiJson, "$[0].outputs[0]") && !vm.keyExistsJson(abiJson, "$[0].outputs[1]"),
            "abi.json[0].outputs must have length 1"
        );

        artifacts.inputType = vm.parseJsonString(abiJson, "$[0].inputs[0].type");
        artifacts.outputType = vm.parseJsonString(abiJson, "$[0].outputs[0].type");

        require(keccak256(bytes(artifacts.inputType)) == keccak256("uint8"), "expected uint8 input in abi.json");
        require(keccak256(bytes(artifacts.outputType)) == keccak256("uint8"), "expected uint8 output in abi.json");

        artifacts.signature = string.concat(artifacts.functionName, "(", artifacts.inputType, ")");
        artifacts.selector = bytes4(keccak256(bytes(artifacts.signature)));
    }

    function expectedStep() internal view returns (uint256 step) {
        step = vm.envOr("EXPECTED_STEP", uint256(1));
        require(step >= 1 && step <= 214, "EXPECTED_STEP must be 1 to 214");
    }

    function deployCreationCode(bytes memory creationCode) internal returns (address deployed) {
        assembly ("memory-safe") {
            deployed := create(0, add(creationCode, 0x20), mload(creationCode))
        }
        require(deployed != address(0), "creation bytecode deployment failed");
    }

    function assertRuntimeMatches(address deployed, bytes memory expectedRuntime) internal view {
        bytes memory actualRuntime = deployed.code;
        require(
            actualRuntime.length == expectedRuntime.length,
            "deployed runtime length differs from published runtime.hex"
        );
        require(
            keccak256(actualRuntime) == keccak256(expectedRuntime),
            "deployed runtime bytes differ from published runtime.hex"
        );
    }

    function assertCallReturnsUint8(address target, bytes4 selector, uint8 arg, uint8 expected) internal view {
        (bool ok, bytes memory ret) = target.staticcall(abi.encodeWithSelector(selector, arg));
        require(ok, "expected ABI call to succeed");
        require(ret.length == 32, "expected 32-byte ABI-encoded uint8 return");
        uint8 actual = abi.decode(ret, (uint8));
        require(actual == expected, "ABI call returned unexpected uint8 value");
    }

    function assertCallRevertsEmpty(address target, bytes4 selector, uint8 arg) internal view {
        (bool ok, bytes memory ret) = target.staticcall(abi.encodeWithSelector(selector, arg));
        require(!ok, "expected ABI call to revert");
        require(ret.length == 0, "expected empty revert data");
    }

    function verifyContractBehavior(address deployed, ContractArtifacts memory artifacts, uint256 step) internal view {
        assertRuntimeMatches(deployed, artifacts.runtimeCode);
        assertValidCalls(deployed, artifacts.selector, step);
        assertOverflowReverts(deployed, artifacts.selector, step);
    }

    /// 41, and the largest input whose sum fits in a `uint8`.
    function assertValidCalls(address deployed, bytes4 selector, uint256 step) internal view {
        assertCallReturnsUint8(deployed, selector, 41, uint8(41 + step));
        assertCallReturnsUint8(deployed, selector, uint8(255 - step), 255);
    }

    /// The first input whose sum does not fit, and the largest input.
    function assertOverflowReverts(address deployed, bytes4 selector, uint256 step) internal view {
        assertCallRevertsEmpty(deployed, selector, uint8(256 - step));
        assertCallRevertsEmpty(deployed, selector, 255);
    }

    function readHexArtifact(string memory path) internal view returns (bytes memory) {
        string memory trimmed = trimAsciiWhitespace(vm.readFile(path));
        return vm.parseBytes(trimmed);
    }

    function trimAsciiWhitespace(string memory raw) internal pure returns (string memory) {
        bytes memory data = bytes(raw);
        uint256 start = 0;
        uint256 end = data.length;

        while (start < end && isAsciiWhitespace(data[start])) {
            start++;
        }
        while (end > start && isAsciiWhitespace(data[end - 1])) {
            end--;
        }

        bytes memory out = new bytes(end - start);
        for (uint256 i = 0; i < out.length; i++) {
            out[i] = data[start + i];
        }
        return string(out);
    }

    function isAsciiWhitespace(bytes1 b) private pure returns (bool) {
        return b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d;
    }
}
