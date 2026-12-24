// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface Vm {
    function envString(string calldata name) external view returns (string memory value);
    function readFile(string calldata path) external view returns (string memory data);
    function parseBytes(string calldata stringifiedValue) external pure returns (bytes memory parsedValue);
    function trim(string calldata input) external pure returns (string memory output);
}

interface IVault {
    function withdraw(uint256 amount, uint256 fee) external returns (uint256);
}

interface IRouter {
    function collect(address vault, uint256 amount, uint256 base, uint256 tip) external returns (uint256);
}

/// @notice A Solidity caller of the Barchan vault.
contract Desk {
    function settle(IVault vault, uint256 amount, uint256 fee) external returns (uint256) {
        uint256 doubled = fee * 2;
        return vault.withdraw(amount, doubled);
    }
}

/// @notice Tests that fail on purpose, so that `barchan debug` has something to explain. Each asks for a fee
///         above the amount, which `Fees.net` in vault/fees.barchan rejects.
contract NestedDebugTest {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    IVault internal vault;
    IRouter internal router;
    Desk internal desk;

    function setUp() public {
        vault = IVault(deploy("VAULT_ARTIFACT"));
        router = IRouter(deploy("ROUTER_ARTIFACT"));
        desk = new Desk();
    }

    function test_throughSolidity() public {
        desk.settle(vault, 7, 4);
    }

    function test_throughBarchan() public {
        router.collect(address(vault), 7, 5, 3);
    }

    /// @dev A caught failure: the assertion fails here, because of the vault.
    function test_caught() public {
        (bool ok,) = address(vault).call(abi.encodeCall(IVault.withdraw, (7, 8)));
        require(ok, "withdraw failed");
    }

    function deploy(string memory variable) internal returns (address deployed) {
        bytes memory code = vm.parseBytes(vm.trim(vm.readFile(string.concat(vm.envString(variable), "/creation.hex"))));
        assembly ("memory-safe") {
            deployed := create(0, add(code, 0x20), mload(code))
        }
        require(deployed != address(0), "deployment failed");
    }
}
