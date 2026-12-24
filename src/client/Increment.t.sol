// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

/// What a client of the contract calls. Keep it in step with the functions you export.
interface IContract {
    function increment(uint8 x) external view returns (uint8);
}

interface Vm {
    function envOr(string calldata name, address otherwise) external view returns (address);
}

/// The behavior that clients rely on, written without looking at the implementation.
contract IncrementTest {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IContract private target;

    /// `barchan client-test` deploys the build of your current sources to a local Anvil node and passes its address.
    function setUp() public {
        address deployed = vm.envOr("BARCHAN_ADDRESS", address(0));
        require(deployed.code.length > 0, "run these tests with `barchan client-test`");
        target = IContract(deployed);
    }

    function test_returns_the_increment() public view {
        expectReturn(0, 1);
        expectReturn(41, 42);
        expectReturn(254, 255);
    }

    function test_reverts_when_the_result_does_not_fit() public view {
        expectRevert(255);
    }

    function expectReturn(uint8 x, uint8 expected) private view {
        require(target.increment(x) == expected, string.concat("wrong result for increment(", decimal(x), ")"));
    }

    function expectRevert(uint8 x) private view {
        try target.increment(x) returns (uint8) {
            revert(string.concat("increment(", decimal(x), ") should revert"));
        } catch {}
    }

    function decimal(uint256 n) private pure returns (string memory text) {
        text = "";
        do {
            text = string.concat(string(abi.encodePacked(bytes1(uint8(48 + n % 10)))), text);
            n /= 10;
        } while (n > 0);
    }
}
