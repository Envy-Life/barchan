// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

interface IIncrement {
    function increment(uint8 x) external view returns (uint8);
}

/// What clients of the contract rely on. Both sides of the comparison run this file unchanged except for `ADDED`.
abstract contract Assertions {
    uint256 internal constant ADDED = 1;

    /// The contract under test.
    function deployed() internal virtual returns (address);

    function test_largest_accepted_input() public {
        (bool ok, uint256 result) = call(255 - ADDED);
        require(ok && result == 255, "the largest accepted input should return 255");
    }

    function test_first_rejected_input() public {
        (bool ok,) = call(256 - ADDED);
        require(!ok, "the first input whose result does not fit should revert");
    }

    function test_every_input() public {
        address target = deployed();
        for (uint256 x = 0; x < 256; x++) {
            (bool ok, uint256 result) = call(target, x);
            if (x + ADDED < 256) {
                require(ok, string.concat("reverted for x = ", decimal(x)));
                require(result == x + ADDED, string.concat("wrong result for x = ", decimal(x)));
            } else {
                require(!ok, string.concat("should revert for x = ", decimal(x)));
            }
        }
    }

    function call(uint256 x) private returns (bool, uint256) {
        return call(deployed(), x);
    }

    function call(address target, uint256 x) private view returns (bool ok, uint256 result) {
        require(target.code.length > 0, "nothing is deployed");
        try IIncrement(target).increment(uint8(x)) returns (uint8 r) {
            return (true, r);
        } catch {
            return (false, 0);
        }
    }

    function decimal(uint256 n) private pure returns (string memory text) {
        do {
            text = string.concat(string(abi.encodePacked(bytes1(uint8(48 + n % 10)))), text);
            n /= 10;
        } while (n > 0);
    }
}
