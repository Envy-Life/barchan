// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Shelf {
    uint256 kept;

    /// Fails for 13, after it has stored it.
    function put(uint256 v) external {
        kept = v;
        require(v != 13);
    }

    function keep(uint256 v) external {
        kept = v;
    }
}

contract Catcher {
    uint256 tries;

    function attempt(Shelf shelf, uint256 v) external returns (bool) {
        tries += 1;
        try shelf.put(v) {
            return true;
        } catch {
            return false;
        }
    }
}

/// Behaves as if the failed call had kept its write.
contract LeakyCatcher {
    uint256 tries;

    function attempt(Shelf shelf, uint256 v) external returns (bool) {
        tries += 1;
        try shelf.put(v) {
            return true;
        } catch {
            shelf.keep(v);
            return false;
        }
    }
}
