// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// @title A till
/// @author The conformance suite
/// @notice Counts coins
/// @dev Holds no ether
/// @custom:audit none
contract Till {
    /// @notice Some coins arrived
    /// @dev Emitted once per call
    /// @param amount how many
    event Added(uint256 amount);

    /// @notice There are too few coins
    error Short(uint256 missing);

    /// @dev Starts at zero
    /// @return the current count
    uint256 public coins;

    /// @notice Adds `amount` coins
    /// @dev Reverts on overflow
    /// @param amount coins to add
    /// @return total coins afterwards
    function add(uint256 amount) external virtual returns (uint256 total) {
        coins += amount;
        emit Added(amount);
        return coins;
    }

    /// Removes one coin
    function take() external virtual returns (uint256) {
        if (coins == 0) revert Short(1);
        return --coins;
    }
}

contract Safe is Till {
    function add(uint256 amount) external override returns (uint256 total) {
        coins += amount;
        return coins;
    }

    /// @notice Removes two coins
    function take() external override returns (uint256) {
        coins -= 2;
        return coins;
    }
}
