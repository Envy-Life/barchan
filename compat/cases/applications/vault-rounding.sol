// SPDX-License-Identifier: Apache-2.0
// The share arithmetic of vault.sol, over totals that the caller gives instead of an asset it holds.
pragma solidity 0.8.30;

contract VaultRounding {
    function toShares(uint256 assets, uint256 supply, uint256 total) external pure returns (uint256) {
        return supply == 0 ? assets : assets * supply / total;
    }

    function toAssets(uint256 shares, uint256 supply, uint256 total) external pure returns (uint256) {
        return supply == 0 ? shares : shares * total / supply;
    }

    function costOfShares(uint256 shares, uint256 supply, uint256 total) external pure returns (uint256) {
        return supply == 0 ? shares : _divideUp(shares * total, supply);
    }

    function sharesForAssets(uint256 assets, uint256 supply, uint256 total) external pure returns (uint256) {
        return supply == 0 ? assets : _divideUp(assets * supply, total);
    }

    function _divideUp(uint256 a, uint256 b) private pure returns (uint256) {
        return a == 0 ? 0 : (a - 1) / b + 1;
    }
}
