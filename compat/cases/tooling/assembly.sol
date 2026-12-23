// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Plain {
    function one() external pure returns (uint256) {
        return 1;
    }
}

interface IPlain {
    function one() external view returns (uint256);
}

abstract contract Unfinished {
    function one() external view virtual returns (uint256);
}
