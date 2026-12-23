// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function primes(uint16 limit) external pure returns (uint256, uint256) {
        bool[200] memory composite;
        uint256 count;
        uint256 last;
        for (uint256 i = 2; i < limit; i++) {
            if (composite[i]) continue;
            count++;
            last = i;
            for (uint256 j = i * i; j < limit; j += i) composite[j] = true;
        }
        return (count, last);
    }
}
