// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Log {
    event Built(uint256 id);
}

contract Base1 is Log {
    constructor(uint256 id) {
        emit Built(id);
    }
}

contract Base2 is Log {
    constructor(uint256 id) {
        emit Built(id);
    }
}

contract C is Base1, Base2 {
    constructor() Base2(2) Base1(1) {
        emit Built(3);
    }
}
