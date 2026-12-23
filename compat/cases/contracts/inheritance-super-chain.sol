// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Root {
    event At(uint256 level);

    function run() public virtual {
        emit At(0);
    }
}

contract Base1 is Root {
    function run() public virtual override {
        emit At(1);
        super.run();
    }
}

contract Base2 is Root {
    function run() public virtual override {
        emit At(2);
        super.run();
    }
}

contract Final is Base1, Base2 {
    function run() public override(Base1, Base2) {
        emit At(4);
        super.run();
    }
}
