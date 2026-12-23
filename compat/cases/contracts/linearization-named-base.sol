// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Root {
    event At(uint256 level);

    function run() internal virtual {
        emit At(0);
    }
}

abstract contract Left is Root {
    function run() internal virtual override {
        emit At(1);
        super.run();
    }
}

abstract contract Right is Root {
    function run() internal virtual override {
        emit At(2);
        super.run();
    }
}

contract C is Left, Right {
    function run() internal override(Left, Right) {
        emit At(3);
    }

    function virtualCall() external {
        run();
    }

    function superCall() external {
        super.run();
    }

    function leftCall() external {
        Left.run();
    }

    function rightCall() external {
        Right.run();
    }
}
