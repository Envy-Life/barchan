// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Viewer {
    function f() public view virtual returns (uint256) {
        return 100;
    }
}

contract Writer {
    uint256 n;

    function f() public virtual returns (uint256) {
        n += 1;
        return n;
    }
}

contract Left is Viewer {
    function f() public view virtual override returns (uint256) {
        return super.f();
    }
}

contract C is Viewer, Writer, Left {
    function f() public view override(Viewer, Writer, Left) returns (uint256) {
        return super.f();
    }
}
