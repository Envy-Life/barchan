// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Store {
    uint256 value = 5;

    event Noted();

    function get() external view returns (uint256) {
        return value;
    }

    function put(uint256 v) external {
        value = v;
    }

    function note() external {
        emit Noted();
    }
}

contract Middle {
    function peek(Store store) external view returns (uint256) {
        return store.get();
    }

    /// Whether `store` accepts a write and a log. Nothing here says that a caller may be static.
    function poke(Store store) external returns (bool put, bool note) {
        (put, ) = address(store).call{gas: 50000}(abi.encodeCall(Store.put, (9)));
        (note, ) = address(store).call{gas: 50000}(abi.encodeCall(Store.note, ()));
    }
}

interface IViewed {
    function peek(Store store) external view returns (uint256);
    function poke(Store store) external view returns (bool, bool);
}

contract Viewer {
    function look(IViewed middle, Store store) external view returns (uint256 value, bool put, bool note) {
        value = middle.peek(store);
        (put, note) = middle.poke(store);
    }
}
