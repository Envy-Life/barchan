// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Orders {
    struct Item {
        address token;
        uint256 amount;
    }

    struct Order {
        uint256 id;
        Item[] items;
        Item[2] fees;
    }

    function place(Order calldata order, uint256[3][] calldata limits) external pure returns (Item memory first) {
        limits;
        return order.items[0];
    }
}
