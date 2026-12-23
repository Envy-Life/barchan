// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Its constructor stores, logs and takes Ether, and fails for 13 after doing all of it.
contract Child {
    uint256 number;
    address maker;

    event Born(address indexed by, uint256 number, uint256 value);

    error Unlucky(uint256 number);

    constructor(uint256 number_) payable {
        number = number_;
        maker = msg.sender;
        emit Born(msg.sender, number_, msg.value);
        if (number_ == 13) revert Unlucky(number_);
    }

    function about() external view returns (uint256, address, uint256) {
        return (number, maker, address(this).balance);
    }
}

contract Maker {
    uint256 made;

    function create(uint256 number) external payable returns (Child child) {
        child = new Child{value: msg.value}(number);
        made += 1;
    }

    function create2(bytes32 salt, uint256 number) external payable returns (Child child) {
        child = new Child{salt: salt, value: msg.value}(number);
        made += 1;
    }

    /// Goes on if the constructor fails, and returns its revert data.
    function attempt(uint256 number) external payable returns (bytes memory) {
        made += 100;
        try new Child{value: msg.value}(number) returns (Child) {
            return "";
        } catch (bytes memory why) {
            return why;
        }
    }
}
