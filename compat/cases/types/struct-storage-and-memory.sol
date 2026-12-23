// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

struct Funder {
    address addr;
    uint256 amount;
}

contract C {
    struct Campaign {
        uint256 goal;
        uint256 numFunders;
        uint256 amount;
        mapping(uint256 => Funder) funders;
    }

    uint256 numCampaigns;
    mapping(uint256 => Campaign) campaigns;

    function open(uint256 goal) external returns (uint256 id) {
        id = numCampaigns++;
        Campaign storage c = campaigns[id];
        c.goal = goal;
    }

    function contribute(uint256 id) external payable {
        Campaign storage c = campaigns[id];
        c.funders[c.numFunders++] = Funder({addr: msg.sender, amount: msg.value});
        c.amount += msg.value;
    }

    function totals(uint256 id) external view returns (uint256, uint256, uint256) {
        Campaign storage c = campaigns[id];
        return (c.goal, c.numFunders, c.amount);
    }

    function funder(uint256 id, uint256 i) external view returns (Funder memory) {
        return campaigns[id].funders[i];
    }
}
