// SPDX-License-Identifier: Apache-2.0
// Burning, which neither collectible.sol nor multi-asset.sol has. Anyone may mint, and a holder may burn what it has.
pragma solidity 0.8.30;

contract BurnableCollectible {
    event Transfer(address indexed from, address indexed to, uint256 indexed tokenId);
    event Approval(address indexed owner, address indexed approved, uint256 indexed tokenId);

    mapping(uint256 => address) private owners;
    mapping(address => uint256) public balanceOf;
    mapping(uint256 => address) private approvals;

    function ownerOf(uint256 id) public view returns (address owner) {
        owner = owners[id];
        require(owner != address(0));
    }

    function getApproved(uint256 id) external view returns (address) {
        ownerOf(id);
        return approvals[id];
    }

    function approve(address to, uint256 id) external {
        require(msg.sender == ownerOf(id));
        approvals[id] = to;
        emit Approval(msg.sender, to, id);
    }

    function mint(address to, uint256 id) external {
        require(owners[id] == address(0));
        owners[id] = to;
        balanceOf[to] += 1;
        emit Transfer(address(0), to, id);
    }

    function burn(uint256 id) external {
        require(msg.sender == ownerOf(id));
        delete approvals[id];
        delete owners[id];
        balanceOf[msg.sender] -= 1;
        emit Transfer(msg.sender, address(0), id);
    }
}

contract BurnableAssets {
    event TransferSingle(
        address indexed operator, address indexed from, address indexed to, uint256 id, uint256 value
    );

    error InsufficientBalance(uint256 id, uint256 available, uint256 required);

    mapping(uint256 => mapping(address => uint256)) private balances;

    function balanceOf(address account, uint256 id) external view returns (uint256) {
        return balances[id][account];
    }

    function mint(address to, uint256 id, uint256 value) external {
        balances[id][to] += value;
        emit TransferSingle(msg.sender, address(0), to, id, value);
    }

    function burn(uint256 id, uint256 value) external {
        uint256 available = balances[id][msg.sender];
        if (available < value) revert InsufficientBalance(id, available, value);
        balances[id][msg.sender] = available - value;
        emit TransferSingle(msg.sender, msg.sender, address(0), id, value);
    }
}
