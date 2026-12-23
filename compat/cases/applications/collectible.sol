// SPDX-License-Identifier: Apache-2.0
// Reference ERC-721 (EIP-721, EIP-165) with owner-only minting, and the receivers its safe transfers meet.
// The recipient's callback runs after the transfer is recorded. Every rule is a `require` without a message.
pragma solidity 0.8.30;

interface ICollectibleReceiver {
    function onERC721Received(address operator, address from, uint256 id, bytes calldata data)
        external
        returns (bytes4);
}

contract Collectible {
    event Transfer(address indexed from, address indexed to, uint256 indexed tokenId);
    event Approval(address indexed owner, address indexed approved, uint256 indexed tokenId);
    event ApprovalForAll(address indexed owner, address indexed operator, bool approved);

    address private immutable issuer = msg.sender;
    mapping(uint256 => address) private owners;
    mapping(address => uint256) private counts;
    mapping(uint256 => address) private approvals;
    mapping(address => mapping(address => bool)) public isApprovedForAll;

    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0x01ffc9a7 || id == 0x80ac58cd;
    }

    function balanceOf(address owner) external view returns (uint256) {
        require(owner != address(0));
        return counts[owner];
    }

    function ownerOf(uint256 id) public view returns (address owner) {
        owner = owners[id];
        require(owner != address(0));
    }

    function getApproved(uint256 id) external view returns (address) {
        ownerOf(id);
        return approvals[id];
    }

    function mint(address to, uint256 id) external {
        require(msg.sender == issuer && to != address(0) && owners[id] == address(0));
        owners[id] = to;
        counts[to] += 1;
        emit Transfer(address(0), to, id);
    }

    function approve(address to, uint256 id) external {
        address owner = ownerOf(id);
        require(msg.sender == owner || isApprovedForAll[owner][msg.sender]);
        approvals[id] = to;
        emit Approval(owner, to, id);
    }

    function setApprovalForAll(address operator, bool approved) external {
        isApprovedForAll[msg.sender][operator] = approved;
        emit ApprovalForAll(msg.sender, operator, approved);
    }

    function transferFrom(address from, address to, uint256 id) public {
        require(ownerOf(id) == from && to != address(0));
        require(msg.sender == from || msg.sender == approvals[id] || isApprovedForAll[from][msg.sender]);
        delete approvals[id];
        owners[id] = to;
        counts[from] -= 1;
        counts[to] += 1;
        emit Transfer(from, to, id);
    }

    function safeTransferFrom(address from, address to, uint256 id) external {
        safeTransferFrom(from, to, id, "");
    }

    function safeTransferFrom(address from, address to, uint256 id, bytes memory data) public {
        transferFrom(from, to, id);
        if (to.code.length != 0) {
            bytes4 answer = ICollectibleReceiver(to).onERC721Received(msg.sender, from, id, data);
            require(answer == ICollectibleReceiver.onERC721Received.selector);
        }
    }
}

/// Accepts every token and records what the callback was told.
contract CollectibleReceiver {
    event Received(address token, address operator, address from, uint256 id, bytes data);

    function onERC721Received(address operator, address from, uint256 id, bytes calldata data)
        external
        returns (bytes4)
    {
        emit Received(msg.sender, operator, from, id, data);
        return 0x150b7a02;
    }
}

/// Returns a word that is not the acceptance value, after logging.
contract CollectibleRefuser {
    event Refused(uint256 id);

    function onERC721Received(address, address, uint256 id, bytes calldata) external returns (bytes4) {
        emit Refused(id);
        return 0xdeadbeef;
    }
}

/// Reverts with a reason, which the token must hand on.
contract CollectibleReverter {
    function onERC721Received(address, address, uint256, bytes calldata) external pure returns (bytes4) {
        revert("closed");
    }
}
