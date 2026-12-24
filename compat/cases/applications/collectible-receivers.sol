// SPDX-License-Identifier: Apache-2.0
// More receivers for the token of collectible.sol. Both call the token back before they answer.
pragma solidity 0.8.30;

interface ICollectible {
    function balanceOf(address owner) external view returns (uint256);
    function ownerOf(uint256 id) external view returns (address);
    function getApproved(uint256 id) external view returns (address);
    function safeTransferFrom(address from, address to, uint256 id, bytes calldata data) external;
}

/// Logs what the token says during the callback.
contract CollectibleObserver {
    event Saw(address owner, address approved, uint256 mine, uint256 theirs);

    function onERC721Received(address, address from, uint256 id, bytes calldata) external returns (bytes4) {
        ICollectible token = ICollectible(msg.sender);
        emit Saw(token.ownerOf(id), token.getApproved(id), token.balanceOf(address(this)), token.balanceOf(from));
        return 0x150b7a02;
    }
}

/// Sends each token on, with its data, and accepts it only then.
contract CollectibleForwarder {
    address private next;

    event Forwarded(uint256 id);

    constructor(address next_) {
        next = next_;
    }

    function onERC721Received(address, address, uint256 id, bytes calldata data) external returns (bytes4) {
        ICollectible(msg.sender).safeTransferFrom(address(this), next, id, data);
        emit Forwarded(id);
        return 0x150b7a02;
    }
}
