// SPDX-License-Identifier: Apache-2.0
// More receivers for the assets of multi-asset.sol. Each implements the whole of ERC1155TokenReceiver (EIP-1155).
pragma solidity 0.8.30;

interface IMultiAsset {
    function balanceOf(address account, uint256 id) external view returns (uint256);
    function balanceOfBatch(address[] calldata accounts, uint256[] calldata ids)
        external
        view
        returns (uint256[] memory);
    function safeTransferFrom(address from, address to, uint256 id, uint256 value, bytes calldata data) external;
    function safeBatchTransferFrom(
        address from,
        address to,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external;
}

abstract contract MultiAssetReceiver {
    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0x01ffc9a7 || id == 0x4e2312e0;
    }
}

/// Logs the balances that the token reports during the callback.
contract MultiAssetObserver is MultiAssetReceiver {
    event Saw(uint256 mine, uint256 theirs);
    event SawBatch(uint256[] mine, uint256[] theirs);

    function onERC1155Received(address, address from, uint256 id, uint256, bytes calldata) external returns (bytes4) {
        IMultiAsset token = IMultiAsset(msg.sender);
        emit Saw(token.balanceOf(address(this), id), token.balanceOf(from, id));
        return 0xf23a6e61;
    }

    function onERC1155BatchReceived(
        address,
        address from,
        uint256[] calldata ids,
        uint256[] calldata,
        bytes calldata
    ) external returns (bytes4) {
        address[] memory mine = new address[](ids.length);
        address[] memory theirs = new address[](ids.length);
        for (uint256 i = 0; i < ids.length; i++) {
            mine[i] = address(this);
            theirs[i] = from;
        }
        IMultiAsset token = IMultiAsset(msg.sender);
        emit SawBatch(token.balanceOfBatch(mine, ids), token.balanceOfBatch(theirs, ids));
        return 0xbc197c81;
    }
}

/// Sends half of every value back, rounded down, and accepts the assets only then.
contract MultiAssetReturner is MultiAssetReceiver {
    event Returned(uint256 items);

    function onERC1155Received(address, address from, uint256 id, uint256 value, bytes calldata data)
        external
        returns (bytes4)
    {
        IMultiAsset(msg.sender).safeTransferFrom(address(this), from, id, value / 2, data);
        emit Returned(1);
        return 0xf23a6e61;
    }

    function onERC1155BatchReceived(
        address,
        address from,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external returns (bytes4) {
        uint256[] memory halves = new uint256[](values.length);
        for (uint256 i = 0; i < values.length; i++) {
            halves[i] = values[i] / 2;
        }
        IMultiAsset(msg.sender).safeBatchTransferFrom(address(this), from, ids, halves, data);
        emit Returned(ids.length);
        return 0xbc197c81;
    }
}

/// Accepts single transfers and reverts with a reason for a batch, after logging.
contract BatchReverter is MultiAssetReceiver {
    event Refused(uint256 items);

    function onERC1155Received(address, address, uint256, uint256, bytes calldata) external pure returns (bytes4) {
        return 0xf23a6e61;
    }

    function onERC1155BatchReceived(
        address,
        address,
        uint256[] calldata ids,
        uint256[] calldata,
        bytes calldata
    ) external returns (bytes4) {
        emit Refused(ids.length);
        revert("full");
    }
}
