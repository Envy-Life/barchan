// SPDX-License-Identifier: Apache-2.0
// Reference ERC-1155 (EIP-1155, EIP-165) with owner-only minting, and the receivers its transfers meet.
// A batch moves its items in order and then calls the recipient once.
pragma solidity 0.8.30;

interface IMultiAssetReceiver {
    function onERC1155Received(address operator, address from, uint256 id, uint256 value, bytes calldata data)
        external
        returns (bytes4);
    function onERC1155BatchReceived(
        address operator,
        address from,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external returns (bytes4);
}

contract MultiAsset {
    event TransferSingle(
        address indexed operator, address indexed from, address indexed to, uint256 id, uint256 value
    );
    event TransferBatch(
        address indexed operator, address indexed from, address indexed to, uint256[] ids, uint256[] values
    );
    event ApprovalForAll(address indexed account, address indexed operator, bool approved);

    error InsufficientBalance(uint256 id, uint256 available, uint256 required);

    address private immutable issuer = msg.sender;
    mapping(uint256 => mapping(address => uint256)) public balances;
    mapping(address => mapping(address => bool)) public isApprovedForAll;

    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0x01ffc9a7 || id == 0xd9b67a26;
    }

    function balanceOf(address account, uint256 id) external view returns (uint256) {
        return balances[id][account];
    }

    function balanceOfBatch(address[] calldata accounts, uint256[] calldata ids)
        external
        view
        returns (uint256[] memory found)
    {
        require(accounts.length == ids.length);
        found = new uint256[](ids.length);
        for (uint256 i = 0; i < ids.length; i++) {
            found[i] = balances[ids[i]][accounts[i]];
        }
    }

    function mint(address to, uint256 id, uint256 value) external {
        require(msg.sender == issuer && to != address(0));
        balances[id][to] += value;
        emit TransferSingle(msg.sender, address(0), to, id, value);
    }

    function setApprovalForAll(address operator, bool approved) external {
        isApprovedForAll[msg.sender][operator] = approved;
        emit ApprovalForAll(msg.sender, operator, approved);
    }

    function safeTransferFrom(address from, address to, uint256 id, uint256 value, bytes calldata data) external {
        require(to != address(0) && (msg.sender == from || isApprovedForAll[from][msg.sender]));
        _move(from, to, id, value);
        emit TransferSingle(msg.sender, from, to, id, value);
        if (to.code.length != 0) {
            bytes4 answer = IMultiAssetReceiver(to).onERC1155Received(msg.sender, from, id, value, data);
            require(answer == IMultiAssetReceiver.onERC1155Received.selector);
        }
    }

    function safeBatchTransferFrom(
        address from,
        address to,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external {
        require(to != address(0) && ids.length == values.length);
        require(msg.sender == from || isApprovedForAll[from][msg.sender]);
        for (uint256 i = 0; i < ids.length; i++) {
            _move(from, to, ids[i], values[i]);
        }
        emit TransferBatch(msg.sender, from, to, ids, values);
        if (to.code.length != 0) {
            bytes4 answer = IMultiAssetReceiver(to).onERC1155BatchReceived(msg.sender, from, ids, values, data);
            require(answer == IMultiAssetReceiver.onERC1155BatchReceived.selector);
        }
    }

    function _move(address from, address to, uint256 id, uint256 value) private {
        uint256 available = balances[id][from];
        if (available < value) revert InsufficientBalance(id, available, value);
        balances[id][from] = available - value;
        balances[id][to] += value;
    }
}

/// Accepts single transfers only.
contract SingleReceiver {
    event SingleReceived(address operator, address from, uint256 id, uint256 value, bytes data);

    function onERC1155Received(address operator, address from, uint256 id, uint256 value, bytes calldata data)
        external
        returns (bytes4)
    {
        emit SingleReceived(operator, from, id, value, data);
        return 0xf23a6e61;
    }
}

/// Accepts batches only.
contract BatchReceiver {
    event BatchReceived(address operator, address from, uint256[] ids, uint256[] values, bytes data);

    function onERC1155BatchReceived(
        address operator,
        address from,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external returns (bytes4) {
        emit BatchReceived(operator, from, ids, values, data);
        return 0xbc197c81;
    }
}

/// Answers a batch with the single-transfer acceptance value, which EIP-1155 does not accept for a batch.
contract BatchRefuser {
    function onERC1155BatchReceived(address, address, uint256[] calldata, uint256[] calldata, bytes calldata)
        external
        pure
        returns (bytes4)
    {
        return 0xf23a6e61;
    }
}
