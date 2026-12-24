// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IErc1155, IErc721} from "./Interfaces.sol";

// Recipients of safe transfers. Each logs what its callback was told and what the token says at that moment, and then
// gives the answer it was made with. The answer zero stands for a refusal with a reason.

contract CollectibleReceiver {
    event Received(address token, address operator, address from, uint256 id, bytes data);
    event Saw(address owner, address approved, uint256 held);

    bytes4 private immutable answer;

    constructor(bytes4 answer_) {
        answer = answer_;
    }

    function onERC721Received(address operator, address from, uint256 id, bytes calldata data)
        external
        returns (bytes4)
    {
        IErc721 token = IErc721(msg.sender);
        emit Received(msg.sender, operator, from, id, data);
        emit Saw(token.ownerOf(id), token.getApproved(id), token.balanceOf(address(this)));
        require(answer != 0, "closed");
        return answer;
    }
}

contract AssetReceiver {
    event Received(address operator, address from, uint256 id, uint256 value, bytes data);
    event Saw(address token, uint256 held);
    event BatchReceived(address operator, address from, uint256[] ids, uint256[] values, bytes data);
    event SawBatch(address token, uint256[] held);

    bytes4 private immutable single;
    bytes4 private immutable batch;

    constructor(bytes4 single_, bytes4 batch_) {
        single = single_;
        batch = batch_;
    }

    function onERC1155Received(address operator, address from, uint256 id, uint256 value, bytes calldata data)
        external
        returns (bytes4)
    {
        emit Received(operator, from, id, value, data);
        emit Saw(msg.sender, IErc1155(msg.sender).balanceOf(address(this), id));
        require(single != 0, "closed");
        return single;
    }

    function onERC1155BatchReceived(
        address operator,
        address from,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external returns (bytes4) {
        emit BatchReceived(operator, from, ids, values, data);
        address[] memory mine = new address[](ids.length);
        for (uint256 i = 0; i < ids.length; i++) {
            mine[i] = address(this);
        }
        emit SawBatch(msg.sender, IErc1155(msg.sender).balanceOfBatch(mine, ids));
        require(batch != 0, "closed");
        return batch;
    }
}
