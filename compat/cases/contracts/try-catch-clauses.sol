// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Peer {
    uint256 last;

    error Custom();

    function act(uint256 mode) external returns (uint256) {
        last = mode + 1;
        if (mode == 1) {
            revert("no");
        }
        if (mode == 2) {
            return mode / (mode - 2);
        }
        if (mode == 3) {
            revert Custom();
        }
        return 6;
    }
}

contract C {
    uint256 runs;

    function run(Peer peer, uint256 mode) external returns (uint256 tag, uint256 detail) {
        runs += 1;
        try peer.act(mode) returns (uint256 v) {
            return (0, v);
        } catch Error(string memory reason) {
            return (1, bytes(reason).length);
        } catch Panic(uint256 code) {
            return (2, code);
        } catch (bytes memory data) {
            return (3, data.length);
        }
    }
}
