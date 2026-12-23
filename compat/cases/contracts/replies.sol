// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Answers every call by its first argument. Modes 0 to 3 succeed with the word 7, nothing, 31 bytes and three words.
/// Mode 4 succeeds with the word 2. Mode 5 reverts with the bytes 0x010203 and mode 6 with none.
contract Peer {
    fallback() external {
        uint256 mode = abi.decode(msg.data[4:], (uint256));
        assembly {
            mstore(0, 7)
            mstore(32, 8)
            switch mode
            case 0 { return(0, 32) }
            case 1 { return(0, 0) }
            case 2 { return(0, 31) }
            case 3 { return(0, 96) }
            case 4 {
                mstore(0, 2)
                return(0, 32)
            }
            case 5 {
                mstore(0, shl(232, 0x010203))
                revert(0, 3)
            }
            default { revert(0, 0) }
        }
    }
}

interface IPeer {
    function number(uint256 mode) external returns (uint256);
    function flag(uint256 mode) external returns (bool);
    function nothing(uint256 mode) external;
}

contract Asker {
    uint256 asked;

    function number(IPeer peer, uint256 mode) external returns (uint256) {
        return peer.number(mode);
    }

    function flag(IPeer peer, uint256 mode) external returns (bool) {
        return peer.flag(mode);
    }

    function nothing(IPeer peer, uint256 mode) external {
        peer.nothing(mode);
    }

    /// Whether the call succeeded, with its result or its revert data.
    function attempt(IPeer peer, uint256 mode) external returns (bool, uint256, bytes memory) {
        asked += 1;
        try peer.number(mode) returns (uint256 n) {
            return (true, n, "");
        } catch (bytes memory data) {
            return (false, 0, data);
        }
    }

    function low(address peer, uint256 mode) external returns (bool, bytes memory) {
        asked += 1;
        return peer.call(abi.encodeCall(IPeer.number, (mode)));
    }

    /// Calls and reverts with whatever bytes a failure gave.
    function relay(address peer, uint256 mode) external returns (bytes memory) {
        asked += 1;
        (bool ok, bytes memory data) = peer.call(abi.encodeCall(IPeer.number, (mode)));
        if (!ok) {
            assembly {
                revert(add(data, 32), mload(data))
            }
        }
        return data;
    }
}
