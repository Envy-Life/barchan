// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// @notice Reads the metadata section that the compiler appended to this contract.
contract Trailer {
    /// The first ten bytes of the CBOR section, and the runtime's last eleven.
    function read() external view returns (bytes10 head, bytes11 end) {
        assembly {
            let size := codesize()
            codecopy(0, sub(size, 53), 32)
            head := shl(176, shr(176, mload(0)))
            codecopy(0, sub(size, 11), 32)
            end := shl(168, shr(168, mload(0)))
        }
    }
}
