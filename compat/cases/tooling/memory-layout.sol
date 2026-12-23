// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Layout {
    struct S {
        uint256 a;
        uint256 b;
        uint8 c;
        uint8 d;
    }

    uint8[4] small;
    uint256 afterSmall;
    S fields;
    uint256 afterFields;

    function storageSlots() external pure returns (uint256 array, uint256 structure) {
        assembly {
            array := sub(afterSmall.slot, small.slot)
            structure := sub(afterFields.slot, fields.slot)
        }
    }

    function memoryBytes() external pure returns (uint256 array, uint256 structure, uint256 dynamicArray, uint256 raw) {
        uint256 start = _free();
        uint8[4] memory a;
        uint256 next = _free();
        array = next - start;
        S memory s;
        structure = _free() - next;
        next = _free();
        uint8[] memory list = new uint8[](3);
        dynamicArray = _free() - next;
        next = _free();
        bytes memory text = new bytes(33);
        raw = _free() - next;
        a[0] = s.c;
        list[0] = uint8(text[0]);
    }

    function _free() private pure returns (uint256 at) {
        assembly {
            at := mload(0x40)
        }
    }
}
