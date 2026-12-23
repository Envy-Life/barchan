// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

struct Row {
    string name;
    uint64[] marks;
    bytes3 tag;
    bytes raw;
}

interface IDynamic {
    error Unwanted(Row[] rows, string why);

    function strings(string[] calldata a) external pure returns (string[] memory);
    function nested(uint256[][] calldata a, bytes[2] calldata b) external pure returns (bytes[2] memory, uint256[][] memory);
    function rows(Row[] calldata a) external pure returns (Row[] memory);
    function refuse(Row[] calldata a, string calldata why) external pure;
}

contract Dynamic is IDynamic {
    bytes blob;
    string label;
    uint256[] numbers;
    Row row;

    event Made(string indexed label, bytes blob, uint256[] numbers, Row row);
    event Seen(Row[] rows, bytes[] parts);

    constructor(bytes memory blob_, string memory label_, uint256[] memory numbers_, Row memory row_) {
        blob = blob_;
        label = label_;
        numbers = numbers_;
        row = row_;
        emit Made(label_, blob_, numbers_, row_);
    }

    function state() external view returns (bytes memory, string memory, uint256[] memory, Row memory) {
        return (blob, label, numbers, row);
    }

    // Each value passes through memory on its way back.
    function strings(string[] memory a) external pure returns (string[] memory) {
        string[] memory held = a;
        return held;
    }

    function nested(uint256[][] memory a, bytes[2] memory b) external pure returns (bytes[2] memory, uint256[][] memory) {
        return (b, a);
    }

    function rows(Row[] memory a) external pure returns (Row[] memory) {
        Row[] memory out = new Row[](a.length);
        for (uint256 i = 0; i < a.length; i++) {
            out[a.length - 1 - i] = a[i];
        }
        return out;
    }

    function fire(Row[] memory a, bytes[] memory parts) external {
        emit Seen(a, parts);
    }

    function refuse(Row[] memory a, string memory why) external pure {
        revert Unwanted(a, why);
    }
}

// Sends the same values to another contract and passes its answer on.
contract DynamicCaller {
    function strings(IDynamic target, string[] calldata a) external view returns (string[] memory) {
        return target.strings(a);
    }

    function nested(IDynamic target, uint256[][] calldata a, bytes[2] calldata b)
        external
        view
        returns (uint256[][] memory, bytes[2] memory)
    {
        (bytes[2] memory second, uint256[][] memory first) = target.nested(a, b);
        return (first, second);
    }

    function rows(IDynamic target, Row[] calldata a) external view returns (Row[] memory) {
        return target.rows(a);
    }

    function refusal(IDynamic target, Row[] calldata a, string calldata why) external view returns (bytes memory) {
        try target.refuse(a, why) {
            return "";
        } catch (bytes memory data) {
            return data;
        }
    }
}
