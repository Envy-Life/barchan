// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Target {
    uint256 public x;

    function set(uint256 v) external returns (uint256) {
        x = v;
        return v + 1;
    }

    function fail() external pure {
        revert("no");
    }
}

contract C {
    uint256 public x;

    function viaCall(address t, uint256 v) external returns (bool, uint256) {
        (bool ok, bytes memory data) = t.call(abi.encodeWithSignature("set(uint256)", v));
        return (ok, abi.decode(data, (uint256)));
    }

    function viaDelegate(address t, uint256 v) external returns (bool) {
        (bool ok, ) = t.delegatecall(abi.encodeWithSignature("set(uint256)", v));
        return ok;
    }

    function viaStatic(address t, uint256 v) external view returns (bool, uint256) {
        (bool ok, bytes memory data) = t.staticcall{gas: 50000}(abi.encodeWithSignature("set(uint256)", v));
        return (ok, data.length);
    }

    function failure(address t) external returns (bool, bool) {
        (bool ok, bytes memory data) = t.call(abi.encodeWithSignature("fail()"));
        return (ok, keccak256(data) == keccak256(abi.encodeWithSignature("Error(string)", "no")));
    }

    function toNobody(address t) external returns (bool, uint256) {
        (bool ok, bytes memory data) = t.call("");
        return (ok, data.length);
    }
}
