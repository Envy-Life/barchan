// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IPool, IToken} from "../src/Interfaces.sol";
import {Router} from "../src/Router.sol";

struct Log {
    bytes32[] topics;
    bytes data;
    address emitter;
}

/// The cheatcodes these suites use, so that they need no library.
interface Vm {
    function envString(string calldata name) external view returns (string memory);
    function envUint(string calldata name) external view returns (uint256);
    function envAddress(string calldata name) external view returns (address);
    function envBool(string calldata name) external view returns (bool);
    function getCode(string calldata artifactPath) external view returns (bytes memory);
    function getDeployedCode(string calldata artifactPath) external view returns (bytes memory);
    function prank(address sender) external;
    function startPrank(address sender) external;
    function stopPrank() external;
    function load(address target, bytes32 slot) external view returns (bytes32);
    function mockCall(address callee, bytes calldata data, bytes calldata returned) external;
    function mockCallRevert(address callee, bytes calldata data, bytes calldata revertData) external;
    function clearMockedCalls() external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function assertEq(uint256 left, uint256 right, string calldata error) external pure;
    function assertEq(address left, address right, string calldata error) external pure;
    function assertEq(bytes32 left, bytes32 right, string calldata error) external pure;
    function assertEq(bytes calldata left, bytes calldata right, string calldata error) external pure;
    function assertTrue(bool condition, string calldata error) external pure;
    function assertFalse(bool condition, string calldata error) external pure;
}

/// @notice Deploys the three roles from the artifacts named by COMPAT_X, COMPAT_Y and COMPAT_P. Those bindings are
///         the only input that changes between runs.
abstract contract World {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address internal constant A = 0x1111111111111111111111111111111111111111;
    address internal constant B = 0x2222222211111111111111111111111111111111;
    address internal constant C = 0x3333333333333333333333333333333333333333;

    uint256 internal constant SUPPLY = 1_000_000;
    bytes32 internal constant ONE = bytes32(uint256(1));

    // keccak256 of each event signature, written out rather than taken from the interface or an artifact.
    bytes32 internal constant TRANSFER = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef;
    bytes32 internal constant APPROVAL = 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925;
    bytes32 internal constant SWAP = keccak256("Swap(address,uint256,uint256,bool)");
    bytes32 internal constant DEPOSIT = keccak256("Deposit(address,uint256,uint256,uint256)");
    bytes32 internal constant WITHDRAW = keccak256("Withdraw(address,uint256,uint256,uint256)");

    IToken internal x;
    IToken internal y;
    IPool internal pool;
    Router internal router;

    function deploy(string memory role, bytes memory args) internal returns (address deployed) {
        bytes memory code = bytes.concat(vm.getCode(vm.envString(role)), args);
        assembly ("memory-safe") {
            deployed := create(0, add(code, 0x20), mload(code))
        }
        vm.assertTrue(deployed != address(0), string.concat("deployment of ", role));
    }

    /// Deploys X, then Y at an address above or below it, then the pool. A holds all of both tokens.
    function build(bool yAboveX) internal {
        bytes memory args = abi.encode(A, SUPPLY);
        x = IToken(deploy("COMPAT_X", args));
        do {
            y = IToken(deploy("COMPAT_Y", args));
        } while ((address(y) > address(x)) != yAboveX);
        pool = IPool(deploy("COMPAT_P", abi.encode(x, y)));
        router = new Router();
    }

    function approve(address owner, address spender, uint256 amountX, uint256 amountY) internal {
        vm.prank(owner);
        vm.assertTrue(x.approve(spender, amountX), "approve X");
        vm.prank(owner);
        vm.assertTrue(y.approve(spender, amountY), "approve Y");
    }

    /// The seeded pool of the pool scenarios: 1,000 X and 10,000 Y, all shares held by A.
    function seeded(bool yAboveX) internal {
        build(yAboveX);
        approve(A, address(pool), 1000, 10000);
        vm.prank(A);
        vm.assertEq(pool.seed(1000, 10000), 1000, "seed mints one share per X");
        checkReserves(1000, 10000);
        checkBalances(A, 999000, 990000);
    }

    function send(address from, address to, bytes memory data) internal returns (bool ok, bytes memory output) {
        vm.prank(from);
        (ok, output) = to.call(data);
    }

    /// The call must revert with exactly `expected`.
    function checkRevert(address from, address to, bytes memory data, bytes memory expected) internal {
        (bool ok, bytes memory output) = send(from, to, data);
        vm.assertFalse(ok, "the call must revert");
        vm.assertEq(output, expected, "revert bytes");
    }

    /// The call must succeed without return data. Returns its logs.
    function act(address from, address to, bytes memory data) internal returns (Log[] memory logs) {
        vm.recordLogs();
        (bool ok, bytes memory output) = send(from, to, data);
        logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "the call succeeds");
        vm.assertEq(output, "", "raw return data");
    }

    /// The call must revert with exactly `expected` and leave `stateDigest` as it was.
    function refuse(address from, address to, bytes memory data, bytes memory expected) internal {
        bytes32 before = stateDigest();
        checkRevert(from, to, data, expected);
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
    }

    function checkReserves(uint256 amountX, uint256 amountY) internal view {
        (uint256 rx, uint256 ry) = pool.reserves();
        vm.assertEq(rx, amountX, "reserve X");
        vm.assertEq(ry, amountY, "reserve Y");
        checkBalances(address(pool), amountX, amountY);
    }

    function checkBalances(address account, uint256 amountX, uint256 amountY) internal view {
        vm.assertEq(x.balanceOf(account), amountX, "balance of X");
        vm.assertEq(y.balanceOf(account), amountY, "balance of Y");
    }

    function checkAllowances(address owner, address spender, uint256 amountX, uint256 amountY) internal view {
        vm.assertEq(x.allowance(owner, spender), amountX, "allowance of X");
        vm.assertEq(y.allowance(owner, spender), amountY, "allowance of Y");
    }

    /// The accounts whose balances and allowances `stateDigest` reads.
    function accounts() internal view virtual returns (address[] memory who) {
        who = new address[](4);
        (who[0], who[1], who[2], who[3]) = (A, B, address(pool), address(router));
    }

    /// Every word of peer state these tests touch, for `accounts()`. Equal digests mean no balance, allowance,
    /// reserve, share or supply survived.
    function stateDigest() internal view virtual returns (bytes32) {
        address[] memory who = accounts();
        bytes memory words;
        for (uint256 slot = 0; slot < 5; slot++) {
            words = bytes.concat(words, vm.load(address(pool), bytes32(slot)));
        }
        words = bytes.concat(words, vm.load(address(x), 0), vm.load(address(y), 0));
        for (uint256 i = 0; i < who.length; i++) {
            words = bytes.concat(
                words,
                vm.load(address(pool), mapSlot(who[i], 5)),
                vm.load(address(x), mapSlot(who[i], 1)),
                vm.load(address(y), mapSlot(who[i], 1))
            );
            for (uint256 j = 0; j < who.length; j++) {
                words = bytes.concat(
                    words,
                    vm.load(address(x), allowanceSlot(who[i], who[j])),
                    vm.load(address(y), allowanceSlot(who[i], who[j]))
                );
            }
        }
        return keccak256(words);
    }

    function mapSlot(address key, uint256 root) internal pure returns (bytes32) {
        return keccak256(abi.encode(key, root));
    }

    function mapSlot(uint256 key, uint256 root) internal pure returns (bytes32) {
        return keccak256(abi.encode(key, root));
    }

    function mapSlot(address key, bytes32 root) internal pure returns (bytes32) {
        return keccak256(abi.encode(key, root));
    }

    function allowanceSlot(address owner, address spender) internal pure returns (bytes32) {
        return mapSlot(spender, mapSlot(owner, 2));
    }

    function word(address account) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(account)));
    }

    function checkLog(Log memory log, address emitter, bytes32 topic0, address topic1, bytes memory data) internal pure {
        vm.assertEq(log.topics.length, 2, "topic count");
        checkLogBody(log, emitter, topic0, topic1, data);
    }

    function checkLog(Log memory log, address emitter, bytes32 topic0, address topic1, address topic2, uint256 value)
        internal
        pure
    {
        vm.assertEq(log.topics.length, 3, "topic count");
        vm.assertEq(log.topics[2], word(topic2), "topic 2");
        checkLogBody(log, emitter, topic0, topic1, abi.encode(value));
    }

    function checkLog(
        Log memory log,
        address emitter,
        bytes32 topic0,
        address topic1,
        address topic2,
        bytes32 topic3,
        bytes memory data
    ) internal pure {
        vm.assertEq(log.topics.length, 4, "topic count");
        vm.assertEq(log.topics[2], word(topic2), "topic 2");
        vm.assertEq(log.topics[3], topic3, "topic 3");
        checkLogBody(log, emitter, topic0, topic1, data);
    }

    /// A log without indexed fields.
    function checkPlainLog(Log memory log, address emitter, bytes32 topic0, bytes memory data) internal pure {
        vm.assertEq(log.topics.length, 1, "topic count");
        vm.assertEq(log.emitter, emitter, "log emitter");
        vm.assertEq(log.topics[0], topic0, "event topic");
        vm.assertEq(log.data, data, "log data");
    }

    function checkLogBody(Log memory log, address emitter, bytes32 topic0, address topic1, bytes memory data)
        internal
        pure
    {
        vm.assertEq(log.emitter, emitter, "log emitter");
        vm.assertEq(log.topics[0], topic0, "event topic");
        vm.assertEq(log.topics[1], word(topic1), "topic 1");
        vm.assertEq(log.data, data, "log data");
    }
}
