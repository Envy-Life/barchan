// SPDX-License-Identifier: Apache-2.0
// The RFC 0033 reference vault: a hand-written, fee-free vault with exactly the rules of
// rattle/examples/vault/CONTRACT, over one ERC-20 token fixed at creation. It is a differential fixture for the
// independent model, not compiler output. Every failure reverts with empty data: each check is a `require`
// without a message, and the caps run before any arithmetic that could overflow. The token call must find code
// and return exactly one canonical `true` word. Build with the pinned solc 0.8.30.
pragma solidity 0.8.30;

contract ReferenceVault {
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );
    event Donate(address indexed sender, uint256 assets);

    uint256 private constant CAP = 2 ** 112 - 1;

    // asset @ 0, totalAssets @ 1, totalSupply @ 2, balanceOf @ 3.
    address public asset;
    uint256 public totalAssets;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;

    constructor(address token) {
        require(token != address(0));
        asset = token;
    }

    function convertToShares(uint256 assets) public view returns (uint256) {
        return _convert(assets, totalSupply, totalAssets);
    }

    function convertToAssets(uint256 shares) public view returns (uint256) {
        return _convert(shares, totalAssets, totalSupply);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        require(receiver != address(0));
        shares = convertToShares(assets);
        require(shares > 0 && totalAssets + assets <= CAP && totalSupply + shares <= CAP);
        totalAssets += assets;
        totalSupply += shares;
        balanceOf[receiver] += shares;
        _call(abi.encodeWithSignature("transferFrom(address,address,uint256)", msg.sender, address(this), assets));
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        require(owner == msg.sender && shares <= balanceOf[owner]);
        assets = convertToAssets(shares);
        totalAssets -= assets;
        totalSupply -= shares;
        balanceOf[owner] -= shares;
        _call(abi.encodeWithSignature("transfer(address,uint256)", receiver, assets));
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function donate(uint256 assets) external {
        require(totalSupply > 0 && assets <= CAP && totalAssets + assets <= CAP);
        totalAssets += assets;
        _call(abi.encodeWithSignature("transferFrom(address,address,uint256)", msg.sender, address(this), assets));
        emit Donate(msg.sender, assets);
    }

    /// x at the rate of n for d, rounded down. An empty vault converts one for one.
    function _convert(uint256 x, uint256 n, uint256 d) private pure returns (uint256 y) {
        require(x <= CAP);
        y = d == 0 ? x : x * n / d;
        require(y <= CAP);
    }

    function _call(bytes memory data) private {
        address token = asset;
        require(token.code.length > 0);
        (bool ok, bytes memory ret) = token.call(data);
        require(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 1);
    }
}
