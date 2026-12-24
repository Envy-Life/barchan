// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function totalSupply() external view returns (uint256);
    function balanceOf(address account) external view returns (uint256);
    function allowance(address owner, address spender) external view returns (uint256);
    function transfer(address to, uint256 value) external returns (bool);
    function approve(address spender, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

interface IPool {
    event Swap(address indexed trader, uint256 amountIn, uint256 amountOut, bool xForY);
    event Deposit(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);
    event Withdraw(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);

    function tokenX() external view returns (address);
    function tokenY() external view returns (address);
    function reserves() external view returns (uint256, uint256);
    function totalShares() external view returns (uint256);
    function sharesOf(address account) external view returns (uint256);
    function seed(uint256 amountX, uint256 amountY) external returns (uint256);
    function addLiquidity(uint256 shares, uint256 maxX, uint256 maxY) external returns (uint256, uint256);
    function removeLiquidity(uint256 shares, uint256 minX, uint256 minY) external returns (uint256, uint256);
    function swapXForY(uint256 amountIn, uint256 minOut) external returns (uint256);
    function swapYForX(uint256 amountIn, uint256 minOut) external returns (uint256);
}

interface IVault is IToken {
    function asset() external view returns (address);
    function totalAssets() external view returns (uint256);
    function redeem(uint256 shares, address receiver, address owner) external returns (uint256);
    function deposit(uint256 assets, address receiver) external returns (uint256);
}

interface IVaultRouter {
    function swapAndDeposit(address pool, address vault, uint256 amountIn, uint256 minOut, address receiver)
        external
        returns (uint256);
}

interface IConfiguredToken is IToken {
    function name() external view returns (string memory);
    function symbol() external view returns (string memory);
    function decimals() external view returns (uint8);
}

/// What a token with managed minting adds.
interface IManaged {
    event MinterSet(address indexed account, bool allowed);

    function owner() external view returns (address);
    function isMinter(address account) external view returns (bool);
    function grantMinter(address account) external;
    function revokeMinter(address account) external;
    function mint(address to, uint256 value) external;
    function burn(uint256 value) external;
}

interface IErc165 {
    function supportsInterface(bytes4 id) external view returns (bool);
}

/// Exactly the functions of EIP-721, so that `type(IErc721).interfaceId` is the standard's identifier.
interface IErc721 {
    function balanceOf(address owner) external view returns (uint256);
    function ownerOf(uint256 id) external view returns (address);
    function safeTransferFrom(address from, address to, uint256 id, bytes calldata data) external;
    function safeTransferFrom(address from, address to, uint256 id) external;
    function transferFrom(address from, address to, uint256 id) external;
    function approve(address to, uint256 id) external;
    function setApprovalForAll(address operator, bool approved) external;
    function getApproved(uint256 id) external view returns (address);
    function isApprovedForAll(address owner, address operator) external view returns (bool);
}

/// Exactly the functions of EIP-1155.
interface IErc1155 {
    function safeTransferFrom(address from, address to, uint256 id, uint256 value, bytes calldata data) external;
    function safeBatchTransferFrom(
        address from,
        address to,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external;
    function balanceOf(address account, uint256 id) external view returns (uint256);
    function balanceOfBatch(address[] calldata accounts, uint256[] calldata ids)
        external
        view
        returns (uint256[] memory);
    function setApprovalForAll(address operator, bool approved) external;
    function isApprovedForAll(address account, address operator) external view returns (bool);
}

/// What the two examples add to their standard.
interface ICollectibleMint {
    function mint(address to, uint256 id) external;
}

interface IAssetMint {
    function mint(address to, uint256 id, uint256 value) external;
    function balances(uint256 id, address account) external view returns (uint256);
}
