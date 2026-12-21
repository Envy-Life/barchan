// SPDX-License-Identifier: Apache-2.0
// The RFC 0018 reference pool: a hand-written constant-product pool with exactly D3's rules, over two ERC-20
// tokens fixed at creation. It is a differential fixture for the independent model, not compiler output.
// Every failure reverts with empty data: each check is a `require` without a message, and the caps run before
// any arithmetic, so no checked-arithmetic panic can occur (the swap numerator stays below 2^234). Each token
// call must find code and return exactly one canonical `true` word. Build with the pinned solc 0.8.30.
pragma solidity 0.8.30;

contract ReferencePool {
    event Swap(address indexed trader, uint256 amountIn, uint256 amountOut, bool xForY);
    event Deposit(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);
    event Withdraw(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);

    uint256 private constant CAP = 2 ** 112 - 1;

    // D3's roots: tokenX @ 0, tokenY @ 1, reserveX @ 2, reserveY @ 3, totalShares @ 4, shares @ 5.
    address public tokenX;
    address public tokenY;
    uint256 private reserveX;
    uint256 private reserveY;
    uint256 public totalShares;
    mapping(address => uint256) public sharesOf;

    constructor(address x, address y) {
        require(x != address(0) && y != address(0) && x != y);
        tokenX = x;
        tokenY = y;
    }

    function reserves() external view returns (uint256, uint256) {
        return (reserveX, reserveY);
    }

    function swapXForY(uint256 amountIn, uint256 minOut) external returns (uint256) {
        return _swap(true, amountIn, minOut);
    }

    function swapYForX(uint256 amountIn, uint256 minOut) external returns (uint256) {
        return _swap(false, amountIn, minOut);
    }

    /// x is the input reserve, y the output reserve and d the exact input. Round down once, after multiplying.
    function _swap(bool xForY, uint256 d, uint256 minOut) private returns (uint256 out) {
        require(d <= CAP && minOut <= CAP);
        (uint256 x, uint256 y) = xForY ? (reserveX, reserveY) : (reserveY, reserveX);
        require(x > 0 && y > 0 && d > 0 && x + d <= CAP);
        out = 997 * d * y / (1000 * x + 997 * d);
        require(out > 0 && out >= minOut);
        if (xForY) {
            (reserveX, reserveY) = (x + d, y - out);
        } else {
            (reserveY, reserveX) = (x + d, y - out);
        }
        (address input, address output) = xForY ? (tokenX, tokenY) : (tokenY, tokenX);
        _call(input, abi.encodeWithSignature("transferFrom(address,address,uint256)", msg.sender, address(this), d));
        _call(output, abi.encodeWithSignature("transfer(address,uint256)", msg.sender, out));
        emit Swap(msg.sender, d, out, xForY);
    }

    /// The first deposit: one share per unit of X.
    function seed(uint256 amountX, uint256 amountY) external returns (uint256) {
        require(amountX <= CAP && amountY <= CAP);
        require(totalShares == 0 && amountX > 0 && amountY > 0);
        reserveX = amountX;
        reserveY = amountY;
        totalShares = amountX;
        sharesOf[msg.sender] += amountX;
        _pull(amountX, amountY);
        emit Deposit(msg.sender, amountX, amountX, amountY);
        return amountX;
    }

    /// Adding s shares costs ceil(s * reserve / S) of each token.
    function addLiquidity(uint256 shares, uint256 maxX, uint256 maxY) external returns (uint256 cx, uint256 cy) {
        require(shares <= CAP && maxX <= CAP && maxY <= CAP);
        uint256 total = totalShares;
        require(total > 0 && shares > 0);
        cx = (shares * reserveX + total - 1) / total;
        cy = (shares * reserveY + total - 1) / total;
        require(cx <= maxX && cy <= maxY);
        require(total + shares <= CAP && reserveX + cx <= CAP && reserveY + cy <= CAP);
        reserveX += cx;
        reserveY += cy;
        totalShares = total + shares;
        sharesOf[msg.sender] += shares;
        _pull(cx, cy);
        emit Deposit(msg.sender, shares, cx, cy);
    }

    /// Burning s owned shares pays floor(s * reserve / S) of each token.
    function removeLiquidity(uint256 shares, uint256 minX, uint256 minY) external returns (uint256 px, uint256 py) {
        require(shares <= CAP && minX <= CAP && minY <= CAP);
        uint256 owned = sharesOf[msg.sender];
        require(shares > 0 && shares <= owned);
        uint256 total = totalShares;
        px = shares * reserveX / total;
        py = shares * reserveY / total;
        require(px > 0 && py > 0 && px >= minX && py >= minY);
        sharesOf[msg.sender] = owned - shares;
        totalShares = total - shares;
        reserveX -= px;
        reserveY -= py;
        _call(tokenX, abi.encodeWithSignature("transfer(address,uint256)", msg.sender, px));
        _call(tokenY, abi.encodeWithSignature("transfer(address,uint256)", msg.sender, py));
        emit Withdraw(msg.sender, shares, px, py);
    }

    /// Pulls X, then Y, from the caller.
    function _pull(uint256 amountX, uint256 amountY) private {
        bytes memory pullX =
            abi.encodeWithSignature("transferFrom(address,address,uint256)", msg.sender, address(this), amountX);
        _call(tokenX, pullX);
        bytes memory pullY =
            abi.encodeWithSignature("transferFrom(address,address,uint256)", msg.sender, address(this), amountY);
        _call(tokenY, pullY);
    }

    /// A token call must reach code, succeed and return exactly one word holding 1.
    function _call(address token, bytes memory data) private {
        require(token.code.length > 0);
        (bool ok, bytes memory ret) = token.call(data);
        require(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 1);
    }
}
