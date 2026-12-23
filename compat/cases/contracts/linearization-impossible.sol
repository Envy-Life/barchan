// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract X {}

contract A is X {}

contract C is A, X {}
