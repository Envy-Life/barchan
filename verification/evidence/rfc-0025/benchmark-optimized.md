# RFC 0020 Equivalent-Work Gas Benchmark

- **solc:** `0.8.30+commit.73712a01` (`evmVersion: cancun`, `optimizer: {"enabled":true,"runs":200}`, `profile: optimized`)
- **Anvil:** `1.5.1` (chain id `31337`)

## Contract Bytecode and Deployment Gas

| Contract | Implementation | Creation (bytes) | Runtime (bytes) | Deploy gas | Creation SHA-256 | Runtime SHA-256 |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `pool` | rattle | 4122 | 4040 | 970638 | `73c6641ab0426e78a85fb012061699ece87d963bb737ff80912e414efa385f50` | `f449a58da0e80f7b7a41fdbc5cd98d494d7831a944633ed62e28dd6f4c56fb0d` |
| `token` | rattle | 1402 | 1285 | 379379 | `c160b431b5a578c96f90bea4c2034b3b646c0e7bfe704fce50fe15b4a0c8cf52` | `8c1c050feb1673e53808eb92ca46c8d46e9cde004b76c83113a9ca7fb3224fb4` |
| `token_alt` | rattle | 1404 | 1286 | 379612 | `7b0ba326dcf7ccddf658072600d666bc62b1fd9234e172f259d3ca1467d13f31` | `8eace6565c64d9d01d3a60207534871134c6417542a407b6d7a9ef67f6bc7cce` |
| `ReferencePool` | solidity | 3079 | 2826 | 713349 | `ce5eaa2c16fc362ffb1ce565dd8159a662ae9128b95b759dfe8c7a05fa505fe7` | `707c0e990c42d5b1380c097523cd69bf8f25f3e2d96f0582cd37aa9193010dff` |
| `ReferenceToken` | solidity | 1311 | 1097 | 340316 | `9e83f617ca4b3e4e3369067a5fb45816f5a52b154d88a9b3fe6f260554597204` | `b1cc08e0d8c5e597ea703a99ecebcc2619956c272c13986e44ad48d39bb0977c` |

## Comparison 1: Rattle Pool vs Solidity ReferencePool (Same Rattle Tokens)

Rattle pool vs Solidity ReferencePool over the same Rattle tokens (token and token_alt)

Equivalence gate: 83 steps compared, addresses matched = `true`, calldata matched = `true`, outcomes matched = `true`, model checks passed = 16476 (Rattle) / 16436 (Solidity), failures = `0`.

| Category | Operation | Outcome | Rattle gas | Solidity gas | Delta (R - S) | Ratio (R / S) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Deployment | deploy X (token / ReferenceToken) | ok | 379379 | 379379 | +0 | 1.0000x |
| Deployment | deploy Y (token_alt / ReferenceToken) | ok | 379612 | 379612 | +0 | 1.0000x |
| Deployment | deploy P (pool / ReferencePool) | ok | 970638 | 713349 | +257289 | 1.3607x |
| Swaps | swapXForY(100, 906) -> 906 Y | ok | 73281 | 72028 | +1253 | 1.0174x |
| Swaps | swapYForX(100, 9) -> 9 X | ok | 73290 | 72004 | +1286 | 1.0179x |
| Swaps | swapXForY(2^80, 997) -> 997 Y | ok | 73281 | 72028 | +1253 | 1.0174x |
| Swaps | swapXForY(2^80 - 1, 996) -> 996 Y | ok | 73389 | 72136 | +1253 | 1.0174x |
| Reverts | swapXForY(100, 907) [revert: minOut] | revert | 29196 | 26769 | +2427 | 1.0907x |
| Reverts | swapXForY(100, 906) with 99 X approved [revert: allowance] | revert | 42946 | 43096 | -150 | 0.9965x |
| Reverts | swapYForX(1, 0) [revert: zero output] | revert | 29175 | 26719 | +2456 | 1.0919x |
| Transfers | X.transfer(b, 1000) | ok | 51410 | 51410 | +0 | 1.0000x |
| Transfers | X.approve(c, 500) | ok | 45860 | 45860 | +0 | 1.0000x |
| Transfers | X.transferFrom(b, a, 250) | ok | 40108 | 40108 | +0 | 1.0000x |
| Transfers | Y.transfer(b, 1000) | ok | 51410 | 51410 | +0 | 1.0000x |
| Transfers | Y.approve(c, 500) | ok | 45860 | 45860 | +0 | 1.0000x |
| Transfers | Y.transferFrom(b, a, 250) | ok | 40108 | 40108 | +0 | 1.0000x |
| Deposits | seed(1000, 10000) | ok | 183624 | 184478 | -854 | 0.9954x |
| Deposits | addLiquidity(10, 11, 91) -> (11 X, 91 Y) | ok | 105313 | 100988 | +4325 | 1.0428x |
| Withdrawals | removeLiquidity(10, 11, 90) -> (11 X, 90 Y) | ok | 81070 | 76889 | +4181 | 1.0544x |
| Withdrawals | removeLiquidity(1000, 1100, 9095) -> (1100 X, 9095 Y) | ok | 68725 | 65380 | +3345 | 1.0512x |

## Comparison 2: Full Rattle Deployment vs Full Solidity Deployment

Full Rattle deployment (pool, token, token_alt) vs full Solidity deployment (ReferencePool, ReferenceToken)

Equivalence gate: 83 steps compared, addresses matched = `true`, calldata matched = `true`, outcomes matched = `true`, model checks passed = 16476 (Rattle) / 16370 (Solidity), failures = `0`.

| Category | Operation | Outcome | Rattle gas | Solidity gas | Delta (R - S) | Ratio (R / S) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Deployment | deploy X (token / ReferenceToken) | ok | 379379 | 340316 | +39063 | 1.1148x |
| Deployment | deploy Y (token_alt / ReferenceToken) | ok | 379612 | 340316 | +39296 | 1.1155x |
| Deployment | deploy P (pool / ReferencePool) | ok | 970638 | 713349 | +257289 | 1.3607x |
| Swaps | swapXForY(100, 906) -> 906 Y | ok | 73281 | 72520 | +761 | 1.0105x |
| Swaps | swapYForX(100, 9) -> 9 X | ok | 73290 | 72496 | +794 | 1.0110x |
| Swaps | swapXForY(2^80, 997) -> 997 Y | ok | 73281 | 72520 | +761 | 1.0105x |
| Swaps | swapXForY(2^80 - 1, 996) -> 996 Y | ok | 73389 | 72628 | +761 | 1.0105x |
| Reverts | swapXForY(100, 907) [revert: minOut] | revert | 29196 | 26769 | +2427 | 1.0907x |
| Reverts | swapXForY(100, 906) with 99 X approved [revert: allowance] | revert | 42946 | 42965 | -19 | 0.9996x |
| Reverts | swapYForX(1, 0) [revert: zero output] | revert | 29175 | 26719 | +2456 | 1.0919x |
| Transfers | X.transfer(b, 1000) | ok | 51410 | 51666 | -256 | 0.9950x |
| Transfers | X.approve(c, 500) | ok | 45860 | 46102 | -242 | 0.9948x |
| Transfers | X.transferFrom(b, a, 250) | ok | 40108 | 40344 | -236 | 0.9942x |
| Transfers | Y.transfer(b, 1000) | ok | 51410 | 51666 | -256 | 0.9950x |
| Transfers | Y.approve(c, 500) | ok | 45860 | 46102 | -242 | 0.9948x |
| Transfers | Y.transferFrom(b, a, 250) | ok | 40108 | 40344 | -236 | 0.9942x |
| Deposits | seed(1000, 10000) | ok | 183624 | 184950 | -1326 | 0.9928x |
| Deposits | addLiquidity(10, 11, 91) -> (11 X, 91 Y) | ok | 105313 | 101460 | +3853 | 1.0380x |
| Withdrawals | removeLiquidity(10, 11, 90) -> (11 X, 90 Y) | ok | 81070 | 77401 | +3669 | 1.0474x |
| Withdrawals | removeLiquidity(1000, 1100, 9095) -> (1100 X, 9095 Y) | ok | 68725 | 65790 | +2935 | 1.0446x |
