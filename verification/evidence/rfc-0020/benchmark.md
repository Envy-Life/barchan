# RFC 0020 Equivalent-Work Gas Benchmark

- **solc:** `0.8.30+commit.73712a01` (`evmVersion: cancun`, `optimizer: false`)
- **Anvil:** `1.5.1` (chain id `31337`)

## Contract Bytecode and Deployment Gas

| Contract | Implementation | Creation (bytes) | Runtime (bytes) | Deploy gas | Creation SHA-256 | Runtime SHA-256 |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `pool` | rattle | 5212 | 5101 | 1201845 | `31c3ad2fc536a19191dfa93f6c0050eac4106066780254e92e5a2a7b5ca7cd46` | `49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3` |
| `token` | rattle | 1602 | 1462 | 418029 | `c901430d72695b48ceacdd61933ce3fe5adeb729c0034877bf6de57b86041038` | `f342f14a0cca63f36b62c22b24b91238dfe9829e71e5db182c86f1446a4c67ee` |
| `token_alt` | rattle | 1604 | 1463 | 418262 | `a4fe48efbbdb97ace88b09735ed91243cc00edd465d521cd1eaf58e9647f918c` | `146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881` |
| `ReferencePool` | solidity | 5703 | 5183 | 1224965 | `506059f364878e94bc25733156ea4cd8dddb67e8483435a60fe20be863f75600` | `b1b092a22633e309aef1961bc2658e14aee35e6e5301e2036de499a231dd3c23` |
| `ReferenceToken` | solidity | 2868 | 2324 | 611099 | `c4fc7010841ffcac13b01f24ac0f23ffe95edab836b1a54cadf0f79a6c36002e` | `c342bf0b5ba3ceaed8ad021d9783c1deca4f6ed2c43ba5cd2c385baa60f75b0d` |

## Comparison 1: Rattle Pool vs Solidity ReferencePool (Same Rattle Tokens)

Rattle pool vs Solidity ReferencePool over the same Rattle tokens (token and token_alt)

Equivalence gate: 83 steps compared, addresses matched = `true`, calldata matched = `true`, outcomes matched = `true`, model checks passed = 16476 (Rattle) / 16436 (Solidity), failures = `0`.

| Category | Operation | Outcome | Rattle gas | Solidity gas | Delta (R - S) | Ratio (R / S) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Deployment | deploy X (token / ReferenceToken) | ok | 418029 | 418029 | +0 | 1.0000x |
| Deployment | deploy Y (token_alt / ReferenceToken) | ok | 418262 | 418262 | +0 | 1.0000x |
| Deployment | deploy P (pool / ReferencePool) | ok | 1201845 | 1224965 | -23120 | 0.9811x |
| Swaps | swapXForY(100, 906) -> 906 Y | ok | 74461 | 75509 | -1048 | 0.9861x |
| Swaps | swapYForX(100, 9) -> 9 X | ok | 74470 | 75485 | -1015 | 0.9866x |
| Swaps | swapXForY(2^80, 997) -> 997 Y | ok | 74461 | 75509 | -1048 | 0.9861x |
| Swaps | swapXForY(2^80 - 1, 996) -> 996 Y | ok | 74569 | 75617 | -1048 | 0.9861x |
| Reverts | swapXForY(100, 907) [revert: minOut] | revert | 30201 | 28029 | +2172 | 1.0775x |
| Reverts | swapXForY(100, 906) with 99 X approved [revert: allowance] | revert | 43998 | 45267 | -1269 | 0.9720x |
| Reverts | swapYForX(1, 0) [revert: zero output] | revert | 30180 | 27979 | +2201 | 1.0787x |
| Transfers | X.transfer(b, 1000) | ok | 51469 | 51469 | +0 | 1.0000x |
| Transfers | X.approve(c, 500) | ok | 45888 | 45888 | +0 | 1.0000x |
| Transfers | X.transferFrom(b, a, 250) | ok | 40235 | 40235 | +0 | 1.0000x |
| Transfers | Y.transfer(b, 1000) | ok | 51469 | 51469 | +0 | 1.0000x |
| Transfers | Y.approve(c, 500) | ok | 45888 | 45888 | +0 | 1.0000x |
| Transfers | Y.transferFrom(b, a, 250) | ok | 40235 | 40235 | +0 | 1.0000x |
| Deposits | seed(1000, 10000) | ok | 183918 | 187089 | -3171 | 0.9831x |
| Deposits | addLiquidity(10, 11, 91) -> (11 X, 91 Y) | ok | 107112 | 105377 | +1735 | 1.0165x |
| Withdrawals | removeLiquidity(10, 11, 90) -> (11 X, 90 Y) | ok | 83317 | 80190 | +3127 | 1.0390x |
| Withdrawals | removeLiquidity(1000, 1100, 9095) -> (1100 X, 9095 Y) | ok | 70523 | 68021 | +2502 | 1.0368x |

## Comparison 2: Full Rattle Deployment vs Full Solidity Deployment

Full Rattle deployment (pool, token, token_alt) vs full Solidity deployment (ReferencePool, ReferenceToken)

Equivalence gate: 83 steps compared, addresses matched = `true`, calldata matched = `true`, outcomes matched = `true`, model checks passed = 16476 (Rattle) / 16370 (Solidity), failures = `0`.

| Category | Operation | Outcome | Rattle gas | Solidity gas | Delta (R - S) | Ratio (R / S) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Deployment | deploy X (token / ReferenceToken) | ok | 418029 | 611099 | -193070 | 0.6841x |
| Deployment | deploy Y (token_alt / ReferenceToken) | ok | 418262 | 611099 | -192837 | 0.6844x |
| Deployment | deploy P (pool / ReferencePool) | ok | 1201845 | 1224965 | -23120 | 0.9811x |
| Swaps | swapXForY(100, 906) -> 906 Y | ok | 74461 | 77291 | -2830 | 0.9634x |
| Swaps | swapYForX(100, 9) -> 9 X | ok | 74470 | 77267 | -2797 | 0.9638x |
| Swaps | swapXForY(2^80, 997) -> 997 Y | ok | 74461 | 77291 | -2830 | 0.9634x |
| Swaps | swapXForY(2^80 - 1, 996) -> 996 Y | ok | 74569 | 77399 | -2830 | 0.9634x |
| Reverts | swapXForY(100, 907) [revert: minOut] | revert | 30201 | 28029 | +2172 | 1.0775x |
| Reverts | swapXForY(100, 906) with 99 X approved [revert: allowance] | revert | 43998 | 45520 | -1522 | 0.9666x |
| Reverts | swapYForX(1, 0) [revert: zero output] | revert | 30180 | 27979 | +2201 | 1.0787x |
| Transfers | X.transfer(b, 1000) | ok | 51469 | 52325 | -856 | 0.9836x |
| Transfers | X.approve(c, 500) | ok | 45888 | 46698 | -810 | 0.9827x |
| Transfers | X.transferFrom(b, a, 250) | ok | 40235 | 41161 | -926 | 0.9775x |
| Transfers | Y.transfer(b, 1000) | ok | 51469 | 52325 | -856 | 0.9836x |
| Transfers | Y.approve(c, 500) | ok | 45888 | 46698 | -810 | 0.9827x |
| Transfers | Y.transferFrom(b, a, 250) | ok | 40235 | 41161 | -926 | 0.9775x |
| Deposits | seed(1000, 10000) | ok | 183918 | 188941 | -5023 | 0.9734x |
| Deposits | addLiquidity(10, 11, 91) -> (11 X, 91 Y) | ok | 107112 | 107229 | -117 | 0.9989x |
| Withdrawals | removeLiquidity(10, 11, 90) -> (11 X, 90 Y) | ok | 83317 | 81902 | +1415 | 1.0173x |
| Withdrawals | removeLiquidity(1000, 1100, 9095) -> (1100 X, 9095 Y) | ok | 70523 | 69391 | +1132 | 1.0163x |
