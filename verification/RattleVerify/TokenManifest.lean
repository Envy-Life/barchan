/-!
# The token's interface and plan (RFC 0008 stage 3)

The `abi.json`, the `endpoints` of `build.json` and the `EVM.json` plan of RFC 0007's primary
`token` crate, built from `main` at `3a8d8e7` with the bytes in `TokenBytes`. The binder parses
these texts and requires a schema 4 build's files to be equal to them as JSON, so a report for
the proved bytes cannot carry another interface or plan.

SHA-256 of the files: `abi.json` `20b213cf7a28dba17f4d579171986ea715f1ee49bc512bbbb093f0a50a3cb03a`, `EVM.json` `2f01d04379229b4bcefa306313e4ce87a9f27e1c6cecd609fb1a0e5370b60052`.
-/

namespace RattleVerify.TokenManifest

/-- RFC 0007's `token` `abi.json`. -/
def abi : String := r#"[
  {
    "type": "function",
    "name": "totalSupply",
    "stateMutability": "view",
    "inputs": [],
    "outputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ]
  },
  {
    "type": "function",
    "name": "balanceOf",
    "stateMutability": "view",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      }
    ],
    "outputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ]
  },
  {
    "type": "function",
    "name": "allowance",
    "stateMutability": "view",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      }
    ],
    "outputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ]
  },
  {
    "type": "function",
    "name": "transfer",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ],
    "outputs": [
      {
        "name": "",
        "type": "bool",
        "internalType": "bool"
      }
    ]
  },
  {
    "type": "function",
    "name": "approve",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ],
    "outputs": [
      {
        "name": "",
        "type": "bool",
        "internalType": "bool"
      }
    ]
  },
  {
    "type": "function",
    "name": "transferFrom",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ],
    "outputs": [
      {
        "name": "",
        "type": "bool",
        "internalType": "bool"
      }
    ]
  },
  {
    "type": "constructor",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ]
  },
  {
    "type": "event",
    "name": "Transfer",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address",
        "indexed": true
      },
      {
        "name": "",
        "type": "address",
        "internalType": "address",
        "indexed": true
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256",
        "indexed": false
      }
    ],
    "anonymous": false
  },
  {
    "type": "event",
    "name": "Approval",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address",
        "indexed": true
      },
      {
        "name": "",
        "type": "address",
        "internalType": "address",
        "indexed": true
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256",
        "indexed": false
      }
    ],
    "anonymous": false
  }
]"#

/-- The `endpoints` of that build's `build.json`. -/
def endpoints : String := r#"[
  {
    "name": "totalSupply",
    "signature": "totalSupply()",
    "selector": "0x18160ddd",
    "inputs": [],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  },
  {
    "name": "balanceOf",
    "signature": "balanceOf(address)",
    "selector": "0x70a08231",
    "inputs": [
      "address"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  },
  {
    "name": "allowance",
    "signature": "allowance(address,address)",
    "selector": "0xdd62ed3e",
    "inputs": [
      "address",
      "address"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  },
  {
    "name": "transfer",
    "signature": "transfer(address,uint256)",
    "selector": "0xa9059cbb",
    "inputs": [
      "address",
      "uint256"
    ],
    "outputs": [
      "bool"
    ],
    "mutability": "nonpayable",
    "source_item": null
  },
  {
    "name": "approve",
    "signature": "approve(address,uint256)",
    "selector": "0x095ea7b3",
    "inputs": [
      "address",
      "uint256"
    ],
    "outputs": [
      "bool"
    ],
    "mutability": "nonpayable",
    "source_item": null
  },
  {
    "name": "transferFrom",
    "signature": "transferFrom(address,address,uint256)",
    "selector": "0x23b872dd",
    "inputs": [
      "address",
      "address",
      "uint256"
    ],
    "outputs": [
      "bool"
    ],
    "mutability": "nonpayable",
    "source_item": null
  }
]"#

/-- RFC 0007's `token` `EVM.json`: the contract plan with roots 0, 1 and 2. -/
def plan : String := r#"{
  "version": 2,
  "kind": "contract",
  "items": [
    {
      "item": "move_balance",
      "params": [
        "uint256",
        "uint256",
        "uint256"
      ],
      "results": [
        "uint256",
        "uint256"
      ]
    },
    {
      "item": "spend",
      "params": [
        "uint256",
        "uint256"
      ],
      "results": [
        "uint256"
      ]
    }
  ],
  "state": [
    {
      "name": "supply",
      "root": 0,
      "keys": [],
      "type": "uint256"
    },
    {
      "name": "balances",
      "root": 1,
      "keys": [
        "address"
      ],
      "type": "uint256"
    },
    {
      "name": "allowances",
      "root": 2,
      "keys": [
        "address",
        "address"
      ],
      "type": "uint256"
    }
  ],
  "events": [
    {
      "name": "Transfer",
      "fields": [
        {
          "type": "address",
          "indexed": true
        },
        {
          "type": "address",
          "indexed": true
        },
        {
          "type": "uint256",
          "indexed": false
        }
      ]
    },
    {
      "name": "Approval",
      "fields": [
        {
          "type": "address",
          "indexed": true
        },
        {
          "type": "address",
          "indexed": true
        },
        {
          "type": "uint256",
          "indexed": false
        }
      ]
    }
  ],
  "constructor": {
    "inputs": [
      "address",
      "uint256"
    ],
    "steps": [
      {
        "require": {
          "ne": [
            "arg.0",
            "const.address.0"
          ]
        }
      },
      {
        "write": "supply",
        "keys": [],
        "value": "arg.1"
      },
      {
        "write": "balances",
        "keys": [
          "arg.0"
        ],
        "value": "arg.1"
      },
      {
        "emit": "Transfer",
        "args": [
          "const.address.0",
          "arg.0",
          "arg.1"
        ]
      }
    ]
  },
  "endpoints": [
    {
      "name": "totalSupply",
      "mutability": "view",
      "inputs": [],
      "steps": [
        {
          "read": "supply",
          "keys": []
        }
      ],
      "returns": [
        "step.0.0"
      ]
    },
    {
      "name": "balanceOf",
      "mutability": "view",
      "inputs": [
        "address"
      ],
      "steps": [
        {
          "read": "balances",
          "keys": [
            "arg.0"
          ]
        }
      ],
      "returns": [
        "step.0.0"
      ]
    },
    {
      "name": "allowance",
      "mutability": "view",
      "inputs": [
        "address",
        "address"
      ],
      "steps": [
        {
          "read": "allowances",
          "keys": [
            "arg.0",
            "arg.1"
          ]
        }
      ],
      "returns": [
        "step.0.0"
      ]
    },
    {
      "name": "transfer",
      "mutability": "nonpayable",
      "inputs": [
        "address",
        "uint256"
      ],
      "steps": [
        {
          "require": {
            "ne": [
              "arg.0",
              "const.address.0"
            ]
          }
        },
        {
          "require": {
            "ne": [
              "caller",
              "const.address.0"
            ]
          }
        },
        {
          "branch": {
            "eq": [
              "caller",
              "arg.0"
            ]
          },
          "then": [
            {
              "read": "balances",
              "keys": [
                "caller"
              ]
            },
            {
              "call": "spend",
              "args": [
                "step.3.0",
                "arg.1"
              ]
            }
          ],
          "else": [
            {
              "read": "balances",
              "keys": [
                "caller"
              ]
            },
            {
              "read": "balances",
              "keys": [
                "arg.0"
              ]
            },
            {
              "call": "move_balance",
              "args": [
                "step.5.0",
                "step.6.0",
                "arg.1"
              ]
            },
            {
              "write": "balances",
              "keys": [
                "caller"
              ],
              "value": "step.7.0"
            },
            {
              "write": "balances",
              "keys": [
                "arg.0"
              ],
              "value": "step.7.1"
            }
          ]
        },
        {
          "emit": "Transfer",
          "args": [
            "caller",
            "arg.0",
            "arg.1"
          ]
        }
      ],
      "returns": [
        "const.bool.1"
      ]
    },
    {
      "name": "approve",
      "mutability": "nonpayable",
      "inputs": [
        "address",
        "uint256"
      ],
      "steps": [
        {
          "require": {
            "ne": [
              "arg.0",
              "const.address.0"
            ]
          }
        },
        {
          "require": {
            "ne": [
              "caller",
              "const.address.0"
            ]
          }
        },
        {
          "write": "allowances",
          "keys": [
            "caller",
            "arg.0"
          ],
          "value": "arg.1"
        },
        {
          "emit": "Approval",
          "args": [
            "caller",
            "arg.0",
            "arg.1"
          ]
        }
      ],
      "returns": [
        "const.bool.1"
      ]
    },
    {
      "name": "transferFrom",
      "mutability": "nonpayable",
      "inputs": [
        "address",
        "address",
        "uint256"
      ],
      "steps": [
        {
          "require": {
            "ne": [
              "arg.0",
              "const.address.0"
            ]
          }
        },
        {
          "require": {
            "ne": [
              "arg.1",
              "const.address.0"
            ]
          }
        },
        {
          "read": "allowances",
          "keys": [
            "arg.0",
            "caller"
          ]
        },
        {
          "call": "spend",
          "args": [
            "step.2.0",
            "arg.2"
          ]
        },
        {
          "branch": {
            "eq": [
              "arg.0",
              "arg.1"
            ]
          },
          "then": [
            {
              "read": "balances",
              "keys": [
                "arg.0"
              ]
            },
            {
              "call": "spend",
              "args": [
                "step.5.0",
                "arg.2"
              ]
            }
          ],
          "else": [
            {
              "read": "balances",
              "keys": [
                "arg.0"
              ]
            },
            {
              "read": "balances",
              "keys": [
                "arg.1"
              ]
            },
            {
              "call": "move_balance",
              "args": [
                "step.7.0",
                "step.8.0",
                "arg.2"
              ]
            },
            {
              "write": "balances",
              "keys": [
                "arg.0"
              ],
              "value": "step.9.0"
            },
            {
              "write": "balances",
              "keys": [
                "arg.1"
              ],
              "value": "step.9.1"
            }
          ]
        },
        {
          "write": "allowances",
          "keys": [
            "arg.0",
            "caller"
          ],
          "value": "step.3.0"
        },
        {
          "emit": "Transfer",
          "args": [
            "arg.0",
            "arg.1",
            "arg.2"
          ]
        }
      ],
      "returns": [
        "const.bool.1"
      ]
    }
  ]
}"#

end RattleVerify.TokenManifest
