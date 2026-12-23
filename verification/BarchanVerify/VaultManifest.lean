/-!
# The vault's manifest (RFC 0033)

`EVM.json`, `abi.json` and `build.json`'s endpoint list for the proved `rattle/examples/vault`
build, as `bindVault` compares them. The runtime and creation bytes are what the theorems are about;
these texts only keep a report from naming an interface or a storage plan the theorems do not cover.
-/

namespace BarchanVerify.VaultManifest

/-- The nine endpoints, as `build.json` lists them. -/
def endpoints : String := r#"[
  {
    "name": "deposit",
    "signature": "deposit(uint256,address)",
    "selector": "0x6e553f65",
    "inputs": [
      "uint256",
      "address"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "nonpayable",
    "source_item": null
  },
  {
    "name": "redeem",
    "signature": "redeem(uint256,address,address)",
    "selector": "0xba087652",
    "inputs": [
      "uint256",
      "address",
      "address"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "nonpayable",
    "source_item": null
  },
  {
    "name": "donate",
    "signature": "donate(uint256)",
    "selector": "0xf14faf6f",
    "inputs": [
      "uint256"
    ],
    "outputs": [],
    "mutability": "nonpayable",
    "source_item": {
      "item": "vault::increase",
      "item_id": "102214035216823237"
    }
  },
  {
    "name": "asset",
    "signature": "asset()",
    "selector": "0x38d52e0f",
    "inputs": [],
    "outputs": [
      "address"
    ],
    "mutability": "view",
    "source_item": null
  },
  {
    "name": "totalAssets",
    "signature": "totalAssets()",
    "selector": "0x01e1d114",
    "inputs": [],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  },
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
    "name": "convertToShares",
    "signature": "convertToShares(uint256)",
    "selector": "0xc6e6f592",
    "inputs": [
      "uint256"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  },
  {
    "name": "convertToAssets",
    "signature": "convertToAssets(uint256)",
    "selector": "0x07a2d13a",
    "inputs": [
      "uint256"
    ],
    "outputs": [
      "uint256"
    ],
    "mutability": "view",
    "source_item": null
  }
]"#

/-- `abi.json`. -/
def abi : String := r#"[
  {
    "type": "function",
    "name": "deposit",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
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
    "name": "redeem",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      },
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
    "name": "donate",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
      }
    ],
    "outputs": []
  },
  {
    "type": "function",
    "name": "asset",
    "stateMutability": "view",
    "inputs": [],
    "outputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      }
    ]
  },
  {
    "type": "function",
    "name": "totalAssets",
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
    "name": "convertToShares",
    "stateMutability": "view",
    "inputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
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
    "name": "convertToAssets",
    "stateMutability": "view",
    "inputs": [
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256"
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
    "type": "constructor",
    "stateMutability": "nonpayable",
    "inputs": [
      {
        "name": "",
        "type": "address",
        "internalType": "address"
      }
    ]
  },
  {
    "type": "event",
    "name": "Deposit",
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
    "name": "Withdraw",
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
        "type": "address",
        "internalType": "address",
        "indexed": true
      },
      {
        "name": "",
        "type": "uint256",
        "internalType": "uint256",
        "indexed": false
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
    "name": "Donate",
    "inputs": [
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

/-- `EVM.json`: the contract plan with the asset at root 0, the totals at 1 and 2, the shares at 3. -/
def plan : String := r#"{
  "version": 2,
  "kind": "contract",
  "items": [
    {
      "item": "conversion_terms",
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
      "item": "floor",
      "params": [
        "uint256",
        "uint256",
        "uint256",
        "uint256"
      ],
      "results": [
        "uint256"
      ]
    },
    {
      "item": "increase",
      "params": [
        "uint256",
        "uint256"
      ],
      "results": [
        "uint256"
      ]
    },
    {
      "item": "decrease",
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
      "name": "asset",
      "root": 0,
      "keys": [],
      "type": "address"
    },
    {
      "name": "totalAssets",
      "root": 1,
      "keys": [],
      "type": "uint256"
    },
    {
      "name": "totalSupply",
      "root": 2,
      "keys": [],
      "type": "uint256"
    },
    {
      "name": "balanceOf",
      "root": 3,
      "keys": [
        "address"
      ],
      "type": "uint256"
    }
  ],
  "events": [
    {
      "name": "Deposit",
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
        },
        {
          "type": "uint256",
          "indexed": false
        }
      ]
    },
    {
      "name": "Withdraw",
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
          "type": "address",
          "indexed": true
        },
        {
          "type": "uint256",
          "indexed": false
        },
        {
          "type": "uint256",
          "indexed": false
        }
      ]
    },
    {
      "name": "Donate",
      "fields": [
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
  "externs": [
    {
      "name": "transfer",
      "params": [
        "address",
        "uint256"
      ],
      "results": [
        "bool"
      ]
    },
    {
      "name": "transferFrom",
      "params": [
        "address",
        "address",
        "uint256"
      ],
      "results": [
        "bool"
      ]
    }
  ],
  "constructor": {
    "inputs": [
      "address"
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
        "write": "asset",
        "keys": [],
        "value": "arg.0"
      }
    ]
  },
  "endpoints": [
    {
      "name": "deposit",
      "mutability": "nonpayable",
      "inputs": [
        "uint256",
        "address"
      ],
      "steps": [
        {
          "require": {
            "ne": [
              "arg.1",
              "const.address.0"
            ]
          }
        },
        {
          "read": "asset",
          "keys": []
        },
        {
          "extern": "transferFrom",
          "target": "step.1.0",
          "args": [
            "caller",
            "this",
            "arg.0"
          ]
        },
        {
          "require": {
            "eq": [
              "step.2.0",
              "const.bool.1"
            ]
          }
        },
        {
          "read": "totalAssets",
          "keys": []
        },
        {
          "read": "totalSupply",
          "keys": []
        },
        {
          "call": "conversion_terms",
          "args": [
            "arg.0",
            "step.5.0",
            "step.4.0"
          ]
        },
        {
          "divmod": [
            "step.6.0",
            "step.6.1"
          ]
        },
        {
          "call": "floor",
          "args": [
            "step.6.0",
            "step.6.1",
            "step.7.0",
            "step.7.1"
          ]
        },
        {
          "require": {
            "ne": [
              "step.8.0",
              "const.uint256.0"
            ]
          }
        },
        {
          "call": "increase",
          "args": [
            "step.4.0",
            "arg.0"
          ]
        },
        {
          "call": "increase",
          "args": [
            "step.5.0",
            "step.8.0"
          ]
        },
        {
          "read": "balanceOf",
          "keys": [
            "arg.1"
          ]
        },
        {
          "call": "increase",
          "args": [
            "step.12.0",
            "step.8.0"
          ]
        },
        {
          "write": "totalAssets",
          "keys": [],
          "value": "step.10.0"
        },
        {
          "write": "totalSupply",
          "keys": [],
          "value": "step.11.0"
        },
        {
          "write": "balanceOf",
          "keys": [
            "arg.1"
          ],
          "value": "step.13.0"
        },
        {
          "emit": "Deposit",
          "args": [
            "caller",
            "arg.1",
            "arg.0",
            "step.8.0"
          ]
        }
      ],
      "returns": [
        "step.8.0"
      ]
    },
    {
      "name": "redeem",
      "mutability": "nonpayable",
      "inputs": [
        "uint256",
        "address",
        "address"
      ],
      "steps": [
        {
          "require": {
            "eq": [
              "arg.2",
              "caller"
            ]
          }
        },
        {
          "read": "totalAssets",
          "keys": []
        },
        {
          "read": "totalSupply",
          "keys": []
        },
        {
          "read": "balanceOf",
          "keys": [
            "caller"
          ]
        },
        {
          "call": "conversion_terms",
          "args": [
            "arg.0",
            "step.1.0",
            "step.2.0"
          ]
        },
        {
          "divmod": [
            "step.4.0",
            "step.4.1"
          ]
        },
        {
          "call": "floor",
          "args": [
            "step.4.0",
            "step.4.1",
            "step.5.0",
            "step.5.1"
          ]
        },
        {
          "call": "decrease",
          "args": [
            "step.3.0",
            "arg.0"
          ]
        },
        {
          "call": "decrease",
          "args": [
            "step.2.0",
            "arg.0"
          ]
        },
        {
          "call": "decrease",
          "args": [
            "step.1.0",
            "step.6.0"
          ]
        },
        {
          "write": "totalAssets",
          "keys": [],
          "value": "step.9.0"
        },
        {
          "write": "totalSupply",
          "keys": [],
          "value": "step.8.0"
        },
        {
          "write": "balanceOf",
          "keys": [
            "caller"
          ],
          "value": "step.7.0"
        },
        {
          "read": "asset",
          "keys": []
        },
        {
          "extern": "transfer",
          "target": "step.13.0",
          "args": [
            "arg.1",
            "step.6.0"
          ]
        },
        {
          "require": {
            "eq": [
              "step.14.0",
              "const.bool.1"
            ]
          }
        },
        {
          "emit": "Withdraw",
          "args": [
            "caller",
            "arg.1",
            "caller",
            "step.6.0",
            "arg.0"
          ]
        }
      ],
      "returns": [
        "step.6.0"
      ]
    },
    {
      "name": "donate",
      "mutability": "nonpayable",
      "inputs": [
        "uint256"
      ],
      "steps": [
        {
          "read": "asset",
          "keys": []
        },
        {
          "extern": "transferFrom",
          "target": "step.0.0",
          "args": [
            "caller",
            "this",
            "arg.0"
          ]
        },
        {
          "require": {
            "eq": [
              "step.1.0",
              "const.bool.1"
            ]
          }
        },
        {
          "read": "totalSupply",
          "keys": []
        },
        {
          "require": {
            "ne": [
              "step.3.0",
              "const.uint256.0"
            ]
          }
        },
        {
          "read": "totalAssets",
          "keys": []
        },
        {
          "call": "increase",
          "args": [
            "step.5.0",
            "arg.0"
          ]
        },
        {
          "write": "totalAssets",
          "keys": [],
          "value": "step.6.0"
        },
        {
          "emit": "Donate",
          "args": [
            "caller",
            "arg.0"
          ]
        }
      ],
      "returns": []
    },
    {
      "name": "asset",
      "mutability": "view",
      "inputs": [],
      "steps": [
        {
          "read": "asset",
          "keys": []
        }
      ],
      "returns": [
        "step.0.0"
      ]
    },
    {
      "name": "totalAssets",
      "mutability": "view",
      "inputs": [],
      "steps": [
        {
          "read": "totalAssets",
          "keys": []
        }
      ],
      "returns": [
        "step.0.0"
      ]
    },
    {
      "name": "totalSupply",
      "mutability": "view",
      "inputs": [],
      "steps": [
        {
          "read": "totalSupply",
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
          "read": "balanceOf",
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
      "name": "convertToShares",
      "mutability": "view",
      "inputs": [
        "uint256"
      ],
      "steps": [
        {
          "read": "totalAssets",
          "keys": []
        },
        {
          "read": "totalSupply",
          "keys": []
        },
        {
          "call": "conversion_terms",
          "args": [
            "arg.0",
            "step.1.0",
            "step.0.0"
          ]
        },
        {
          "divmod": [
            "step.2.0",
            "step.2.1"
          ]
        },
        {
          "call": "floor",
          "args": [
            "step.2.0",
            "step.2.1",
            "step.3.0",
            "step.3.1"
          ]
        }
      ],
      "returns": [
        "step.4.0"
      ]
    },
    {
      "name": "convertToAssets",
      "mutability": "view",
      "inputs": [
        "uint256"
      ],
      "steps": [
        {
          "read": "totalAssets",
          "keys": []
        },
        {
          "read": "totalSupply",
          "keys": []
        },
        {
          "call": "conversion_terms",
          "args": [
            "arg.0",
            "step.0.0",
            "step.1.0"
          ]
        },
        {
          "divmod": [
            "step.2.0",
            "step.2.1"
          ]
        },
        {
          "call": "floor",
          "args": [
            "step.2.0",
            "step.2.1",
            "step.3.0",
            "step.3.1"
          ]
        }
      ],
      "returns": [
        "step.4.0"
      ]
    }
  ]
}"#

end BarchanVerify.VaultManifest
