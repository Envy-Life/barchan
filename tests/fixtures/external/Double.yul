// RFC 0018: a hand-written token-like callee for tests/external.rs. It ignores the selector, records the call in
// storage, logs it, then answers as slot 0 (the mode) says. Only mode 0 is one canonical ABI `true` word.
object "Double" {
    code {
        datacopy(0, dataoffset("Runtime"), datasize("Runtime"))
        return(0, datasize("Runtime"))
    }
    object "Runtime" {
        code {
            // The number of calls, the caller, the selector, the calldata size and the first three argument words.
            sstore(1, add(sload(1), 1))
            sstore(2, caller())
            sstore(3, shr(224, calldataload(0)))
            sstore(4, calldatasize())
            sstore(5, calldataload(4))
            sstore(6, calldataload(36))
            sstore(7, calldataload(68))
            log1(0, 0, 0xca11)
            switch sload(0)
            // One true word.
            case 0 { mstore(0, 1) return(0, 32) }
            // One false word.
            case 1 { mstore(0, 0) return(0, 32) }
            // No return data.
            case 2 { return(0, 0) }
            // 31 bytes.
            case 3 { mstore(0, 1) return(0, 31) }
            // Two words: true, then the caller's address.
            case 4 { mstore(0, 1) mstore(32, caller()) return(0, 64) }
            // A dirty bool.
            case 5 { mstore(0, 2) return(0, 32) }
            // A revert whose data is a true word.
            case 6 { mstore(0, 1) revert(0, 32) }
            // Two words: true, then an address with bit 160 set.
            case 7 { mstore(0, 1) mstore(32, or(caller(), shl(160, 1))) return(0, 64) }
            // 33 bytes: a true word and one more byte.
            case 8 { mstore(0, 1) mstore(32, 0) return(0, 33) }
            default { invalid() }
        }
    }
}
