// RFC 0006: exercises the Anvil transaction tools and `layout::MAP_SLOT_YUL` in `tests/stateful.rs`.
// Creation reverts on call value. A call stores its first calldata word in the caller's entry of the
// mapping at root 7, logs it with the caller as topic 1, and then reverts if the word is zero: a late revert
// after a write and a log.
object "Probe" {
    code {
        if callvalue() { revert(0, 0) }
        datacopy(0, dataoffset("Runtime"), datasize("Runtime"))
        return(0, datasize("Runtime"))
    }
    object "Runtime" {
        code {
            let v := calldataload(0)
            sstore(map_slot(caller(), 7), v)
            mstore(0, v)
            log2(0, 32, 0x50726f6265, caller())
            if iszero(v) { revert(0, 0) }
            return(0, 0)

            __MAP_SLOT__
        }
    }
}
