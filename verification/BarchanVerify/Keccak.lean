/-!
# Keccak-256, for execution only

The Ethereum hash (original Keccak padding `0x01 … 0x80`, not SHA-3's `0x06`), with rate 136 bytes and
a 32-byte output. No theorem uses this definition: the machine takes the hash as `Call.keccak`, and every
theorem quantifies over it. This implementation instantiates that parameter when `barchan-verify` runs the
model against Anvil, so a wrong implementation shows up as a disagreement there, never as a false proof.

Reference: https://keccak.team/keccak_specs_summary.html.
-/

namespace BarchanVerify.Keccak

private def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets `r[x + 5y]`. -/
private def rotations : Array UInt64 := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

private def rotl (w r : UInt64) : UInt64 :=
  if r = 0 then w else (w <<< r) ||| (w >>> (64 - r))

private def lane (a : Array UInt64) (x y : Nat) : UInt64 := a[x % 5 + 5 * (y % 5)]!

private def round (a : Array UInt64) (rc : UInt64) : Array UInt64 := Id.run do
  -- θ
  let c := (List.range 5).toArray.map fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).toArray.map fun x => c[(x + 4) % 5]! ^^^ rotl c[(x + 1) % 5]! 1
  let a := (List.range 25).toArray.map fun i => a[i]! ^^^ d[i % 5]!
  -- ρ and π: B[y, 2x + 3y] = rot(A[x, y], r[x, y])
  let mut b : Array UInt64 := Array.replicate 25 0
  for x in [0:5] do
    for y in [0:5] do
      b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl (lane a x y) rotations[x + 5 * y]!)
  -- χ
  let a := (List.range 25).toArray.map fun i =>
    let x := i % 5
    let y := i / 5
    lane b x y ^^^ ((~~~ lane b (x + 1) y) &&& lane b (x + 2) y)
  -- ι
  return a.set! 0 (a[0]! ^^^ rc)

private def permute (a : Array UInt64) : Array UInt64 :=
  roundConstants.foldl round a

/-- The little-endian 64-bit word at byte `i` of `bs`. -/
private def word64 (bs : Array UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun k acc => (acc <<< 8) ||| (bs[i + k]!).toUInt64) 0

/-- The padded message: append `0x01`, zeros, and set the high bit of the block's last byte. -/
private def pad (msg : List UInt8) : Array UInt8 :=
  let n := msg.length
  let total := (n / 136 + 1) * 136
  let bs := (msg.toArray ++ Array.replicate (total - n) 0).set! n 0x01
  bs.set! (total - 1) (bs[total - 1]! ||| 0x80)

/-- Keccak-256 of `msg`: 32 bytes, as the `KECCAK256` opcode returns them. -/
def keccak256 (msg : List UInt8) : List UInt8 := Id.run do
  let bs := pad msg
  let mut st : Array UInt64 := Array.replicate 25 0
  for blk in [0:bs.size / 136] do
    for i in [0:17] do
      st := st.set! i (st[i]! ^^^ word64 bs (136 * blk + 8 * i))
    st := permute st
  let mut out : List UInt8 := []
  for i in [0:4] do
    for k in [0:8] do
      out := out ++ [((st[i]! >>> (8 * k).toUInt64) &&& 0xff).toUInt8]
  return out

end BarchanVerify.Keccak
