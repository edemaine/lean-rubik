module

public import Rubik.PackedFieldPerm
public import Rubik.NetworkWeightBitmap

/-! Scatter planes indexed by the ranks in a subset back into the full lane order.
Each layer moves a masked set of lanes by a single distance. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Rubik.Network Rubik.PackedDigits

/-- Move the selected bits upward and keep the other bits in place. -/
def shiftMasked (distance mask bits : Nat) : Nat :=
  forceNat (bits &&& mask) fun moving =>
    (bits ^^^ moving) ||| (moving <<< distance)

theorem shiftMasked_testBit (distance mask bits i : Nat) :
    (shiftMasked distance mask bits).testBit i =
      ((!mask.testBit i && bits.testBit i) ||
        (decide (distance ≤ i) && (bits.testBit (i - distance) && mask.testBit (i - distance)))) := by
  simp only [shiftMasked, forceNat_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    Nat.testBit_shiftLeft]
  cases mask.testBit i <;> cases bits.testBit i <;> rfl

/-- Apply the shifts in list order, evaluating the plane once after each shift. -/
def scatterPacked (layers : List (Nat × Nat)) (bits : Nat) : Nat :=
  forceNat bits fun data =>
    if data = 0 then 0
    else layers.foldl (fun plane (distance, mask) => forceNat (shiftMasked distance mask plane) id) data

/-- Transform each packed block separately. The input and output widths may differ. -/
def mapPackedBlocks (sourceWidth targetWidth : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, bits =>
    forceNat (f (bits % 2 ^ sourceWidth)) fun low =>
      forceNat (mapPackedBlocks sourceWidth targetWidth f n (bits >>> sourceWidth)) fun high =>
        appendBitmap targetWidth low high

theorem mapPackedBlocks_testBit {sourceWidth targetWidth count block i : Nat}
    (hblock : block < count) (hi : i < targetWidth) (f : Nat → Nat) (bits : Nat) :
    (mapPackedBlocks sourceWidth targetWidth f count bits).testBit (block * targetWidth + i) =
      (f ((bits >>> (block * sourceWidth)) % 2 ^ sourceWidth)).testBit i := by
  induction count generalizing block bits with
  | zero => exact (Nat.not_lt_zero _ hblock).elim
  | succ n ih =>
    simp only [mapPackedBlocks, forceNat_eq]
    cases block with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.shiftRight_zero]
      exact appendBitmap_testBit_low _ _ _ _ hi
    | succ block =>
      have h : block < n := Nat.lt_of_succ_lt_succ hblock
      have hout : targetWidth ≤ (block + 1) * targetWidth + i := by
        rw [Nat.succ_mul]
        omega
      rw [appendBitmap_testBit_high _ _ _ _ hout]
      rw [show (block + 1) * targetWidth + i - targetWidth = block * targetWidth + i by
        rw [Nat.succ_mul]
        omega]
      rw [ih h, ← Nat.shiftRight_add, Nat.succ_mul, Nat.add_comm sourceWidth]

end Rubik.Cube.Slotnet61.Lookahead
