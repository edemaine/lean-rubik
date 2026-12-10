module

public import Rubik.PackedFieldPerm

/-! Scatter planes indexed by the ranks in a subset back into the full lane order.
Each layer moves a masked set of lanes by a single distance. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Rubik.PackedDigits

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

end Rubik.Cube.Slotnet61.Lookahead
