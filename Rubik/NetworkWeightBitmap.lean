module

public import Init.Data.BitVec.Lemmas
import Mathlib.Tactic

/-! Packed truth tables for the Hamming weight of a binary network input. -/

@[expose] public section

namespace Rubik.Network

/-- Append a bitmap above the first `width` bits of a lower bitmap. -/
def appendBitmap (width lower upper : Nat) : Nat :=
  (lower % (1 <<< width)) ||| (upper <<< width)

private theorem one_shiftLeft (width : Nat) : (1 : Nat) <<< width = 2 ^ width := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem appendBitmap_testBit_low (width lower upper i : Nat) (h : i < width) :
    (appendBitmap width lower upper).testBit i = lower.testBit i := by
  simp [appendBitmap, one_shiftLeft, Nat.testBit_shiftLeft, h, Nat.not_le.mpr h]

theorem appendBitmap_testBit_high (width lower upper i : Nat) (h : width ≤ i) :
    (appendBitmap width lower upper).testBit i = upper.testBit (i - width) := by
  simp [appendBitmap, one_shiftLeft, Nat.testBit_shiftLeft, h, Nat.not_lt.mpr h]

/-- One bitmap per possible weight, built together so each narrower table is shared. -/
def weightBitmaps : Nat → Array Nat
  | 0 => #[1]
  | width + 1 =>
    let previous := weightBitmaps width
    Array.ofFn fun k : Fin (width + 2) =>
      appendBitmap (1 <<< width) (previous[k.val]?.getD 0)
        (if k.val = 0 then 0 else previous[k.val - 1]?.getD 0)

def weightBitmap (width weight : Nat) : Nat := (weightBitmaps width)[weight]?.getD 0

theorem weightBitmap_testBit (width weight : Nat) (x : BitVec width) :
    (weightBitmap width weight).testBit x.toNat = decide (x.cpop.toNat = weight) := by
  induction width generalizing weight with
  | zero =>
    have hx : x = 0 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp x.isLt)
    subst x
    cases weight <;> simp [weightBitmap, weightBitmaps]
  | succ width ih =>
    by_cases hk : weight < width + 2
    · have hrow : weightBitmap (width + 1) weight = appendBitmap (1 <<< width)
          (weightBitmap width weight)
          (if weight = 0 then 0 else weightBitmap width (weight - 1)) := by
        simp only [weightBitmap, weightBitmaps, Array.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
      let lo := x.setWidth width
      let bit := x.msb
      have hx : x = BitVec.cons bit lo := (BitVec.cons_msb_setWidth x).symm
      rw [hrow, hx, BitVec.toNat_cons', BitVec.toNat_cpop_cons]
      cases bit with
      | false =>
        simp only [Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add]
        rw [appendBitmap_testBit_low _ _ _ _ (by simpa only [one_shiftLeft] using lo.isLt), ih]
      | true =>
        simp only [Bool.toNat_true]
        rw [appendBitmap_testBit_high _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        cases weight with
        | zero => simp
        | succ weight =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, ih, Nat.add_comm 1,
            Nat.add_one, Nat.succ.injEq]
    · have hc := BitVec.toNat_cpop_le x
      have hne : x.cpop.toNat ≠ weight := by omega
      simp only [weightBitmap, weightBitmaps, Array.getElem?_ofFn, dite_eq_right hk, Option.getD_none,
        Nat.zero_testBit, hne, decide_false]

end Rubik.Network
