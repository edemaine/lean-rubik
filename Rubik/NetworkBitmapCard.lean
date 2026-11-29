module

public import Rubik.NetworkBitmap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card

/-! Count the set bits in a bitmap by splitting it into halves.
Empty halves require no scan. -/

@[expose] public section

namespace Rubik.Network

/-- Count the marked indices below `2 ^ width`. -/
def bitmapCard : Nat → Nat → Nat
  | 0, bits => (bits.testBit 0).toNat
  | width + 1, bits =>
    if bits = 0 then 0
    else
      let half := 2 ^ width
      bitmapCard width (bits % (1 <<< half)) + bitmapCard width (bits >>> half)

theorem bitmapCard_eq_sum (width bits : Nat) :
    bitmapCard width bits = ∑ i ∈ Finset.range (2 ^ width), (bits.testBit i).toNat := by
  induction width generalizing bits with
  | zero => simp [bitmapCard]
  | succ width ih =>
    by_cases hzero : bits = 0
    · simp [bitmapCard, hzero]
    · rw [bitmapCard, ite_eq_right hzero]
      simp only [ih, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_shiftRight]
      rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hi]

/-- The count can be used as an ordinary finite-set cardinality. -/
theorem bitmapCard_eq_card (width bits : Nat) :
    bitmapCard width bits = (Finset.univ.filter fun i : Fin (2 ^ width) =>
      bits.testBit i.val).card := by
  rw [bitmapCard_eq_sum, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (bits.testBit i).toNat)]
  apply Finset.sum_congr rfl
  intro i _
  cases bits.testBit i.val <;> rfl

end Rubik.Network
