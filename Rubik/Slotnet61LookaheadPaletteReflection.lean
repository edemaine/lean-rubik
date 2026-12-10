module

public import Rubik.Slotnet61LookaheadGroupedTailCheck

/-! Reflect the right-palette blocks about the midpoint of the palette ordering.
The four-of-eight masks are ordered by value, so complement sends rank i to 69 - i. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Rubik.PackedDigits

/-- Reverse the order of the low blocks, preserving the order inside each block. -/
def reverseBlocks (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, data =>
      forceNat ((data >>> (n * width)) % 2 ^ width) fun head =>
        forceNat (reverseBlocks width n data) fun tail =>
          head ||| (tail <<< width)

theorem reverseBlocks_bit {width count i x : Nat} (hi : i < count) (hx : x < width)
    (data : Nat) :
    (reverseBlocks width count data).testBit (i * width + x) =
      data.testBit ((count - 1 - i) * width + x) := by
  induction count generalizing i with
  | zero => omega
  | succ n ih =>
      simp only [reverseBlocks, forceNat_eq, Nat.testBit_or, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      cases i with
      | zero => simp [hx, Nat.not_le_of_gt hx, Nat.add_comm]
      | succ i =>
          have hi' : i < n := by omega
          simp only [Nat.succ_mul]
          rw [show i * width + width + x = (i * width + x) + width by omega]
          have hlo : ¬ (i * width + x + width < width) := by omega
          have hhi : width ≤ i * width + x + width := by omega
          simp only [hlo, hhi, decide_false, decide_true, Bool.false_and, Bool.true_and,
            Bool.false_or, Nat.add_sub_cancel]
          rw [ih hi', show n - (i + 1) = n - 1 - i by omega]

/-- Append the same blocks in reverse order. The input supplies the first half. -/
def reflectBlocks (width count data : Nat) : Nat :=
  forceNat (data % 2 ^ (count * width)) fun low =>
    low ||| (reverseBlocks width count low <<< (count * width))

theorem reflectBlocks_bit {width count i x : Nat} (hi : i < 2 * count)
    (hx : x < width) (data : Nat) :
    (reflectBlocks width count data).testBit (i * width + x) =
      data.testBit ((min i (2 * count - 1 - i)) * width + x) := by
  unfold reflectBlocks
  simp only [forceNat_eq, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hl : i < count
  · have hb : i * width + x < count * width :=
      (Nat.add_lt_add_left hx _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hl)
    have hm : i ≤ 2 * count - 1 - i := by omega
    simp [hb, Nat.not_le_of_gt hb, min_eq_left hm]
  · have hb : count * width ≤ i * width + x :=
      (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hl)).trans (Nat.le_add_right ..)
    have hm : 2 * count - 1 - i ≤ i := by omega
    have hr : i - count < count := by omega
    have hindex : i * width + x - count * width = (i - count) * width + x := by
      rw [Nat.sub_mul, Nat.sub_add_comm (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hl))]
    simp only [Nat.not_lt_of_ge hb, hb, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.false_or, hindex, min_eq_right hm]
    rw [reverseBlocks_bit hr hx]
    rw [show count - 1 - (i - count) = 2 * count - 1 - i by omega]
    have hbit : (2 * count - 1 - i) * width + x < count * width :=
      (Nat.add_lt_add_left hx _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega))
    simp [Nat.testBit_mod_two_pow, hbit]

namespace GroupedTail

/-- Splitter counts are independent of the two finishers. -/
theorem Bank.prefixBranchCount (b : Bank) (left right : List Nat) {i : Nat} (hi : i < 16)
    (flip : Bool) :
    packetBranchCount secondPacketSize ((b.acts left right)[i]?.getD 0) flip =
      packetBranchCount secondPacketSize (b.prefix[i]?.getD 0) flip := by
  simp only [Bank.acts, List.append_assoc,
    List.getElem?_append_left (hi.trans_eq b.prefix_length.symm)]

theorem Bank.actsPrefixCount_eq (b : Bank) (left right otherLeft otherRight : List Nat)
    {i : Nat} (hi : i < 16) (flip : Bool) :
    packetBranchCount secondPacketSize ((b.acts left right)[i]?.getD 0) flip =
      packetBranchCount secondPacketSize ((b.acts otherLeft otherRight)[i]?.getD 0) flip :=
  (b.prefixBranchCount left right hi flip).trans
    (b.prefixBranchCount otherLeft otherRight hi flip).symm

end GroupedTail

end Rubik.Cube.Slotnet61.Lookahead
