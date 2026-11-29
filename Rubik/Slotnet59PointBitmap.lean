module

public import Rubik.Slotnet59PackedPoints
public import Rubik.Slotnet59RankBlocks
import Mathlib.Tactic

/-! Convert the last sparse checkpoint to ranked rows before the dense replay. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose TwoOptionNetwork

def addPackedPoint (contains : BitVec 48 → Bool) (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (bitmap : Nat) (b : BitVec 24) : Nat :=
  if b.cpop.toNat = 8 ∧ a &&& b = 0 ∧ contains (packGroups (a, b)) = true then
    bitmap ||| (2 ^ columnOrdinal a ha b)
  else bitmap

def pointBitmap (contains : BitVec 48 → Bool) (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (seconds : List (BitVec 24)) : Nat :=
  seconds.foldl (addPackedPoint contains a ha) 0

private theorem pointBitmap_marked (contains : BitVec 48 → Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (seconds : List (BitVec 24))
    (marked : (pointBitmap contains a ha seconds).testBit (columnOrdinal a ha b) = true) :
    contains (packGroups (a, b)) = true := by
  let lane := columnOrdinal a ha b
  have foldSound (seeds : List (BitVec 24)) (acc : Nat)
      (h : (seeds.foldl (addPackedPoint contains a ha) acc).testBit lane = true) :
      acc.testBit lane = true ∨ contains (packGroups (a, b)) = true := by
    induction seeds generalizing acc with
    | nil => exact .inl h
    | cons x rest ih =>
      obtain bit | member := ih _ h
      · unfold addPackedPoint at bit
        split at bit
        · rename_i valid
          rw [Nat.testBit_or, Bool.or_eq_true] at bit
          obtain old | inserted := bit
          · exact .inl old
          · have sameLane : columnOrdinal a ha x = columnOrdinal a ha b := by
              simpa only [lane, Nat.testBit_two_pow, decide_eq_true_eq] using inserted
            have sameMask := columnOrdinal_injective a x b ha valid.1 hb valid.2.1 hab sameLane
            exact .inr (sameMask ▸ valid.2.2)
        · exact .inl bit
      · exact .inr member
  simpa only [Nat.zero_testBit, Bool.false_eq_true, false_or] using foldSound seconds 0 marked

def RankBlock.checkPoints (block : RankBlock) (contains : BitVec 48 → Bool)
    (seconds : Array (List (BitVec 24))) : Bool :=
  (List.range block.rows.size).all fun offset =>
    let i := block.start + offset
    if i < rowCount then
      let a := unrankBits 24 8 i
      if ha : a.cpop.toNat = 8 then
        let claimed := block.bitmap i
        let support := pointBitmap contains a ha (seconds[offset]?.getD [])
        claimed &&& support == claimed
      else false
    else true

theorem RankBlock.sound_points (block : RankBlock) (contains : BitVec 48 → Bool)
    (seconds : Array (List (BitVec 24))) (stages : List OneTurnStage)
    (sound : PointSound contains stages) (checked : block.checkPoints contains seconds = true) :
    BitmapSound ((RankBlocks.leaf block).bitmap ∘ rowOrdinal) stages := by
  intro a b ha hb hab marked
  change (block.bitmap (rowOrdinal a)).testBit _ = true at marked
  by_cases below : block.start ≤ rowOrdinal a
  · by_cases upper : rowOrdinal a - block.start < block.rows.size
    · let offset := rowOrdinal a - block.start
      have index : block.start + offset = rowOrdinal a := by dsimp [offset]; omega
      have mask : unrankBits 24 8 (rowOrdinal a) = a := unrankBits_rankBits a ha
      have h := List.all_eq_true.mp checked offset (List.mem_range.mpr upper)
      dsimp only at h
      rw [index, ite_eq_left (rowOrdinal_lt a ha), mask, dite_eq_left ha] at h
      have bit := congrArg (fun n : Nat => n.testBit (columnOrdinal a ha b)) (beq_iff_eq.mp h)
      simp only [Nat.testBit_and, marked, Bool.true_and] at bit
      exact sound _ (pointBitmap_marked contains a b ha hb hab _ bit)
    · simp [RankBlock.bitmap, below, Array.getElem?_eq_none (Nat.le_of_not_gt upper)] at marked
  · simp [RankBlock.bitmap, below] at marked

theorem RankBlocks.sound_fork (cut : Nat) (left right : RankBlocks) (stages : List OneTurnStage)
    (hl : BitmapSound (left.bitmap ∘ rowOrdinal) stages)
    (hr : BitmapSound (right.bitmap ∘ rowOrdinal) stages) :
    BitmapSound ((RankBlocks.branch cut left right).bitmap ∘ rowOrdinal) stages := by
  intro a b ha hb hab marked
  change (if rowOrdinal a < cut then left.bitmap (rowOrdinal a) else
    right.bitmap (rowOrdinal a)).testBit _ = true at marked
  split at marked
  · exact hl a b ha hb hab marked
  · exact hr a b ha hb hab marked

end Rubik.Cube.Slotnet59
