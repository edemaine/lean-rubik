module

public import Rubik.Slotnet59PackedWindows
import Mathlib.Tactic

/-! Independently check the chunks of a checkpoint. A missing chunk carries
no reachability information, so sparse and dense stages can use the same
representation. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

/-- Encode a row with a small number of marked columns. -/
def bitmapFromIndices (indices : List Nat) : Nat :=
  indices.foldl (fun bits i => bits ||| (1 <<< i)) 0

structure RankBlock where
  start : Nat
  rows : Array Nat

def RankBlock.bitmap (block : RankBlock) (i : Nat) : Nat :=
  if block.start ≤ i then (block.rows[i - block.start]?).getD 0 else 0

inductive RankBlocks where
  | empty
  | leaf (block : RankBlock)
  | branch (cut : Nat) (left right : RankBlocks)

def RankBlocks.bitmap (tree : RankBlocks) (i : Nat) : Nat :=
  match tree with
  | .empty => 0
  | .leaf block => block.bitmap i
  | .branch cut left right => if i < cut then left.bitmap i else right.bitmap i

def RankBlocks.check (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) : RankBlocks → Bool
  | .empty => true
  | .leaf block => checkWindow picker block.bitmap after stage block.start block.rows.size
  | .branch _ left right => left.check picker after stage && right.check picker after stage

theorem RankBlocks.check_branch (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (cut : Nat) (left right : RankBlocks)
    (hl : left.check picker after stage = true) (hr : right.check picker after stage = true) :
    (branch cut left right).check picker after stage = true := by
  simp only [check, hl, hr, Bool.true_and]

/-- Soundness composes without evaluating the parent checkpoint. In
particular, the data and the bounded checks can be compiled separately. -/
theorem RankBlocks.sound (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (rest : List OneTurnStage) (tree : RankBlocks)
    (previous : BitmapSound after rest) (checked : tree.check picker after stage = true) :
    BitmapSound (tree.bitmap ∘ rowOrdinal) (stage :: rest) := by
  induction tree with
  | empty =>
    intro a b ha hb hab marked
    simp [bitmap] at marked
  | leaf block =>
    intro a b ha hb hab marked
    change (block.bitmap (rowOrdinal a)).testBit _ = true at marked
    by_cases hl : block.start ≤ rowOrdinal a
    · by_cases hu : rowOrdinal a - block.start < block.rows.size
      · exact checkWindow_sound picker block.bitmap after stage rest _ _ previous checked
          a b ha hb hab hl (by omega) marked
      · simp [RankBlock.bitmap, hl, Array.getElem?_eq_none (Nat.le_of_not_gt hu)] at marked
    · simp [RankBlock.bitmap, hl] at marked
  | branch cut left right ihLeft ihRight =>
    simp only [check, Bool.and_eq_true] at checked
    intro a b ha hb hab marked
    change (if rowOrdinal a < cut then left.bitmap (rowOrdinal a)
      else right.bitmap (rowOrdinal a)).testBit _ = true at marked
    split at marked
    · exact ihLeft checked.1 a b ha hb hab marked
    · exact ihRight checked.2 a b ha hb hab marked

end Rubik.Cube.Slotnet59
