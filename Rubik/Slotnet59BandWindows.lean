module

public import Rubik.Slotnet59BandPicker
public import Rubik.Slotnet59FastUnrank

/-! Check a ranked window using the fixed stage's band tables. Each option
reads its successor bitmap once. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

/-- Apply the fixed stage's diagram to an already retrieved successor row. -/
def bandPull {stage : OneTurnStage} (rules : (choice : Bool) → NumericBandChoice stage choice)
    (next : Nat) (choice : Bool) (a : BitVec 24) : Nat :=
  if next == fullBitmap then fullBitmap
  else if next = 0 then 0 else
    match (rules choice).pick a with
    | none => 0
    | some layers => PackedBitPerm.apply layers next

private theorem bandPull_eq (stage : OneTurnStage)
    (rules : (choice : Bool) → NumericBandChoice stage choice)
    (after : BitVec 24 → Nat) (choice : Bool) (a : BitVec 24) :
    bandPull rules (after (binaryOption stage choice a)) choice a =
      windowPull (numericBandPicker stage rules) after stage choice a := by
  simp only [bandPull, windowPull, pullBitmap, numericBandPicker, beq_self_eq_true, ↓reduceIte]
  rfl

def checkBandWindow (stage : OneTurnStage) (rules : (choice : Bool) → NumericBandChoice stage choice)
    (before : Nat → Nat) (after : BitVec 24 → Nat) (start count : Nat) : Bool :=
  (List.range count).all fun offset =>
    let index := start + offset
    if index < rowCount then
      let a := fastUnrankRow index
      let claimed := before index
      claimed == 0 ||
        let off := bandPull rules (after (binaryOption stage false a)) false a
        claimed &&& off == claimed ||
          claimed &&& (off ||| bandPull rules (after (binaryOption stage true a)) true a) == claimed
    else true

theorem checkBandWindow_eq (stage : OneTurnStage)
    (rules : (choice : Bool) → NumericBandChoice stage choice)
    (before : Nat → Nat) (after : BitVec 24 → Nat) (start count : Nat) :
    checkBandWindow stage rules before after start count =
      checkFastWindow (numericBandPicker stage rules) before after stage start count := by
  simp only [checkBandWindow, checkFastWindow, checkWindowRow, bandPull_eq]

def RankBlocks.bandCheck (stage : OneTurnStage) (rules : (choice : Bool) → NumericBandChoice stage choice)
    (after : BitVec 24 → Nat) : RankBlocks → Bool
  | .empty => true
  | .leaf block => checkBandWindow stage rules block.bitmap after block.start block.rows.size
  | .branch _ left right => left.bandCheck stage rules after && right.bandCheck stage rules after

theorem RankBlocks.bandCheck_eq (stage : OneTurnStage)
    (rules : (choice : Bool) → NumericBandChoice stage choice)
    (after : BitVec 24 → Nat) (tree : RankBlocks) :
    tree.bandCheck stage rules after = tree.fastCheck (numericBandPicker stage rules) after stage := by
  induction tree with
  | empty => rfl
  | leaf block => exact checkBandWindow_eq stage rules _ after _ _
  | branch _ _ _ left right => simp only [bandCheck, fastCheck, left, right]

end Rubik.Cube.Slotnet59
