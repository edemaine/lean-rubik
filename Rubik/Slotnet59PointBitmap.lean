module

public import Rubik.Slotnet59PointHints
public import Rubik.Slotnet59FastUnrank
import Mathlib.Tactic

/-! Convert the last sparse checkpoint to ranked rows before the dense replay. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose TwoOptionNetwork

def addPointWith {α : Type} (mask : α → BitVec 24) (accept : BitVec 48 → α → Bool)
    (a : BitVec 24) (ha : a.cpop.toNat = 8) (bitmap : Nat) (seed : α) : Nat :=
  let b := mask seed
  if population24 b = 8 ∧ a &&& b = 0 ∧ accept (packGroups (a, b)) seed = true then
    bitmap ||| (2 ^ columnRankTable.rank (compactMask a ha b))
  else bitmap

def pointBitmapWith {α : Type} (mask : α → BitVec 24) (accept : BitVec 48 → α → Bool)
    (a : BitVec 24) (ha : a.cpop.toNat = 8) (seeds : List α) : Nat :=
  seeds.foldl (addPointWith mask accept a ha) 0

def addPackedPoint (contains : BitVec 48 → Bool) (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (bitmap : Nat) (b : BitVec 24) : Nat :=
  addPointWith id (fun key _ => contains key) a ha bitmap b

def pointBitmap (contains : BitVec 48 → Bool) (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (seconds : List (BitVec 24)) : Nat :=
  pointBitmapWith id (fun key _ => contains key) a ha seconds

private theorem pointBitmapWith_marked {α : Type} (mask : α → BitVec 24)
    (accept : BitVec 48 → α → Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (seeds : List α)
    (marked : (pointBitmapWith mask accept a ha seeds).testBit (columnOrdinal a ha b) = true) :
    ∃ seed, accept (packGroups (a, b)) seed = true := by
  let lane := columnOrdinal a ha b
  have foldSound (seeds : List α) (acc : Nat)
      (h : (seeds.foldl (addPointWith mask accept a ha) acc).testBit lane = true) :
      acc.testBit lane = true ∨ ∃ seed, accept (packGroups (a, b)) seed = true := by
    induction seeds generalizing acc with
    | nil => exact .inl h
    | cons x rest ih =>
      obtain bit | member := ih _ h
      · dsimp only [addPointWith] at bit
        split at bit
        · rename_i valid
          have weight : (mask x).cpop.toNat = 8 := (population24_eq _).symm.trans valid.1
          rw [Nat.testBit_or, Bool.or_eq_true] at bit
          obtain old | inserted := bit
          · exact .inl old
          · have sameLane : columnOrdinal a ha (mask x) = columnOrdinal a ha b := by
              have rank : columnRankTable.rank (compactMask a ha (mask x)) =
                  columnOrdinal a ha (mask x) :=
                columnRankTable.rank_eq _ ((compactMask_cpop _ ha _ valid.2.1).trans weight)
              simpa only [lane, rank, Nat.testBit_two_pow, decide_eq_true_eq] using inserted
            have sameMask := columnOrdinal_injective a (mask x) b ha weight hb valid.2.1 hab sameLane
            exact .inr ⟨x, sameMask ▸ valid.2.2⟩
        · exact .inl bit
      · exact .inr member
  simpa only [Nat.zero_testBit, Bool.false_eq_true, false_or] using foldSound seeds 0 marked

def RankBlock.checkPointsWith {α : Type} (block : RankBlock) (mask : α → BitVec 24)
    (accept : BitVec 48 → α → Bool) (seeds : Array (List α)) : Bool :=
  (List.range block.rows.size).all fun offset =>
    let i := block.start + offset
    if hi : i < rowCount then
      let a := fastUnrankRow i
      let ha : a.cpop.toNat = 8 := by
        simpa only [a, fastUnrankRow_eq] using
          unrankBits_cpop (⟨i, rowCount_eq ▸ hi⟩ : Fin ((24 : Nat).choose 8))
      let claimed := block.bitmap i
      let support := pointBitmapWith mask accept a ha (seeds[offset]?.getD [])
      claimed &&& support == claimed
    else true

theorem RankBlock.sound_pointsWith {α : Type} (block : RankBlock) (mask : α → BitVec 24)
    (accept : BitVec 48 → α → Bool) (seeds : Array (List α)) (stages : List OneTurnStage)
    (sound : ∀ x seed, accept (packGroups x) seed = true →
      Routes (stages.map ternaryOption) x groupTarget)
    (checked : block.checkPointsWith mask accept seeds = true) :
    BitmapSound ((RankBlocks.leaf block).bitmap ∘ rowOrdinal) stages := by
  intro a b ha hb hab marked
  change (block.bitmap (rowOrdinal a)).testBit _ = true at marked
  by_cases below : block.start ≤ rowOrdinal a
  · by_cases upper : rowOrdinal a - block.start < block.rows.size
    · let offset := rowOrdinal a - block.start
      have index : block.start + offset = rowOrdinal a := by dsimp [offset]; omega
      have unrank : unrankBits 24 8 (rowOrdinal a) = a := unrankBits_rankBits a ha
      have h := List.all_eq_true.mp checked offset (List.mem_range.mpr upper)
      dsimp only at h
      simp only [index, dite_eq_left (rowOrdinal_lt a ha), fastUnrankRow_eq, unrank] at h
      have bit := congrArg (fun n : Nat => n.testBit (columnOrdinal a ha b)) (beq_iff_eq.mp h)
      simp only [Nat.testBit_and, marked, Bool.true_and] at bit
      obtain ⟨seed, accepted⟩ := pointBitmapWith_marked mask accept a b ha hb hab _ bit
      exact sound _ seed accepted
    · simp [RankBlock.bitmap, below, Array.getElem?_eq_none (Nat.le_of_not_gt upper)] at marked
  · simp [RankBlock.bitmap, below] at marked

def RankBlock.checkPoints (block : RankBlock) (contains : BitVec 48 → Bool)
    (seconds : Array (List (BitVec 24))) : Bool :=
  block.checkPointsWith id (fun key _ => contains key) seconds

theorem RankBlock.sound_points (block : RankBlock) (contains : BitVec 48 → Bool)
    (seconds : Array (List (BitVec 24))) (stages : List OneTurnStage)
    (sound : PointSound contains stages) (checked : block.checkPoints contains seconds = true) :
    BitmapSound ((RankBlocks.leaf block).bitmap ∘ rowOrdinal) stages :=
  block.sound_pointsWith id (fun key _ => contains key) seconds stages (fun x _ => sound x) checked

/-- Verify the predecessor route and the bitmap lane in a single pass. -/
def RankBlock.checkHintedPoints (block : RankBlock) (after : PointTree) (stage : OneTurnStage)
    (seeds : Array (List (BitVec 24 × Nat))) : Bool :=
  block.checkPointsWith Prod.fst (fun key seed => routeHint after stage key seed.2) seeds

theorem RankBlock.sound_hintedPoints (block : RankBlock) (after : PointTree)
    (stage : OneTurnStage) (rest : List OneTurnStage) (seeds : Array (List (BitVec 24 × Nat)))
    (previous : after.Routed rest) (checked : block.checkHintedPoints after stage seeds = true) :
    BitmapSound ((RankBlocks.leaf block).bitmap ∘ rowOrdinal) (stage :: rest) := by
  refine block.sound_pointsWith Prod.fst (fun key seed => routeHint after stage key seed.2)
    seeds _ (fun x seed found => ⟨seed.2.testBit 0, ?_⟩) checked
  exact after.routed_containsAt rest previous _ _ (by
    simpa only [routeHint, advancePacked, unpack_packGroups] using found)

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
