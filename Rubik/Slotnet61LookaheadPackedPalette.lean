module

public import Rubik.PackedPaletteWords
public import Rubik.PackedPlaneCounts

/-! A backward layer pulls back each count plane along the branch words
and adds the two results. It operates on packed blocks of states. -/

@[expose] public section

namespace Rubik.PackedPaletteWords

open PackedDigits

def runAdjacent {n a b : Nat} (swaps : List Nat) (word : Word n a b) : Word n a b :=
  swaps.foldl (fun w k => swapAdjacent k w) word

def pullAdjacentBitmap (n a b : Nat) (swaps : List Nat) (bits : Nat) : Nat :=
  swaps.foldr (swapBitmap n a b) bits

theorem pullAdjacentBitmap_testBit {n a b : Nat} (swaps : List Nat) (bits : Nat) (word : Word n a b) :
    (pullAdjacentBitmap n a b swaps bits).testBit word.rank = bits.testBit (runAdjacent swaps word).rank := by
  induction swaps generalizing word with
  | nil => rfl
  | cons k swaps ih =>
    simp only [pullAdjacentBitmap, List.foldr_cons, swapBitmap_testBit]
    exact ih (swapAdjacent k word)

def packedPaletteStep (n a b : Nat) (off on : List Nat) (counts : List Nat) : List Nat :=
  addPlaneCounts 0 (counts.map (pullAdjacentBitmap n a b off))
    (counts.map (pullAdjacentBitmap n a b on))

theorem packedPaletteStep_sound {n a b : Nat} (off on : List Nat)
    (counts : List Nat) (word : Word n a b) :
    planeCount word.rank (packedPaletteStep n a b off on counts) =
      planeCount (runAdjacent off word).rank counts + planeCount (runAdjacent on word).rank counts := by
  have h (swaps : List Nat) :
      planeCount word.rank (counts.map (pullAdjacentBitmap n a b swaps)) =
        planeCount (runAdjacent swaps word).rank counts := by
    induction counts with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, planeCount, pullAdjacentBitmap_testBit, ih]
  simp only [packedPaletteStep, planeCount_addPlaneCounts, Nat.zero_testBit,
    Bool.toNat_false, Nat.zero_add, h]

/-- A packed predecessor table computes the entire recurrence from its
terminal planes. The theorem does not have a branch for each input word. -/
def packedPaletteBackward (n a b : Nat) (terminal : List Nat) : List (List Nat × List Nat) → List Nat
  | [] => terminal
  | (off, on) :: later => packedPaletteStep n a b off on (packedPaletteBackward n a b terminal later)

def adjacentContinuationCount {n a b : Nat} (terminal : Word n a b → Nat) :
    List (List Nat × List Nat) → Word n a b → Nat
  | [], word => terminal word
  | (off, on) :: later, word =>
    adjacentContinuationCount terminal later (runAdjacent off word) +
      adjacentContinuationCount terminal later (runAdjacent on word)

theorem packedPaletteBackward_sound {n a b : Nat} (terminal : List Nat)
    (stages : List (List Nat × List Nat)) (word : Word n a b) :
    planeCount word.rank (packedPaletteBackward n a b terminal stages) =
      adjacentContinuationCount (fun x => planeCount x.rank terminal) stages word := by
  induction stages generalizing word with
  | nil => rfl
  | cons stage later ih =>
    obtain ⟨off, on⟩ := stage
    simp only [packedPaletteBackward, adjacentContinuationCount, packedPaletteStep_sound, ih]

end Rubik.PackedPaletteWords
