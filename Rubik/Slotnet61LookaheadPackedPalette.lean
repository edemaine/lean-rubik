module

public import Rubik.PackedPaletteWords
public import Rubik.PackedPlaneCounts
public import Rubik.Slotnet61Routing
import Mathlib.Tactic

/-! A backward layer pulls back each count plane along the branch words
and adds the two results. It operates on packed blocks of states. -/

@[expose] public section

namespace Rubik.PackedPaletteWords

open PackedDigits

def runAdjacent {n a b : Nat} (swaps : List Nat) (word : Word n a b) : Word n a b :=
  swaps.foldl (fun w k => swapAdjacent k w) word

def pullAdjacentBitmap (n a b : Nat) (swaps : List Nat) (bits : Nat) : Nat :=
  swaps.foldr (fun k data => forceNat data (swapBitmap n a b k)) bits

theorem pullAdjacentBitmap_testBit {n a b : Nat} (swaps : List Nat) (bits : Nat) (word : Word n a b) :
    (pullAdjacentBitmap n a b swaps bits).testBit word.rank = bits.testBit (runAdjacent swaps word).rank := by
  induction swaps generalizing word with
  | nil => rfl
  | cons k swaps ih =>
    change (forceNat (pullAdjacentBitmap n a b swaps bits) (swapBitmap n a b k)).testBit word.rank =
      bits.testBit (runAdjacent swaps (swapAdjacent k word)).rank
    rw [forceNat_eq, swapBitmap_testBit]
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

namespace Rubik.Cube.Slotnet61

open Network PackedPaletteWords PackedDigits

def adjacentPair (k : Fin 23) : Fin 24 × Fin 24 :=
  (⟨23 - k.val, by omega⟩, ⟨22 - k.val, by omega⟩)

/-- An endpoint transposition follows a path of adjacent wires and then
retraces the path up to its final edge. -/
def adjacentExpansion (p : Fin 24 × Fin 24) : List (Fin 23) :=
  let low := 23 - max p.1.val p.2.val
  let length := max p.1.val p.2.val - min p.1.val p.2.val
  let path := (List.range length).map fun k => Fin.ofNat 23 (low + k)
  path ++ path.dropLast.reverse

def adjacentSplitterBranch (j : Fin 24) (bit : Bool) : List (Fin 23) :=
  (split24[j] bit).flatMap adjacentExpansion

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
/-- Check the schedule on wire indices once. This check is independent
of which palette or count table is transported through the schedule. -/
theorem adjacentSplitterBranch_wires (j : Fin 24) (bit : Bool) (i : Fin 24) :
    wirePermutation ((adjacentSplitterBranch j bit).map adjacentPair) i =
      wirePermutation (split24[j] bit) i := by
  revert j bit i
  decide +kernel

theorem runAdjacent_mask_eq_swaps {a b : Nat} (swaps : List (Fin 23)) (word : Word 24 a b) (both : Bool) :
    (runAdjacent (swaps.map Fin.val) word).mask both =
      eval bitSwap (swaps.map adjacentPair) (word.mask both) := by
  induction swaps generalizing word with
  | nil => rfl
  | cons k rest ih =>
    simp only [runAdjacent, List.map_cons, List.foldl_cons, eval_cons, Equiv.Perm.mul_apply]
    change (runAdjacent (rest.map Fin.val) (swapAdjacent k.val word)).mask both = _
    rw [ih, swapAdjacent_mask _ _ _ (by omega)]
    rfl

private theorem eval_bitSwap_congr {n : Nat} (s t : List (Fin n × Fin n))
    (h : wirePermutation s = wirePermutation t) (x : BitVec n) :
    eval bitSwap s x = eval bitSwap t x := by
  let flags (i : Fin n) := x.getLsbD i.val
  have eq : Network.pack flags = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact Network.getLsbD_pack _ ⟨i, hi⟩
  calc
    _ = Network.pack (eval colorSwap s flags) := by
      simpa only [Function.id_comp, eq] using
        (packing_commutes (flag := id) s flags).symm
    _ = Network.pack (eval colorSwap t flags) := by rw [colorSwap_word, colorSwap_word, h]
    _ = _ := by
      simpa only [Function.id_comp, eq] using packing_commutes (flag := id) t flags

theorem adjacentSplitterBranch_mask {a b : Nat} (j : Fin 24) (bit : Bool)
    (word : Word 24 a b) (both : Bool) :
    (runAdjacent ((adjacentSplitterBranch j bit).map Fin.val) word).mask both =
      eval bitSwap (split24[j] bit) (word.mask both) := by
  rw [runAdjacent_mask_eq_swaps]
  exact eval_bitSwap_congr _ _ (Equiv.ext (adjacentSplitterBranch_wires j bit)) _

/-- Sort the wire labels and reverse the recorded word to realize the
permutation. The selected word has one adjacent swap per inversion. -/
def compactAdjacentSplitterBranch (j : Fin 24) (bit : Bool) : List (Fin 23) :=
  let permutation := wirePermutation (split24[j] bit)
  let initial := List.ofFn fun i : Fin 24 =>
    23 - (permutation.symm ⟨23 - i.val, by omega⟩).val
  ((List.range 24).foldl (fun (labels, word) i =>
    let span := labels.idxOf i - i
    let path := (List.range span).map (fun k => Fin.ofNat 23 (i + k))
    (labels.take i ++ i :: (labels.drop i).erase i, path ++ word))
    (initial, ([] : List (Fin 23)))).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem compactAdjacentSplitterBranch_wires (j : Fin 24) (bit : Bool) (i : Fin 24) :
    wirePermutation ((compactAdjacentSplitterBranch j bit).map adjacentPair) i =
      wirePermutation (split24[j] bit) i := by
  revert j bit i
  decide +kernel

theorem compactAdjacentSplitterBranch_eq_run {a b : Nat} (j : Fin 24) (bit : Bool)
    (word : Word 24 a b) :
    runAdjacent ((compactAdjacentSplitterBranch j bit).map Fin.val) word =
      runAdjacent ((adjacentSplitterBranch j bit).map Fin.val) word := by
  apply Word.mask_injective
  apply Prod.ext
  all_goals
    dsimp only
    rw [runAdjacent_mask_eq_swaps, adjacentSplitterBranch_mask]
    exact eval_bitSwap_congr _ _ (Equiv.ext (compactAdjacentSplitterBranch_wires j bit)) _

theorem compactPaletteStep_plane {a b : Nat} (j : Fin 24)
    (counts : List Nat) (word : Word 24 a b) :
    planeCount word.rank (packedPaletteStep 24 a b ((compactAdjacentSplitterBranch j false).map Fin.val)
      ((compactAdjacentSplitterBranch j true).map Fin.val) counts) =
    planeCount word.rank (packedPaletteStep 24 a b ((adjacentSplitterBranch j false).map Fin.val)
      ((adjacentSplitterBranch j true).map Fin.val) counts) := by
  simp only [packedPaletteStep_sound, compactAdjacentSplitterBranch_eq_run]

end Rubik.Cube.Slotnet61
