module

public import Rubik.Batch
public import Rubik.ReferenceNetwork
public import Rubik.NetworkCompose
public meta import Rubik.Batch
public meta import Rubik.ReferenceNetwork
public meta import Rubik.NetworkCompose

/-! Checking every possible intersection of a batched stage with an off-diagonal orbit. -/

@[expose] public section

namespace Rubik.Cube

def referenceSubsets : List (List (Fin 3)) := [[], [1], [2], [1, 2]]

theorem restrictDepths_mem {m : ℕ} (d e : Fin (m + 1)) (depths : List (Fin (m + 1))) :
    restrictDepths d e depths ∈ referenceSubsets := by
  by_cases h₁ : d ∈ depths <;> by_cases h₂ : e ∈ depths <;>
    simp [restrictDepths, instantiateDepth, referenceSubsets, h₁, h₂]

/-- Check a word against its wire permutation on all choices of relevant rows
and columns of the reference cube. -/
def checkBatch (word : List (Move 2)) (p : Equiv.Perm (Fin 24)) : Bool :=
  referenceSubsets.all fun rows =>
    referenceSubsets.all fun cols =>
      (List.finRange 24).all fun i =>
        let next := if (1 : Fin 3) ∈ rows ∧ (2 : Fin 3) ∈ cols then p i else i
        (eval permutation (batchWord rows cols word) (speffz 1 2 i)).val ==
          (speffz (m := 2) 1 2 next).val

theorem checkBatch_correct {m : ℕ} (word : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : checkBatch word p = true) {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hc : cols.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols)
    (i : Fin 24) :
    eval permutation (batchWord rows cols word) (speffz d e i) =
      speffz d e (if d ∈ rows ∧ e ∈ cols then p i else i) := by
  let smallRows := restrictDepths d e rows
  let smallCols := restrictDepths d e cols
  have hrows := List.all_eq_true.mp h smallRows (restrictDepths_mem _ _ _)
  have hcols := List.all_eq_true.mp hrows smallCols (restrictDepths_mem _ _ _)
  have hi := beq_iff_eq.mp (List.all_eq_true.mp hcols i (List.mem_finRange i))
  have hactive : (1 : Fin 3) ∈ smallRows ∧ (2 : Fin 3) ∈ smallCols ↔ d ∈ rows ∧ e ∈ cols := by
    change ((1 : Fin 3) ∈ restrictDepths d e rows ∧ (2 : Fin 3) ∈ restrictDepths d e cols) ↔ _
    rw [restrictDepths_spec _ _ _ hr0, restrictDepths_spec _ _ _ hc0]
    rfl
  have hsmall : eval permutation (batchWord smallRows smallCols word) (speffz 1 2 i) =
      speffz (m := 2) 1 2 (if d ∈ rows ∧ e ∈ cols then p i else i) := by
    apply Subtype.ext
    simpa only [hactive] using hi
  have hlarge := mapSticker_batchWord hd he hde rows cols hr hc hr0 hc0 word (speffz 1 2 i)
  rw [hsmall, mapSpeffz, mapSpeffz] at hlarge
  exact hlarge.symm

/-- Also verify the per-depth charges used by the strip analysis. -/
def checkBatchText (text : String) (swaps : List (Fin 24 × Fin 24)) : Bool :=
  match parseReferenceWord text with
  | none => false
  | some word =>
      (word.countP (fun t => t.2.1.1 == 0) ≤ 30) &&
      (word.countP (fun t => t.2.1.1 == 1) ≤ 8) &&
      (word.countP (fun t => t.2.1.1 == 2) = 2) &&
      checkBatch word (Network.wirePermutation swaps)

def checkBatchNetwork {n : ℕ} (hn : n ≤ 24) (words : List String)
    (stages : List (List (Fin n × Fin n))) : Bool :=
  words.length == stages.length &&
    (words.zip stages).all (fun (word, stage) => checkBatchText word (embedSwaps hn stage))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Each representative stage of permnet61 has column cost two and only the
specified off-diagonal center orbits are affected in the center grid. -/
theorem permnet61_batch_check :
    checkBatchNetwork (by decide) words24to8 Network.split24to8 = true ∧
    checkBatchNetwork (by decide) words16to8 Network.split16to8 = true ∧
    checkBatchNetwork (by decide) words8to4 Network.split8to4 = true := by
  constructor
  · decide +kernel
  · constructor <;> decide +kernel

end Rubik.Cube
