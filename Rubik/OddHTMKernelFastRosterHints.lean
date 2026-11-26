module

public import Rubik.OddHTMKernelAxialShuffle
public import Rubik.OddHTMKernelIndexedRosterHints
import Mathlib.Tactic

/-! Check canonical and extension hints with the verified axial shuffle table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

def recordedEdgeAddress (edge : CoverKey) : Nat :=
  edge.2.toNat % 2048 + 2048 * recordedMiddleRank edge.1

def recordedAddressLE (a b : CoverKey × TwistKey) : Bool :=
  let edgeA := recordedEdgeAddress a.1
  let edgeB := recordedEdgeAddress b.1
  decide (edgeA < edgeB) || ((edgeA == edgeB) && decide ((twistRank a.2).val ≤ (twistRank b.2).val))

theorem recordedAddressLE_eq (a b : CoverKey × TwistKey) :
    recordedAddressLE a b = decide (recordedJobAddress a ≤ recordedJobAddress b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [recordedAddressLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  change (_ ∨ _ ∧ _) ↔
    (twistRank a.2).val + 2187 * recordedEdgeAddress a.1 ≤
      (twistRank b.2).val + 2187 * recordedEdgeAddress b.1
  have ha := (twistRank a.2).isLt
  have hb := (twistRank b.2).isLt
  omega


def checkFastCanonical (key : CoverKey × TwistKey) : Bool :=
  selected key.1 && (List.finRange 16).all fun i =>
    let image := fastRecordedAxialKey i key
    !selected image.1 || recordedAddressLE key image

theorem checkFastCanonical_eq (key : CoverKey × TwistKey) :
    checkFastCanonical key = checkCanonical key := by
  simp only [checkFastCanonical, checkCanonical, fastRecordedAxialKey_eq, recordedAddressLE_eq]

def checkFastKeyHint {n : Nat} (rank : Fin n → Nat) (key : CoverKey × TwistKey) (code : Nat) : Bool :=
  match code with
  | 0 => (List.finRange 16).all fun i => !selected (fastRecordedAxialKey i key).1
  | offset + 1 =>
    if available : offset / 16 < n then
      let image := fastRecordedAxialKey ⟨offset % 16, Nat.mod_lt _ (by decide)⟩ key
      recordedJobAddress image == rank ⟨offset / 16, available⟩
    else false

theorem checkFastKeyHint_eq {n : Nat} (rank : Fin n → Nat) (word : List (Fin 18)) (code : Nat) :
    checkFastKeyHint rank (recordedWordKey word) code = checkIndexedRosterHint rank word code := by
  cases code with
  | zero =>
    simp only [checkFastKeyHint, checkIndexedRosterHint, checkShallowRosterHint, fastRecordedAxialKey_eq]
  | succ offset =>
    by_cases available : offset / 16 < n
    · have low : offset % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [checkFastKeyHint, checkIndexedRosterHint, dite_eq_left available,
        checkShallowRosterHint, Nat.mod_mod, Nat.div_eq_of_lt low, fastRecordedAxialKey_eq]
      rfl
    · simp only [checkFastKeyHint, checkIndexedRosterHint, dite_eq_right available]

def recordedNextWordKey (phase : CompactPhase) (a : Fin 18) : CoverKey × TwistKey :=
  let next := recordedPhaseMoves[a.val].step phase
  (next.edges, fun i => next.corners[i.val])

theorem recordedNextWordKey_eq (w : List (Fin 18)) (a : Fin 18) :
    recordedNextWordKey (recordedPhase w) a = recordedWordKey (w ++ [a]) := by
  unfold recordedNextWordKey recordedWordKey recordedPhase
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

end Rubik.Cube.Odd.HTM.KernelCover
