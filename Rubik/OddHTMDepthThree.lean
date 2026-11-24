module

public import Rubik.OddHTMShallowPatch
public import Rubik.OddHTMPhaseTwo17
import Mathlib.Tactic

/-! Reduce the depth-three cosets to a finite check with a shared phase-two
layer and an explicit list of any cosets left for a separate certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def checkDepthThree (remaining : List (List Turn)) (layer : ByteArray) : Bool :=
  let checked := patchedShallowKeys radius17Exceptions layer
  let deferred := Std.HashSet.ofList (remaining.map fun w => (compactPhase w).index)
  (wordsThrough 3).all fun w =>
    let k := (compactPhase w).index
    shortCosetKeys.contains k || checked.contains k || deferred.contains k

theorem checkDepthThree_sound {remaining : List (List Turn)} {layer : ByteArray}
    (hlayer : CosetBitmap.RowSound 1 16 layer) (hcheck : checkDepthThree remaining layer = true)
    (w entry : List Turn) (hlen : entry.length ≤ 3)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1) :
    SolvedBy 20 (eval action w) ∨
      ∃ v ∈ remaining, phaseOne (eval action w) = phaseOne (eval action v) := by
  let inverseEntry := undo inverseTurn entry
  have hi : inverseEntry.length ≤ 3 := (undo_length _ _).trans_le hlen
  obtain ⟨n, hn, u, hu, heu⟩ := canonical_search_complete inverseEntry hi
  have hum : u ∈ wordsThrough 3 :=
    List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), hu⟩
  have hphase : phaseOne (eval action w) = phaseOne (eval action u) := by
    apply phaseOne_eq_iff.mpr
    rw [heu]
    change (eval action (undo inverseTurn entry))⁻¹ * eval action w ∈ phaseStabilizer
    rw [eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact phaseOne_solved_iff.mp hentry
  have hindex : jobIndex (jobKey w) = jobIndex (jobKey u) := by
    have hd := congrArg decodeJobKey hphase
    simp only [decodeJobKey_word] at hd
    exact congrArg jobIndex hd
  have hkey := List.all_eq_true.mp hcheck u hum
  simp only [compactPhase_index] at hkey
  rcases Bool.or_eq_true_iff.mp hkey with hcovered | hremaining
  · rcases Bool.or_eq_true_iff.mp hcovered with hshort | hpatched
    · apply Or.inl (checkShortCoset_sound w _)
      simpa only [checkShortCoset, decodeJobKey_word, hindex] using hshort
    · apply Or.inl (patchedShallowKeys_sound radius17Exceptions_checked hlayer w _)
      rwa [hindex]
  · rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hremaining
    obtain ⟨v, hv, hvi⟩ := List.mem_map.mp hremaining
    exact Or.inr ⟨v, hv, hphase.trans (phaseOne_of_jobKey_eq (jobIndex_injective hvi.symm))⟩

end Rubik.Cube.Odd.HTM
