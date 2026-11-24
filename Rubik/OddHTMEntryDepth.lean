module

public import Rubik.OddHTMThreeMoveJob
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! The short-entry table is complete for paths of length at most two.
This supplies a lower bound on the phase-one depth of the tested coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem mem_shortRepresentatives {w : List Turn} (hlen : w.length ≤ 2) :
    w ∈ shortRepresentatives := by
  simp only [shortRepresentatives, List.mem_cons, List.mem_append]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl (List.mem_map.mpr ⟨a, mem_turns a, rfl⟩))
  · exact .inr (.inr (List.mem_flatMap.mpr ⟨a, mem_turns a,
      List.mem_map.mpr ⟨b, mem_turns b, rfl⟩⟩))
  · simp only [List.length_cons] at hlen
    omega

theorem checkShortCoset_of_entry (w entry : List Turn) (hlen : entry.length ≤ 2)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1) :
    checkShortCoset (phaseOne (eval action w)) = true := by
  let v := undo inverseTurn entry
  have hlen' : v.length ≤ 2 := (undo_length _ _).trans_le hlen
  have hphase : phaseOne (eval action w) = phaseOne (eval action v) := by
    apply phaseOne_eq_iff.mpr
    change (eval action (undo inverseTurn entry))⁻¹ * eval action w ∈ phaseStabilizer
    rw [eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact phaseOne_solved_iff.mp hentry
  rw [hphase, checkShortCoset, decodeJobKey_word, shortCosetKeys,
    Std.HashSet.contains_ofList, List.contains_iff_mem]
  exact List.mem_map.mpr ⟨v, mem_shortRepresentatives hlen', rfl⟩

theorem threeMoveJob_entry_lower_bound (entry : List Turn)
    (hentry : phaseOne (eval action entry * threeMoveJob.position) = phaseOne 1) :
    3 ≤ entry.length := by
  by_contra! h
  have hshort := checkShortCoset_of_entry threeMoveJob.representative entry (by omega) hentry
  change checkShortCoset (phaseOne threeMoveJob.position) = true at hshort
  rw [threeMoveJob_not_short] at hshort
  contradiction

end Rubik.Cube.Odd.HTM
