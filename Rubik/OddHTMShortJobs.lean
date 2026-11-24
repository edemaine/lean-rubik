module

public import Rubik.OddHTMPhaseDecode
public import Rubik.OddHTMPhaseTwo18
public import Rubik.OddHTMPublishedCover
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Cosets that have an entry path of at most two moves share the
18-move phase-two certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def shortRepresentatives : List (List Turn) :=
  [] :: (turns.map List.singleton ++ turns.flatMap (fun a => turns.map (fun b => [a, b])))

theorem shortRepresentatives_length {v : List Turn} (hv : v ∈ shortRepresentatives) :
    v.length ≤ 2 := by
  simp only [shortRepresentatives, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | h | h
  · decide
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact Nat.le_succ 1
  · obtain ⟨a, _, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hmem
    exact Nat.le_refl 2

def shortCosetKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (shortRepresentatives.map fun word => jobIndex (jobKey word))

def checkShortCoset (key : PhaseKey) : Bool :=
  shortCosetKeys.contains (jobIndex (decodeJobKey key))

theorem checkShortCoset_sound (w : List Turn)
    (h : checkShortCoset (phaseOne (eval action w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [checkShortCoset, shortCosetKeys, decodeJobKey_word, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  obtain ⟨v, hv, he⟩ := List.mem_map.mp h
  have hp := phaseOne_of_jobKey_eq (jobIndex_injective he.symm)
  let entry := undo inverseTurn v
  have hlen : entry.length ≤ 2 := by
    simpa only [entry, undo_length] using shortRepresentatives_length hv
  have hentry : phaseOne (eval action entry * eval action v) = phaseOne 1 := by
    change phaseOne (eval action (undo inverseTurn v) * eval action v) = phaseOne 1
    rw [eval_undo action inverseTurn inverseTurn_action, inv_mul_cancel]
  exact solvedBy_twenty_of_short_entry ⟨_, word_mem_cubeGroup v⟩ ⟨_, word_mem_cubeGroup w⟩
    entry hlen hp hentry

theorem published_identity_selected :
    publishedCover.selected (wordEdgePattern []).coverKey = true := by
  obtain ⟨s, hs, hh⟩ := publishedEdgeCover []
  rwa [reorientEdgePattern_word s hs [] [] (by simp)] at hh

theorem published_identity_coset_solved {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne 1) : SolvedBy 18 g :=
  phaseTwo_solvedBy_eighteen ⟨g, hg, phaseOne_solved_iff.mp hphase⟩

end Rubik.Cube.Odd.HTM
