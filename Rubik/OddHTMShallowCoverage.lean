module

public import Rubik.OddHTMDepthThreeFast
public import Rubik.OddHTMDepthFourChecked
public import Rubik.OddHTMDepthFourSixChecked
public import Rubik.OddHTMDepthFourSevenChecked
public import Rubik.OddHTMDepthFourEightChecked
public import Rubik.OddHTMJobReachable
public meta import Rubik.OddHTMDepthFourChecked
public meta import Rubik.OddHTMDepthFourSixChecked
public meta import Rubik.OddHTMDepthFourSevenChecked
public meta import Rubik.OddHTMDepthFourEightChecked
public meta import Rubik.OddHTMFastAxial
public meta import Rubik.OddHTMShallowJobs
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Collect the verified shallow cosets in a single phase-one key table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def verifiedDepthFourRepresentatives : List (List Turn) :=
  (((depthFourJobs.map PackedEntryJob.base ++
    depthFourSixJobs.map PackedWindowJob.base) ++
    depthFourSevenJobs.map PackedWindowJob.base) ++
    depthFourEightJobs.map PackedWindowJob.base)

theorem verifiedDepthFourRepresentative_solved {word : List Turn}
    (h : word ∈ verifiedDepthFourRepresentatives) (g : PositionPerm) (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action word)) : SolvedBy 20 g := by
  unfold verifiedDepthFourRepresentatives at h
  rcases List.mem_append.mp h with hbefore | he
  · rcases List.mem_append.mp hbefore with hbefore' | hs
    · rcases List.mem_append.mp hbefore' with hf | hsi
      · obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hf
        exact depthFour_job_solved job hj hg hphase
      · obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hsi
        exact depthFourSix_job_solved job hj hg hphase
    · obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hs
      exact depthFourSeven_job_solved job hj hg hphase
  · obtain ⟨job, hj, rfl⟩ := List.mem_map.mp he
    exact depthFourEight_job_solved job hj hg hphase

def compactOrbitKeys (w : List Turn) : List JobIndex :=
  let phase := compactPhase w
  fastAxialOrbitKeys (phase.edges, fun i => phase.corners[i.val])

theorem compactOrbitKeys_eq (w : List Turn) :
    compactOrbitKeys w = fastAxialOrbitKeys (jobKey w) := by
  have h : ((compactPhase w).edges, fun i : Fin 7 => (compactPhase w).corners[i.val]) =
      jobKey w := by
    rw [compactPhase_correct]
    simp only [CompactPhase.ofWord, Vector.getElem_ofFn]
    rfl
  exact congrArg fastAxialOrbitKeys h

def verifiedShallowKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList
    ((wordsThrough 3).map (fun w => (compactPhase w).index) ++
      verifiedDepthFourRepresentatives.flatMap compactOrbitKeys)

set_option maxRecDepth 8192 in
theorem verifiedShallowKeys_count : verifiedShallowKeys.size = 4635 := by
  decide +native

theorem solvedBy_of_verifiedShallowKeys (w : List Turn)
    (h : verifiedShallowKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [verifiedShallowKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  rcases List.mem_append.mp h with hthree | hfour
  · obtain ⟨u, hu, hk⟩ := List.mem_map.mp hthree
    rw [compactPhase_index] at hk
    have hphase := phaseOne_of_jobKey_eq (jobIndex_injective hk.symm)
    obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp hu
    have hlen := ((mem_continuations n none u).mp hc).1
    apply solvedBy_twenty_of_three_move_entry w (undo inverseTurn u)
    · rw [undo_length, hlen]
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    · rw [eval_undo action inverseTurn inverseTurn_action]
      exact phaseOne_solved_iff.mpr (phaseOne_eq_iff.mp hphase)
  · obtain ⟨u, hu, hk⟩ := List.mem_flatMap.mp hfour
    rw [compactOrbitKeys_eq] at hk
    exact solvedBy_of_fastAxialOrbitKeys hk (verifiedDepthFourRepresentative_solved hu)

theorem solvedBy_of_verifiedShallowPhase {g : PositionPerm} (hg : g ∈ cubeGroup)
    (h : verifiedShallowKeys.contains (jobIndex (decodeJobKey (phaseOne g))) = true) :
    SolvedBy 20 g := by
  obtain ⟨w, hw⟩ := cubeGroup_word hg
  rw [← hw, decodeJobKey_word] at h
  exact hw ▸ solvedBy_of_verifiedShallowKeys w h

theorem diameter20_of_remaining_published_cosets
    (hremaining : ∀ w : List Turn, publishedCover.selected (wordEdgePattern w).coverKey = true →
      verifiedShallowKeys.contains (jobIndex (jobKey w)) = false →
      SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, hsel⟩ := publishedEdgeCover w
  obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv hs) w
  rw [inv_inv] at hu
  rw [reorientEdgePattern_word s hs w u hu] at hsel
  have hsolve : SolvedBy 20 (eval action u) := by
    cases h : verifiedShallowKeys.contains (jobIndex (jobKey u)) with
    | false => exact hremaining u hsel h
    | true => exact solvedBy_of_verifiedShallowKeys u h
  have h := solvedBy_conjugate hs hsolve
  rwa [hu, show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at h

end Rubik.Cube.Odd.HTM
