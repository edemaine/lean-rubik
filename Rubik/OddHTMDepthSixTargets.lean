module

public import Rubik.OddHTMDepthFiveTargets
public import Rubik.OddHTMEntryCensus
public meta import Rubik.OddHTMDepthFiveTargets
public meta import Rubik.OddHTMEntryCensus
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! A finite list of selected phase-one orbits whose shortest entry has six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace DepthSixTargets

def representatives : List (List Turn) :=
  ((include_str "OddHTMDepthSixTargets.txt").splitOn "\n").filterMap fun line =>
    if line.trimAscii.toString.isEmpty then none else decodePackedWord line.trimAscii.toString

def orbitKeys : List (List JobIndex) :=
  representatives.map fun w => (compactOrbitKeys w).eraseDups

def keys : Std.HashSet JobIndex :=
  Std.HashSet.ofList orbitKeys.flatten

def earlierKeys : Std.HashSet JobIndex :=
  verifiedShallowKeys ∪ DepthFiveTargets.keys

def coverageCheck : Bool :=
  let table := publishedCover
  let known := earlierKeys
  let targets := keys
  EntryCensus.checkAt (DepthFiveTargets.covers table known targets) 6

set_option maxRecDepth 8192 in
theorem representatives_checked :
    representatives.length = 26024 ∧
      (representatives.all fun w =>
         w.length == 6 && publishedCover.selected (compactPhase w).edges) = true ∧
      keys.size = (orbitKeys.map List.length).sum ∧
      (keys ∪ earlierKeys).size = keys.size + earlierKeys.size := by
  decide +native

set_option maxRecDepth 8192 in
theorem coverage_checked : coverageCheck = true := by
  decide +native

set_option maxRecDepth 8192 in
theorem of_entry (w entry : List Turn) (hlen : entry.length ≤ 6)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1)
    (hselected : publishedCover.selected (jobKey w).1 = true) :
    verifiedShallowKeys.contains (jobIndex (jobKey w)) = true ∨
      (∃ v ∈ DepthFiveTargets.representatives, jobIndex (jobKey w) ∈ compactOrbitKeys v) ∨
        ∃ v ∈ representatives, jobIndex (jobKey w) ∈ compactOrbitKeys v := by
  obtain ⟨n, hn, u, hu, hk⟩ := EntryCensus.canonical_of_entry w entry hentry
  by_cases hshort : n ≤ 5
  · have hlen' : (undo inverseTurn u).length ≤ 5 := by
      rwa [undo_length, ((mem_continuations n none u).mp hu).1]
    have he' : phaseOne (eval action (undo inverseTurn u) * eval action w) = phaseOne 1 := by
      rw [eval_undo action inverseTurn inverseTurn_action]
      exact phaseOne_solved_iff.mpr (phaseOne_eq_iff.mp (phaseOne_of_jobKey_eq hk))
    exact (DepthFiveTargets.of_entry w _ hlen' he' hselected).imp id Or.inl
  have hn' : n = 6 := by omega
  subst n
  have hcheck : EntryCensus.checkAt (DepthFiveTargets.covers publishedCover earlierKeys keys) 6 = true :=
    coverage_checked
  have hcov := EntryCensus.checkAt_sound (n := 6) hcheck hu
  have hedges : (compactPhase u).edges = (jobKey u).1 := by
    rw [compactPhase_correct]
    rfl
  rw [hk] at hselected ⊢
  simp only [DepthFiveTargets.covers, hedges, hselected, Bool.not_true, Bool.false_or,
    compactPhase_index, earlierKeys, Std.HashSet.contains_union, Bool.or_eq_true_iff] at hcov
  rcases hcov with (hshallow | hfive) | hsix
  · exact Or.inl hshallow
  · right; left
    rw [DepthFiveTargets.keys, Std.HashSet.contains_ofList, List.contains_iff_mem] at hfive
    exact List.mem_flatMap.mp hfive
  · right; right
    rw [keys, Std.HashSet.contains_ofList, List.contains_iff_mem] at hsix
    obtain ⟨is, hi, hw⟩ := List.mem_flatten.mp hsix
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact ⟨v, hv, List.mem_eraseDups.mp hw⟩

theorem solvedBy_of_entry
    (hfive : ∀ v ∈ DepthFiveTargets.representatives, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hsix : ∀ v ∈ representatives, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (w entry : List Turn) (hlen : entry.length ≤ 6)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1)
    (hselected : publishedCover.selected (jobKey w).1 = true) : SolvedBy 20 (eval action w) := by
  rcases of_entry w entry hlen hentry hselected with hshallow | ⟨v, hv, hk⟩ | ⟨v, hv, hk⟩
  · exact solvedBy_of_verifiedShallowKeys w hshallow
  · rw [compactOrbitKeys_eq] at hk
    exact solvedBy_of_fastAxialOrbitKeys hk (hfive v hv)
  · rw [compactOrbitKeys_eq] at hk
    exact solvedBy_of_fastAxialOrbitKeys hk (hsix v hv)

end DepthSixTargets
end Rubik.Cube.Odd.HTM
