module

public import Rubik.OddHTMCompactPhase
public import Rubik.OddHTMKernelCosetPoints
import Mathlib.Tactic

/-! Compute phase-one keys of certificate words with a verified table of face turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

def recordedPhaseHome : CompactPhase := ⟨(240#12, 0#12), #v[0, 0, 0, 0, 0, 0, 0, 0]⟩

def recordedPhaseMoves : Vector PhaseJobMove 18 := #v[
  ⟨#v[0, 1, 5, 3, 4, 10, 6, 2, 8, 9, 7, 11], 1188#12, #v[(0, 0), (5, 1), (2, 0), (1, 2), (4, 0), (7, 2), (6, 0), (3, 1)]⟩,
  ⟨#v[0, 1, 10, 3, 4, 7, 6, 5, 8, 9, 2, 11], 0#12, #v[(0, 0), (7, 0), (2, 0), (5, 0), (4, 0), (3, 0), (6, 0), (1, 0)]⟩,
  ⟨#v[0, 1, 7, 3, 4, 2, 6, 10, 8, 9, 5, 11], 1188#12, #v[(0, 0), (3, 1), (2, 0), (7, 2), (4, 0), (1, 2), (6, 0), (5, 1)]⟩,
  ⟨#v[0, 4, 2, 3, 9, 5, 1, 7, 8, 6, 10, 11], 594#12, #v[(4, 2), (1, 0), (0, 1), (3, 0), (6, 1), (5, 0), (2, 2), (7, 0)]⟩,
  ⟨#v[0, 9, 2, 3, 6, 5, 4, 7, 8, 1, 10, 11], 0#12, #v[(6, 0), (1, 0), (4, 0), (3, 0), (2, 0), (5, 0), (0, 0), (7, 0)]⟩,
  ⟨#v[0, 6, 2, 3, 1, 5, 9, 7, 8, 4, 10, 11], 594#12, #v[(2, 2), (1, 0), (6, 1), (3, 0), (0, 1), (5, 0), (4, 2), (7, 0)]⟩,
  ⟨#v[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11], 0#12, #v[(1, 0), (3, 0), (0, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0)]⟩,
  ⟨#v[3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11], 0#12, #v[(3, 0), (2, 0), (1, 0), (0, 0), (4, 0), (5, 0), (6, 0), (7, 0)]⟩,
  ⟨#v[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11], 0#12, #v[(2, 0), (0, 0), (3, 0), (1, 0), (4, 0), (5, 0), (6, 0), (7, 0)]⟩,
  ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 11, 9], 0#12, #v[(0, 0), (1, 0), (2, 0), (3, 0), (5, 0), (7, 0), (4, 0), (6, 0)]⟩,
  ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8], 0#12, #v[(0, 0), (1, 0), (2, 0), (3, 0), (7, 0), (6, 0), (5, 0), (4, 0)]⟩,
  ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 8, 10], 0#12, #v[(0, 0), (1, 0), (2, 0), (3, 0), (6, 0), (4, 0), (7, 0), (5, 0)]⟩,
  ⟨#v[0, 1, 2, 7, 4, 5, 3, 11, 8, 9, 10, 6], 0#12, #v[(0, 0), (1, 0), (3, 2), (7, 1), (4, 0), (5, 0), (2, 1), (6, 2)]⟩,
  ⟨#v[0, 1, 2, 11, 4, 5, 7, 6, 8, 9, 10, 3], 0#12, #v[(0, 0), (1, 0), (7, 0), (6, 0), (4, 0), (5, 0), (3, 0), (2, 0)]⟩,
  ⟨#v[0, 1, 2, 6, 4, 5, 11, 3, 8, 9, 10, 7], 0#12, #v[(0, 0), (1, 0), (6, 2), (2, 1), (4, 0), (5, 0), (7, 1), (3, 2)]⟩,
  ⟨#v[5, 1, 2, 3, 0, 8, 6, 7, 4, 9, 10, 11], 0#12, #v[(1, 1), (5, 2), (2, 0), (3, 0), (0, 2), (4, 1), (6, 0), (7, 0)]⟩,
  ⟨#v[8, 1, 2, 3, 5, 4, 6, 7, 0, 9, 10, 11], 0#12, #v[(5, 0), (4, 0), (2, 0), (3, 0), (1, 0), (0, 0), (6, 0), (7, 0)]⟩,
  ⟨#v[4, 1, 2, 3, 8, 0, 6, 7, 5, 9, 10, 11], 0#12, #v[(4, 1), (0, 2), (2, 0), (3, 0), (5, 2), (1, 1), (6, 0), (7, 0)]⟩,
]

private instance : DecidableEq CompactPhase
  | ⟨edges, corners⟩, ⟨otherEdges, otherCorners⟩ =>
    decidable_of_iff (edges = otherEdges ∧ corners = otherCorners) (by simp)

private instance : DecidableEq PhaseJobMove
  | ⟨edges, flips, corners⟩, ⟨otherEdges, otherFlips, otherCorners⟩ =>
    decidable_of_iff (edges = otherEdges ∧ flips = otherFlips ∧ corners = otherCorners) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem recordedPhaseHome_eq : recordedPhaseHome = CompactPhase.ofWord [] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem recordedPhaseMoves_eq (i : Fin 18) :
    recordedPhaseMoves[i.val] = phaseJobMove (turnAt i) := by
  fin_cases i <;> decide +kernel

def recordedPhase (w : List (Fin 18)) : CompactPhase :=
  w.foldl (fun p i => recordedPhaseMoves[i.val].step p) recordedPhaseHome

private theorem recordedPhase_eq (w : List (Fin 18)) :
    recordedPhase w = CompactPhase.ofWord (w.map turnAt) := by
  rw [← compactPhase_correct, compactPhase, ← recordedPhaseHome_eq, List.foldl_map, recordedPhase]
  congr 1
  funext p i
  rw [recordedPhaseMoves_eq, cachedPhaseJobMove_eq]

def recordedWordKey (w : List (Fin 18)) : CoverKey × TwistKey :=
  let p := recordedPhase w
  (p.edges, fun i => p.corners[i.val])

theorem recordedWordKey_eq (w : List (Fin 18)) : recordedWordKey w = jobKey (w.map turnAt) := by
  apply jobIndex_injective
  change (recordedPhase w).index = jobIndex (jobKey (w.map turnAt))
  rw [recordedPhase_eq, CompactPhase.ofWord_index]

end Rubik.Cube.Odd.HTM.WordCertificate
