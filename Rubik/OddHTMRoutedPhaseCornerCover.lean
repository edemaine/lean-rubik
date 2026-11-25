module

public import Rubik.OddHTMRoutedPhaseComplete
public import Rubik.OddHTMRoutedPhaseMoves
import Rubik.OddHTMSymmetry
import Mathlib.Tactic

/-! Transport a certified full corner row by short backward paths in the
corner coordinate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def pullCorners (turns : List (Fin 10)) (target : Fin 40320) : Fin 40320 :=
  turns.foldl (fun c i => recordedMoves[i.val].pull.corner c) target

theorem RowSound.full_corner_path {radius : Nat} {seed target : Fin 40320}
    (row : RowSound radius seed physicalBits) (turns : List (Fin 10))
    (path : pullCorners turns target = seed) :
    RowSound (radius + turns.length) target physicalBits := by
  induction turns generalizing target with
  | nil =>
    change target = seed at path
    subst target
    simpa only [List.length_nil, Nat.add_zero] using row
  | cons i tail ih =>
    let prior := recordedMoves[i.val].pull.corner target
    have hp : pullCorners tail prior = seed := path
    have hstep :
        (step (recordedInverse i) (target, 0, 0)).1 = prior :=
      ((recordedPulls_valid i).corner (target, 0, 0)).symm
    have h := RowSound.full_prepass (ht := recordedTurn_mem i) (ih hp) hstep
    simpa only [List.length_cons, Nat.add_assoc] using h

/-- Offline paths from the listed corner permutations back to corner zero. -/
def cornerZeroPaths : List (Fin 40320 × List (Fin 10)) := [
  (0, []),
  (20, [0]),
  (165, [0, 2]),
  (217, [2]),
  (233, [2, 0]),
  (308, [0, 3]),
  (429, [0, 4]),
  (553, [4]),
  (569, [4, 0]),
  (672, [3]),
  (692, [3, 0]),
  (1370, [3, 8]),
  (1971, [4, 8]),
  (2252, [0, 8]),
  (3773, [2, 8]),
  (4368, [8]),
  (4388, [8, 0]),
  (4781, [8, 2]),
  (4875, [8, 4]),
  (4994, [8, 3]),
  (7926, [5]),
  (7941, [5, 0]),
  (8143, [5, 2]),
  (8174, [9, 5]),
  (8479, [5, 4]),
  (8598, [5, 3]),
  (8657, [0, 5]),
  (9406, [5, 8]),
  (10435, [2, 9]),
  (13374, [1, 5]),
  (13928, [9, 7]),
  (14233, [4, 1]),
  (15450, [3, 9]),
  (15840, [1]),
  (15860, [1, 0]),
  (15990, [7, 1]),
  (16057, [1, 2]),
  (16128, [6, 1]),
  (16254, [5, 1]),
  (16393, [1, 4]),
  (16512, [1, 3]),
  (17346, [8, 6]),
  (17592, [9, 1]),
  (20088, [1, 8]),
  (21750, [1, 7]),
  (22326, [7]),
  (22341, [7, 0]),
  (22378, [8, 7]),
  (22543, [7, 2]),
  (22879, [7, 4]),
  (22998, [7, 3]),
  (24586, [7, 8]),
  (25820, [0, 9]),
  (26162, [9, 6]),
  (26568, [8, 1]),
  (27360, [6]),
  (27380, [6, 0]),
  (27577, [6, 2]),
  (27648, [1, 6]),
  (27913, [6, 4]),
  (28032, [6, 3]),
  (29586, [6, 8]),
  (30475, [9, 2]),
  (30480, [9]),
  (30500, [9, 0]),
  (30757, [9, 4]),
  (30930, [9, 3]),
  (31272, [1, 9]),
  (32642, [6, 9]),
  (33614, [5, 9]),
  (34208, [7, 9]),
  (34580, [0, 6]),
  (34848, [9, 8]),
  (35232, [3, 1]),
  (35557, [4, 9]),
  (36790, [8, 5]),
  (36937, [2, 1]),
  (39617, [0, 7])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cornerZeroPaths_checked :
    cornerZeroPaths.all (fun (c, w) => decide (w.length ≤ 2) && (pullCorners w c == 0)) = true := by
  decide +kernel

def cornerZeroNeighbors : List (Fin 40320) := cornerZeroPaths.map Prod.fst

theorem cornerZeroNeighbors_solvedBy_seventeen (seed : RowSound 15 0 physicalBits)
    (g : preservedPhase) (h : (PairedPhaseTwo.coords g).1 ∈ cornerZeroNeighbors) :
    SolvedBy 17 g.val := by
  obtain ⟨⟨c, w⟩, hm, hc⟩ := List.mem_map.mp h
  have hw := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cornerZeroPaths_checked (c, w) hm)
  have hlen : w.length ≤ 2 := of_decide_eq_true hw.1
  have hr : RowSound 17 c physicalBits :=
    (seed.full_corner_path w (beq_iff_eq.mp hw.2)).mono (by omega)
  have hg : SolvedBy 17 g.val⁻¹ := by
    simpa only [one_mul] using
      (hr g hc.symm (physicalBits_marked (PairedPhaseTwo.coords g).2.1
        (PairedPhaseTwo.coords g).2.2)).2
  simpa only [inv_inv] using solvedBy_inverse hg

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
