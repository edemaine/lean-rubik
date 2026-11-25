module

public import Rubik.OddHTMRoutedPhaseSavedLanes
import Mathlib.Tactic

/-! Reuse an already checked phase-two trace in a second certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def mergeSavedLanes (prior added : SavedLanes) : SavedLanes :=
  Vector.ofFn fun m => prior[m.val] ||| added[m.val]

private theorem savedLane_testBit (row : SavedLanes) (edge : Fin 20160) (middle : Fin 24) :
    (savedLane row middle).testBit edge.val = (packSavedLanes row).testBit (bitIndex edge middle) := by
  have h := congrArg (fun x : Nat => x.testBit edge.val) (laneAt_packSavedLanes row middle)
  simpa only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true edge.isLt, Bool.true_and] using h.symm

theorem RowSound.merge_lanes {radius : Nat} {corner : Fin 40320} {prior added : SavedLanes}
    (hp : RowSound radius corner (packSavedLanes prior))
    (ha : RowSound radius corner (packSavedLanes added)) :
    RowSound radius corner (packSavedLanes (mergeSavedLanes prior added)) := by
  intro g hc mark
  let q := PairedPhaseTwo.coords g
  change (packSavedLanes (mergeSavedLanes prior added)).testBit (bitIndex q.2.1 q.2.2) = true at mark
  rw [← savedLane_testBit, savedLane, mergeSavedLanes, Vector.getElem_ofFn,
    Nat.testBit_mod_two_pow, decide_eq_true q.2.1.isLt, Bool.true_and, Nat.testBit_or] at mark
  have hd (row : SavedLanes) :
      row[q.2.2.val].testBit q.2.1.val = (packSavedLanes row).testBit (bitIndex q.2.1 q.2.2) := by
    rw [← savedLane_testBit, savedLane, Nat.testBit_mod_two_pow, decide_eq_true q.2.1.isLt, Bool.true_and]
  rw [hd prior, hd added] at mark
  exact (Bool.or_eq_true_iff.mp mark).elim (hp g hc) (ha g hc)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
