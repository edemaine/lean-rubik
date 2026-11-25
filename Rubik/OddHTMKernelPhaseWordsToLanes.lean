module

public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMRoutedPhaseSavedLanes
import Mathlib.Tactic

/-! Replay small additions to a subgroup layer as individual position words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def CosetSolutionWord.savedLanes (words : List CosetSolutionWord) (corner : Fin 40320) : SavedLanes :=
  Vector.ofFn fun m => laneAt (CosetSolutionWord.rows words corner) m

private theorem laneAt_testBit_eq (bits : Nat) (e : Fin 20160) (m : Fin 24) :
    (laneAt bits m).testBit e.val = bits.testBit (bitIndex e m) := by
  simp only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true e.isLt, Bool.true_and]

private theorem CosetSolutionWord.savedLanes_testBit (words : List CosetSolutionWord)
    (corner : Fin 40320) (e : Fin 20160) (m : Fin 24) :
    (packSavedLanes (CosetSolutionWord.savedLanes words corner)).testBit (bitIndex e m) =
      (CosetSolutionWord.rows words corner).testBit (bitIndex e m) := by
  rw [← laneAt_testBit_eq _ e m, laneAt_packSavedLanes, ← laneAt_testBit_eq (CosetSolutionWord.rows words corner) e m]
  simp only [savedLane, CosetSolutionWord.savedLanes, Vector.getElem_ofFn, Nat.testBit_mod_two_pow,
    decide_eq_true e.isLt, Bool.true_and, Fin.eta]

theorem CosetSolutionWord.phase_savedLanes_sound {words : List CosetSolutionWord} {radius : Nat}
    (checked : words.all (CosetSolutionWord.check [] radius) = true) (corner : Fin 40320) :
    RowSound radius corner (packSavedLanes (CosetSolutionWord.savedLanes words corner)) := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  have matchBit := (CosetSolutionWord.savedLanes_testBit words corner q.2.1 q.2.2).symm.trans marked
  have direct := CosetSolutionWord.rows_sound (base := 1) (by rw [List.map_nil, eval_nil, inv_one])
    checked corner g hc matchBit
  have solved : SolvedBy radius g.val := by simpa only [one_mul, Subgroup.coe_inv, inv_inv] using direct.2
  exact ⟨g.property.2, by simpa only [one_mul] using solvedBy_inverse solved⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
