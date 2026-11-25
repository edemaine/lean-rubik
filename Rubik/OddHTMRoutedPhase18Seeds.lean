module

public import Rubik.OddHTMRoutedPhase18CoverChecked
public import Rubik.OddHTMRoutedPhase18Trace16
import Mathlib.Tactic

/-! The searched radius-15 and radius-16 rows fill the seeds used by the
18-turn phase-two cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

noncomputable def phase18SeedBits (i : Fin 24) : Nat :=
  let seed := phase18Seed i
  packSavedLanes (if seed.1 = 15 then phase18Layer15 seed.2 else phase18Layer16 seed.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem phase18Seed_full (i : Fin 24) :
    ((phase18Seed i).1 = 15 ∨ (phase18Seed i).1 = 16) ∧
      phase18SeedBits i = physicalBits := by
  fin_cases i <;> decide +kernel

theorem phase18Seeds_sound : Phase18SeedsSound := by
  intro i
  obtain ⟨radius, bits⟩ := phase18Seed_full i
  rw [← bits]
  rcases radius with h | h
  · rw [phase18SeedBits, ite_eq_left h, h]
    exact phase18Layer15_sound (phase18Seed i).2
  · have hm : (phase18Seed i).1 ≠ 15 := by omega
    rw [phase18SeedBits, ite_eq_right hm, h]
    exact phase18Layer16_sound (phase18Seed i).2

theorem phaseTwo_solvedBy_eighteen (g : preservedPhase) : SolvedBy 18 g.val :=
  phaseTwo_solvedBy_eighteen_of_seeds phase18Seeds_sound g

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
