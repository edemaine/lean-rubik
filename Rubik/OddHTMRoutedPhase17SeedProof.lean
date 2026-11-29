module

public import Rubik.OddHTMKernelPhase17CoverData
public import Rubik.OddHTMRoutedPhase17Delta17
import Mathlib.Tactic

/-! The replay gives full seed rows at radii fifteen and sixteen, and partial rows at seventeen. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

noncomputable def checkStoredPhase17Seed (i : Fin 121) : Bool :=
  let (radius, c) := phase17Seed i
  if radius = 15 then packSavedLanes (phase17Layer15 c) == physicalBits
  else if radius = 16 then packSavedLanes (phase17Layer16 c) == physicalBits
  else decide (radius = 17) && checkCompleteRow c (packSavedLanes (phase17Layer17 c))

theorem storedPhase17Seed_sound (i : Fin 121) (checked : checkStoredPhase17Seed i = true) :
    Phase17SeedSound (phase17Seed i) := by
  unfold checkStoredPhase17Seed at checked
  generalize phase17Seed i = seed at checked ⊢
  obtain ⟨r, c⟩ := seed
  simp only [Phase17SeedSound]
  dsimp only at checked ⊢
  by_cases h15 : r = 15
  · subst r
    have bits : packSavedLanes (phase17Layer15 c) = physicalBits := by
      simpa only [ite_true, beq_iff_eq] using checked
    rw [ite_eq_left (by decide : 15 ≤ 16)]
    exact bits ▸ phase17Layer15_sound c
  · by_cases h16 : r = 16
    · subst r
      have bits : packSavedLanes (phase17Layer16 c) = physicalBits := by
        simpa only [h15, ite_true, ite_false, beq_iff_eq] using checked
      rw [ite_eq_left (by decide : 16 ≤ 16)]
      exact bits ▸ phase17Layer16_sound c
    · have test : (decide (r = 17) && checkCompleteRow c (packSavedLanes (phase17Layer17 c))) = true := by
        simpa only [h15, h16, ite_false] using checked
      obtain ⟨hr, complete⟩ := Bool.and_eq_true_iff.mp test
      have radius := of_decide_eq_true hr
      subst r
      rw [ite_eq_right (by decide : ¬17 ≤ 16)]
      exact RemainingRowSound.of_checked (phase17Layer17_sound c) complete

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
