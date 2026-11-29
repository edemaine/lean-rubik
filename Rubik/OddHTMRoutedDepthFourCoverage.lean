module

public import Rubik.OddHTMKernelDepthFourChecked
public import Rubik.OddHTMRoutedDepthFourDelta16
import Mathlib.Tactic

/-! Connect the saved subgroup rows to the checked depth-four cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

noncomputable def checkDepthFourSeed (i : Fin 120) : Bool :=
  let (radius, corner) := depthFourSeed i
  if radius = 15 then packSavedLanes (depthFourLayer15 corner) == physicalBits
  else decide (radius = 16) && (packSavedLanes (depthFourLayer16 corner) == physicalBits)

theorem checkDepthFourSeed_sound (i : Fin 120) (checked : checkDepthFourSeed i = true) :
    RowSound (depthFourSeed i).1 (depthFourSeed i).2 physicalBits := by
  unfold checkDepthFourSeed at checked
  generalize depthFourSeed i = seed at checked ⊢
  obtain ⟨radius, corner⟩ := seed
  dsimp only at checked ⊢
  by_cases h : radius = 15
  · subst radius
    have bits : packSavedLanes (depthFourLayer15 corner) = physicalBits := by
      simpa only [ite_true, beq_iff_eq] using checked
    exact bits ▸ depthFourLayer15_sound corner
  · have test : (decide (radius = 16) && (packSavedLanes (depthFourLayer16 corner) == physicalBits)) = true := by
      simpa only [h, ite_false] using checked
    obtain ⟨eq, full⟩ := Bool.and_eq_true_iff.mp test
    have found : radius = 16 := of_decide_eq_true eq
    subst radius
    exact beq_iff_eq.mp full ▸ depthFourLayer16_sound corner

private theorem depthFourEntry_length (i : Fin 16) : (depthFourEntry i).moves.length = 4 := by
  fin_cases i <;> decide +kernel

noncomputable def depthFourPartialProbes (i : Fin 72) : List (RowPull × Nat) :=
  (depthFourPartialEntries i).map fun j =>
    let entry := depthFourEntry j
    let c := routedCornerImage entry.shift (depthFourPartialCorner i)
    (RowPull.ofMoves entry.shift, packSavedLanes (depthFourLayer16 c))

theorem checkDepthFourPartial_sound (i : Fin 72) (check : checkCosetRow 0 (depthFourPartialProbes i) = true) :
    CosetRowSound (depthFourPosition depthFourBase) 20 (depthFourPartialCorner i) physicalBits := by
  apply CosetRowSound.of_checked_sources _ check
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact translatedRowSound_of_entry (depthFourEntries_checked j) (depthFourLayer16_sound _)
    (by rw [depthFourEntry_length]; decide)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
