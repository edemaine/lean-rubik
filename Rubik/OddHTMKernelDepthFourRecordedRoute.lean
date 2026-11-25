module

public import Rubik.OddHTMKernelDepthFourData
public import Rubik.OddHTMKernelRecordedCosetRow
import Mathlib.Tactic

/-! Replay corner routes using individual images from factorial ranks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def depthFourRecordedAdjustment (i : Fin 8) : Vector (Fin 8) 8 :=
  (#v[#v[0, 1, 2, 3, 4, 5, 6, 7], #v[6, 7, 4, 5, 2, 3, 0, 1], #v[3, 2, 1, 0, 7, 6, 5, 4], #v[5, 4, 7, 6, 1, 0, 3, 2], #v[6, 7, 4, 5, 2, 3, 0, 1], #v[0, 1, 2, 3, 4, 5, 6, 7], #v[5, 4, 7, 6, 1, 0, 3, 2], #v[3, 2, 1, 0, 7, 6, 5, 4]] : Vector (Vector (Fin 8) 8) 8)[i.val]

private theorem depthFourRecordedAdjustment_eq (axis : Fin 8) :
    depthFourRecordedAdjustment axis = cornerAdjustmentImages (depthFourAdjustment axis) := by
  fin_cases axis <;> decide +kernel

private theorem depthFourRecordedAdjustment_spec (axis : Fin 8) (i : Fin 8) :
    (depthFourRecordedAdjustment axis)[i.val] = corners (routedPhaseWord (depthFourAdjustment axis)) i := by
  rw [depthFourRecordedAdjustment_eq]
  exact cornerAdjustmentImages_spec _ _

/-- Check the conjugated corner and its translation using the recorded images. -/
def checkDepthFourRecordedRoute (blockIndex : Fin 80) (block : Nat) : Bool :=
  (List.finRange 504).all fun i =>
    let code := depthFourRouteCode block i
    let axis := depthFourRouteAxis code
    let src := phase18BlockCorner blockIndex i
    let conjugated := depthFourRouteConjugate code
    let dst := depthFourRowCorner (depthFourDirectRow (depthFourRouteRow code))
    checkRecordedOrbitCorner (depthFourAxis axis) false src conjugated &&
      checkRecordedCornerTranslation (depthFourRecordedAdjustment axis) conjugated dst

/-- Recorded image checks certify the original route predicate. -/
theorem checkDepthFourRecordedRoute_sound {b : Fin 80} {block : Nat}
    (checked : checkDepthFourRecordedRoute b block = true) :
    checkDepthFourRoute depthFourAxis depthFourAdjustment depthFourDirectRow b block = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have test := List.all_eq_true.mp checked i hi
  simp only [Bool.and_eq_true] at test
  rcases test with ⟨orbit, translation⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, beq_iff_eq.mpr (recordedCornerTranslation_eq (depthFourRecordedAdjustment_spec _) translation)⟩
  rwa [checkRecordedOrbitCorner_eq] at orbit

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
