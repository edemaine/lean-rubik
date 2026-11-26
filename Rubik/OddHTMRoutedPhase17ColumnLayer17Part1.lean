module

public import Rubik.OddHTMRoutedPhaseMoveOrbitExpansion
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbit
public import Rubik.OddHTMRoutedPhase17ColumnLayer16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

set_option Elab.async false

def phase17ColumnRows17_1 : List RawColumnExpansion := [
  .full 39 ⟨(some 8), 4357, 12, false, 876⟩,
  .full 50 ⟨(some 2), 532, 10, true, 123⟩,
  .replay ⟨60, rawFullColumns, [⟨(some 3), 656, 11, false, 334⟩, ⟨none, 60, 0, false, 60⟩]⟩,
  .replay ⟨63, rawFullColumns, [⟨(some 0), 83, 0, false, 83⟩, ⟨none, 63, 0, false, 63⟩]⟩,
  .full 66 ⟨(some 2), 537, 11, false, 359⟩,
  .full 69 ⟨none, 69, 0, false, 69⟩
]

private theorem phase17ColumnRows17_1_checked :
    phase17ColumnRows17_1.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_1_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_1 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
