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

def phase17ColumnRows17_42 : List RawColumnExpansion := [
  .full 5255 ⟨none, 5255, 0, false, 5255⟩,
  .replay ⟨5263, rawFullColumns, [⟨(some 5), 2377, 0, false, 2377⟩, ⟨(some 0), 5200, 0, false, 5200⟩]⟩,
  .full 5271 ⟨(some 2), 5062, 13, true, 123⟩,
  .full 5329 ⟨(some 2), 5342, 6, false, 1184⟩,
  .full 5345 ⟨(some 3), 5334, 5, true, 295⟩,
  .full 5348 ⟨(some 2), 5339, 0, false, 5339⟩,
  .full 5357 ⟨(some 1), 11849, 0, false, 11849⟩
]

private theorem phase17ColumnRows17_42_checked :
    phase17ColumnRows17_42.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_42_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_42 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_42_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
