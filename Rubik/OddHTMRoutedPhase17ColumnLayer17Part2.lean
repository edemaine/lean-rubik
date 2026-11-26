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

def phase17ColumnRows17_2 : List RawColumnExpansion := [
  .replay ⟨72, rawFullColumns, [⟨(some 5), 22398, 6, false, 2377⟩, ⟨(some 0), 68, 0, false, 68⟩]⟩,
  .full 73 ⟨none, 73, 0, false, 73⟩,
  .full 76 ⟨(some 2), 580, 10, false, 123⟩,
  .full 78 ⟨none, 78, 0, false, 78⟩,
  .full 90 ⟨(some 2), 594, 12, true, 145⟩,
  .full 102 ⟨none, 102, 0, false, 102⟩,
  .replay ⟨121, rawFullColumns, [⟨(some 8), 4729, 4, false, 404⟩, ⟨(some 0), 141, 0, true, 137⟩]⟩,
  .full 126 ⟨(some 2), 79, 0, false, 79⟩,
  .full 127 ⟨(some 2), 78, 0, false, 78⟩,
  .full 128 ⟨none, 128, 0, false, 128⟩,
  .full 129 ⟨none, 129, 0, false, 129⟩,
  .full 140 ⟨(some 5), 22461, 13, true, 5205⟩
]

private theorem phase17ColumnRows17_2_checked :
    phase17ColumnRows17_2.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_2_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_2 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
