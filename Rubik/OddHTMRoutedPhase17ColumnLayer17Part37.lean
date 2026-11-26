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

def phase17ColumnRows17_37 : List RawColumnExpansion := [
  .full 2637 ⟨(some 1), 17756, 15, false, 6415⟩,
  .full 2638 ⟨none, 2638, 0, false, 2638⟩,
  .full 2663 ⟨none, 2663, 0, false, 2663⟩,
  .full 2719 ⟨(some 4), 2166, 13, false, 73⟩,
  .full 2728 ⟨(some 2), 2853, 10, false, 1365⟩,
  .full 2755 ⟨(some 2), 2779, 10, false, 1362⟩,
  .full 2760 ⟨(some 0), 4580, 10, true, 1386⟩
]

private theorem phase17ColumnRows17_37_checked :
    phase17ColumnRows17_37.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_37_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_37 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_37_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
