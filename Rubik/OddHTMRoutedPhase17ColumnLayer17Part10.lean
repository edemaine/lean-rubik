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

def phase17ColumnRows17_10 : List RawColumnExpansion := [
  .replay ⟨828, rawFullColumns, [⟨(some 5), 21230, 6, false, 5219⟩, ⟨none, 828, 0, false, 828⟩]⟩,
  .full 848 ⟨none, 848, 0, false, 848⟩,
  .full 853 ⟨none, 853, 0, false, 853⟩,
  .replay ⟨855, rawFullColumns, [⟨(some 2), 3694, 13, false, 1469⟩, ⟨none, 855, 0, false, 855⟩]⟩,
  .full 857 ⟨none, 857, 0, false, 857⟩,
  .full 861 ⟨none, 861, 0, false, 861⟩
]

private theorem phase17ColumnRows17_10_checked :
    phase17ColumnRows17_10.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_10_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_10 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
