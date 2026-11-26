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

def phase17ColumnRows17_55 : List RawColumnExpansion := [
  .full 6802 ⟨(some 5), 1888, 0, false, 1888⟩,
  .replay ⟨6818, rawFullColumns, [⟨(some 4), 9686, 11, true, 9046⟩, ⟨none, 6818, 0, false, 6818⟩]⟩,
  .full 6833 ⟨(some 2), 6023, 1, true, 935⟩,
  .full 6869 ⟨(some 2), 6150, 9, false, 359⟩,
  .full 6877 ⟨(some 2), 6165, 0, false, 6165⟩,
  .full 6879 ⟨none, 6879, 0, false, 6879⟩,
  .replay ⟨6881, rawFullColumns, [⟨(some 9), 6899, 5, true, 6635⟩, ⟨(some 0), 7062, 3, false, 5510⟩]⟩,
  .full 6904 ⟨(some 2), 6213, 0, false, 6213⟩
]

private theorem phase17ColumnRows17_55_checked :
    phase17ColumnRows17_55.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_55_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_55 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_55_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
