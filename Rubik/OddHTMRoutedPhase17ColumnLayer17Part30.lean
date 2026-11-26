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

def phase17ColumnRows17_30 : List RawColumnExpansion := [
  .full 1926 ⟨none, 1926, 0, false, 1926⟩,
  .full 1930 ⟨none, 1930, 0, false, 1930⟩,
  .full 1949 ⟨(some 2), 1367, 0, false, 1367⟩,
  .full 1977 ⟨(some 0), 1884, 0, false, 1884⟩,
  .replay ⟨1979, rawFullColumns, [⟨(some 1), 17104, 14, true, 5873⟩, ⟨none, 1979, 0, false, 1979⟩]⟩
]

private theorem phase17ColumnRows17_30_checked :
    phase17ColumnRows17_30.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_30_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_30 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_30_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
