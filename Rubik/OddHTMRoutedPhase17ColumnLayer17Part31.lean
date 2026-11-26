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

def phase17ColumnRows17_31 : List RawColumnExpansion := [
  .full 2001 ⟨none, 2001, 0, false, 2001⟩,
  .full 2012 ⟨(some 2), 1409, 0, false, 1409⟩,
  .full 2035 ⟨(some 2), 1339, 0, false, 1339⟩,
  .full 2036 ⟨none, 2036, 0, false, 2036⟩
]

private theorem phase17ColumnRows17_31_checked :
    phase17ColumnRows17_31.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_31_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_31 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_31_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
