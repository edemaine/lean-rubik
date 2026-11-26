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

def phase17ColumnRows17_12 : List RawColumnExpansion := [
  .full 918 ⟨none, 918, 0, false, 918⟩,
  .full 922 ⟨none, 922, 0, false, 922⟩,
  .full 924 ⟨none, 924, 0, false, 924⟩
]

private theorem phase17ColumnRows17_12_checked :
    phase17ColumnRows17_12.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_12_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_12 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
