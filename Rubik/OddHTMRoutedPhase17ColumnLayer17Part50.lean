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

def phase17ColumnRows17_50 : List RawColumnExpansion := [
  .full 6211 ⟨none, 6211, 0, false, 6211⟩,
  .full 6225 ⟨(some 4), 6925, 5, false, 6267⟩,
  .full 6267 ⟨none, 6267, 0, false, 6267⟩
]

private theorem phase17ColumnRows17_50_checked :
    phase17ColumnRows17_50.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_50_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_50 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_50_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
