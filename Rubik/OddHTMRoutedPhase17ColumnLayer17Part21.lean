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

def phase17ColumnRows17_21 : List RawColumnExpansion := [
  .full 1241 ⟨none, 1241, 0, false, 1241⟩,
  .full 1245 ⟨none, 1245, 0, false, 1245⟩,
  .full 1259 ⟨none, 1259, 0, false, 1259⟩,
  .replay ⟨1264, rawFullColumns, [⟨(some 5), 21437, 10, false, 5219⟩, ⟨none, 1264, 0, false, 1264⟩]⟩,
  .full 1271 ⟨(some 6), 26468, 7, false, 7867⟩
]

private theorem phase17ColumnRows17_21_checked :
    phase17ColumnRows17_21.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_21_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_21 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_21_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
