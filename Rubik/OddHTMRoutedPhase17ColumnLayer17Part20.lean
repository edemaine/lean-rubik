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

def phase17ColumnRows17_20 : List RawColumnExpansion := [
  .replay ⟨1209, rawFullColumns, [⟨(some 4), 1546, 7, true, 63⟩, ⟨none, 1209, 0, false, 1209⟩]⟩,
  .full 1220 ⟨(some 0), 1080, 4, false, 30⟩,
  .full 1225 ⟨none, 1225, 0, false, 1225⟩,
  .replay ⟨1227, rawFullColumns, [⟨(some 2), 4245, 10, false, 1407⟩, ⟨none, 1227, 0, false, 1227⟩]⟩,
  .full 1230 ⟨none, 1230, 0, false, 1230⟩
]

private theorem phase17ColumnRows17_20_checked :
    phase17ColumnRows17_20.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_20_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_20 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_20_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
