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

def phase17ColumnRows17_49 : List RawColumnExpansion := [
  .full 6163 ⟨none, 6163, 0, false, 6163⟩,
  .full 6179 ⟨none, 6179, 0, false, 6179⟩,
  .full 6183 ⟨none, 6183, 0, false, 6183⟩,
  .full 6202 ⟨none, 6202, 0, false, 6202⟩,
  .full 6203 ⟨(some 2), 9112, 6, true, 6235⟩
]

private theorem phase17ColumnRows17_49_checked :
    phase17ColumnRows17_49.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_49_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_49 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_49_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
