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

def phase17ColumnRows17_4 : List RawColumnExpansion := [
  .replay ⟨179, rawFullColumns, [⟨(some 4), 656, 11, false, 334⟩, ⟨none, 179, 0, false, 179⟩]⟩,
  .full 183 ⟨(some 4), 670, 11, false, 320⟩,
  .full 191 ⟨(some 2), 54, 0, true, 30⟩,
  .full 193 ⟨(some 2), 97, 10, false, 73⟩,
  .replay ⟨203, rawFullColumns, [⟨(some 2), 107, 0, true, 63⟩, ⟨none, 203, 0, false, 203⟩]⟩,
  .replay ⟨214, rawFullColumns, [⟨(some 3), 495, 11, true, 63⟩, ⟨(some 0), 173, 0, false, 173⟩]⟩
]

private theorem phase17ColumnRows17_4_checked :
    phase17ColumnRows17_4.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_4_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_4 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
