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

def phase17ColumnRows17_3 : List RawColumnExpansion := [
  .replay ⟨148, rawFullColumns, [⟨(some 1), 15988, 5, true, 1821⟩, ⟨none, 148, 0, false, 148⟩]⟩,
  .full 160 ⟨(some 0), 223, 0, false, 223⟩,
  .full 164 ⟨none, 164, 0, false, 164⟩,
  .full 167 ⟨(some 2), 26, 0, false, 26⟩
]

private theorem phase17ColumnRows17_3_checked :
    phase17ColumnRows17_3.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_3_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_3 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
