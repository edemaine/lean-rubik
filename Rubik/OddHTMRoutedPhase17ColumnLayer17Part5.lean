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

def phase17ColumnRows17_5 : List RawColumnExpansion := [
  .full 223 ⟨none, 223, 0, false, 223⟩,
  .full 292 ⟨(some 2), 301, 11, false, 293⟩,
  .full 295 ⟨none, 295, 0, false, 295⟩,
  .full 316 ⟨none, 316, 0, false, 316⟩,
  .replay ⟨319, rawFullColumns, [⟨(some 9), 30319, 13, false, 967⟩, ⟨none, 319, 0, false, 319⟩]⟩
]

private theorem phase17ColumnRows17_5_checked :
    phase17ColumnRows17_5.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_5_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_5 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
