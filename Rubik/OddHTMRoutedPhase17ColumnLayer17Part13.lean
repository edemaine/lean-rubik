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

def phase17ColumnRows17_13 : List RawColumnExpansion := [
  .replay ⟨928, rawFullColumns, [⟨(some 2), 3712, 10, true, 1469⟩, ⟨none, 928, 0, false, 928⟩]⟩,
  .full 945 ⟨(some 0), 876, 0, false, 876⟩,
  .full 949 ⟨(some 2), 3618, 13, false, 26⟩,
  .replay ⟨953, rawFullColumns, [⟨none, 953, 0, false, 953⟩, ⟨(some 0), 870, 9, true, 152⟩]⟩
]

private theorem phase17ColumnRows17_13_checked :
    phase17ColumnRows17_13.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_13_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_13 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
