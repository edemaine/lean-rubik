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

def phase17ColumnRows17_39 : List RawColumnExpansion := [
  .full 3389 ⟨none, 3389, 0, false, 3389⟩,
  .full 3403 ⟨(some 2), 3505, 0, true, 3385⟩,
  .replay ⟨3406, rawFullColumns, [⟨(some 4), 2920, 7, true, 1469⟩, ⟨none, 3406, 0, false, 3406⟩]⟩,
  .full 3407 ⟨none, 3407, 0, false, 3407⟩,
  .full 3446 ⟨none, 3446, 0, false, 3446⟩,
  .full 3476 ⟨(some 4), 2972, 7, true, 2227⟩,
  .full 3509 ⟨none, 3509, 0, false, 3509⟩
]

private theorem phase17ColumnRows17_39_checked :
    phase17ColumnRows17_39.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_39_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_39 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
