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

def phase17ColumnRows17_36 : List RawColumnExpansion := [
  .full 2383 ⟨(some 2), 2166, 13, false, 73⟩,
  .full 2521 ⟨(some 2), 2570, 9, true, 1158⟩,
  .full 2577 ⟨none, 2577, 0, false, 2577⟩,
  .replay ⟨2592, rawFullColumns, [⟨(some 0), 4868, 10, false, 2372⟩, ⟨none, 2592, 0, false, 2592⟩]⟩,
  .full 2596 ⟨none, 2596, 0, false, 2596⟩,
  .full 2605 ⟨(some 2), 2625, 10, false, 1161⟩,
  .full 2607 ⟨(some 0), 4859, 10, true, 2145⟩
]

private theorem phase17ColumnRows17_36_checked :
    phase17ColumnRows17_36.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_36_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_36 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_36_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
