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

def phase17ColumnRows17_25 : List RawColumnExpansion := [
  .full 1391 ⟨(some 6), 26573, 8, true, 2375⟩,
  .replay ⟨1403, rawFullColumns, [⟨(some 1), 15803, 11, false, 1407⟩, ⟨none, 1403, 0, false, 1403⟩]⟩,
  .full 1405 ⟨none, 1405, 0, false, 1405⟩,
  .full 1410 ⟨(some 2), 3829, 3, true, 1237⟩,
  .full 1423 ⟨(some 2), 3798, 6, false, 1950⟩
]

private theorem phase17ColumnRows17_25_checked :
    phase17ColumnRows17_25.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_25_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_25 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_25_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
