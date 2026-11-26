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

def phase17ColumnRows17_45 : List RawColumnExpansion := [
  .full 5823 ⟨(some 8), 36615, 1, true, 1139⟩,
  .replay ⟨5825, rawFullColumns, [⟨(some 8), 36617, 1, true, 1289⟩, ⟨none, 5825, 0, false, 5825⟩]⟩,
  .replay ⟨5842, rawFullColumns, [⟨(some 7), 25996, 8, false, 2066⟩, ⟨none, 5842, 0, false, 5842⟩]⟩,
  .replay ⟨5876, rawFullColumns, [⟨(some 5), 1077, 10, true, 1019⟩, ⟨none, 5876, 0, false, 5876⟩]⟩
]

private theorem phase17ColumnRows17_45_checked :
    phase17ColumnRows17_45.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_45_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_45 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_45_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
