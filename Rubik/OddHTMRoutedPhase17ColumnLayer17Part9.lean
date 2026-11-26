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

def phase17ColumnRows17_9 : List RawColumnExpansion := [
  .full 756 ⟨none, 756, 0, false, 756⟩,
  .full 760 ⟨(some 8), 1361, 0, false, 1361⟩,
  .replay ⟨786, rawFullColumns, [⟨(some 4), 1625, 0, true, 1293⟩, ⟨(some 0), 794, 10, false, 290⟩, ⟨(some 8), 1338, 0, false, 1338⟩]⟩,
  .full 788 ⟨(some 2), 4138, 0, true, 1246⟩,
  .full 790 ⟨(some 0), 797, 10, false, 293⟩,
  .full 791 ⟨none, 791, 0, false, 791⟩
]

private theorem phase17ColumnRows17_9_checked :
    phase17ColumnRows17_9.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_9_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_9 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
