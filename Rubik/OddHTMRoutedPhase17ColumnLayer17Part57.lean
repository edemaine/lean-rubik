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

def phase17ColumnRows17_57 : List RawColumnExpansion := [
  .replay ⟨7047, rawFullColumns, [⟨(some 0), 6899, 5, true, 6635⟩, ⟨none, 7047, 0, false, 7047⟩]⟩,
  .full 7048 ⟨(some 2), 6453, 0, false, 6453⟩,
  .replay ⟨7052, rawFullColumns, [⟨none, 7052, 0, false, 7052⟩, ⟨(some 0), 6888, 5, true, 35⟩]⟩,
  .full 7064 ⟨(some 2), 6368, 1, true, 867⟩,
  .replay ⟨7106, rawFullColumns, [⟨(some 2), 5909, 9, false, 5879⟩, ⟨none, 7106, 0, false, 7106⟩]⟩,
  .full 7136 ⟨none, 7136, 0, false, 7136⟩
]

private theorem phase17ColumnRows17_57_checked :
    phase17ColumnRows17_57.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_57_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_57 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_57_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
