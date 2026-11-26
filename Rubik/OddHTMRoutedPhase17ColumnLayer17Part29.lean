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

def phase17ColumnRows17_29 : List RawColumnExpansion := [
  .replay ⟨1869, rawFullColumns, [⟨(some 6), 27068, 13, true, 6644⟩, ⟨none, 1869, 0, false, 1869⟩]⟩,
  .full 1884 ⟨none, 1884, 0, false, 1884⟩,
  .replay ⟨1889, rawFullColumns, [⟨(some 8), 3090, 0, false, 3090⟩, ⟨none, 1889, 0, false, 1889⟩]⟩,
  .replay ⟨1916, rawFullColumns, [⟨(some 5), 21819, 4, false, 5219⟩, ⟨none, 1916, 0, false, 1916⟩]⟩
]

private theorem phase17ColumnRows17_29_checked :
    phase17ColumnRows17_29.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_29_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_29 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_29_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
