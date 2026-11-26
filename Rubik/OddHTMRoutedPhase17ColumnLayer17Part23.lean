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

def phase17ColumnRows17_23 : List RawColumnExpansion := [
  .replay ⟨1319, rawFullColumns, [⟨(some 1), 15719, 11, false, 1305⟩, ⟨none, 1319, 0, false, 1319⟩]⟩,
  .replay ⟨1338, rawFullColumns, [⟨(some 2), 3733, 3, true, 865⟩, ⟨(some 0), 962, 6, false, 290⟩]⟩,
  .full 1340 ⟨(some 2), 3737, 0, true, 2301⟩,
  .full 1351 ⟨(some 5), 21547, 4, true, 6308⟩,
  .full 1355 ⟨none, 1355, 0, false, 1355⟩,
  .full 1356 ⟨(some 3), 4344, 7, false, 26⟩
]

private theorem phase17ColumnRows17_23_checked :
    phase17ColumnRows17_23.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_23_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_23 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_23_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
