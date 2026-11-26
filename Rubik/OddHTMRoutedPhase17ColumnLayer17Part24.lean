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

def phase17ColumnRows17_24 : List RawColumnExpansion := [
  .full 1359 ⟨none, 1359, 0, false, 1359⟩,
  .replay ⟨1376, rawFullColumns, [⟨(some 0), 1045, 0, false, 1045⟩, ⟨none, 1376, 0, false, 1376⟩]⟩,
  .full 1380 ⟨(some 2), 3787, 10, true, 1844⟩,
  .replay ⟨1382, rawFullColumns, [⟨(some 4), 1983, 10, false, 953⟩, ⟨none, 1382, 0, false, 1382⟩]⟩,
  .replay ⟨1387, rawFullColumns, [⟨(some 9), 33049, 7, true, 6210⟩, ⟨none, 1387, 0, false, 1387⟩]⟩
]

private theorem phase17ColumnRows17_24_checked :
    phase17ColumnRows17_24.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_24_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_24 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_24_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
