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

def phase17ColumnRows17_22 : List RawColumnExpansion := [
  .replay ⟨1280, rawFullColumns, [⟨(some 7), 6288, 6, false, 790⟩, ⟨none, 1280, 0, false, 1280⟩]⟩,
  .full 1294 ⟨(some 7), 6308, 0, false, 6308⟩,
  .replay ⟨1306, rawFullColumns, [⟨(some 1), 15706, 11, false, 1310⟩, ⟨none, 1306, 0, false, 1306⟩]⟩,
  .full 1307 ⟨(some 9), 32986, 7, true, 5855⟩,
  .full 1309 ⟨none, 1309, 0, false, 1309⟩,
  .full 1310 ⟨(some 2), 4214, 1, false, 2523⟩
]

private theorem phase17ColumnRows17_22_checked :
    phase17ColumnRows17_22.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_22_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_22 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_22_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
