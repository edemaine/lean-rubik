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

def phase17ColumnRows17_44 : List RawColumnExpansion := [
  .full 5490 ⟨none, 5490, 0, false, 5490⟩,
  .full 5508 ⟨(some 2), 5421, 1, true, 2301⟩,
  .replay ⟨5510, rawFullColumns, [⟨(some 8), 39831, 8, true, 6635⟩, ⟨(some 0), 5554, 11, false, 5510⟩]⟩,
  .full 5516 ⟨none, 5516, 0, false, 5516⟩,
  .full 5519 ⟨(some 2), 5406, 5, true, 145⟩,
  .full 5622 ⟨(some 0), 5441, 0, false, 5441⟩,
  .replay ⟨5718, rawFullColumns, [⟨(some 0), 5345, 0, false, 5345⟩, ⟨none, 5718, 0, false, 5718⟩]⟩,
  .full 5793 ⟨none, 5793, 0, false, 5793⟩
]

private theorem phase17ColumnRows17_44_checked :
    phase17ColumnRows17_44.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_44_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_44 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_44_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
