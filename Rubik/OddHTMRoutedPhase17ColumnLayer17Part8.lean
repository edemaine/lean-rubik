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

def phase17ColumnRows17_8 : List RawColumnExpansion := [
  .full 476 ⟨none, 476, 0, false, 476⟩,
  .full 479 ⟨none, 479, 0, false, 479⟩,
  .full 582 ⟨(some 1), 16422, 3, false, 5444⟩,
  .full 678 ⟨(some 2), 223, 0, false, 223⟩,
  .full 727 ⟨none, 727, 0, false, 727⟩,
  .replay ⟨729, rawFullColumns, [⟨(some 6), 26169, 15, false, 1031⟩, ⟨none, 729, 0, false, 729⟩]⟩,
  .full 738 ⟨(some 0), 722, 4, false, 288⟩,
  .replay ⟨740, rawFullColumns, [⟨(some 8), 1388, 0, false, 1388⟩, ⟨(some 4), 1673, 0, true, 1149⟩, ⟨(some 0), 720, 8, false, 2⟩]⟩,
  .replay ⟨748, rawFullColumns, [⟨(some 2), 4119, 0, true, 1019⟩, ⟨none, 748, 0, false, 748⟩]⟩
]

private theorem phase17ColumnRows17_8_checked :
    phase17ColumnRows17_8.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_8_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_8 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
