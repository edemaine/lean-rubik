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

def phase17ColumnRows17_48 : List RawColumnExpansion := [
  .replay ⟨6076, rawFullColumns, [⟨(some 2), 8992, 6, true, 5879⟩, ⟨none, 6076, 0, false, 6076⟩]⟩,
  .full 6079 ⟨(some 1), 10401, 2, false, 1361⟩,
  .full 6081 ⟨(some 5), 1161, 0, false, 1161⟩,
  .full 6088 ⟨(some 0), 6415, 0, false, 6415⟩,
  .replay ⟨6089, rawFullColumns, [⟨(some 4), 6764, 0, false, 6764⟩, ⟨none, 6089, 0, false, 6089⟩]⟩,
  .full 6093 ⟨none, 6093, 0, false, 6093⟩,
  .full 6095 ⟨none, 6095, 0, false, 6095⟩,
  .full 6101 ⟨(some 2), 8894, 6, true, 359⟩
]

private theorem phase17ColumnRows17_48_checked :
    phase17ColumnRows17_48.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_48_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_48 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_48_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
