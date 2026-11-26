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

def phase17ColumnRows17_11 : List RawColumnExpansion := [
  .full 862 ⟨none, 862, 0, false, 862⟩,
  .replay ⟨869, rawFullColumns, [⟨(some 4), 2066, 0, false, 2066⟩, ⟨none, 869, 0, false, 869⟩]⟩,
  .replay ⟨872, rawFullColumns, [⟨(some 4), 2075, 0, false, 2075⟩, ⟨none, 872, 0, false, 872⟩]⟩,
  .replay ⟨877, rawFullColumns, [⟨(some 9), 32533, 12, true, 1310⟩, ⟨none, 877, 0, false, 877⟩]⟩,
  .full 886 ⟨(some 0), 941, 4, false, 347⟩
]

private theorem phase17ColumnRows17_11_checked :
    phase17ColumnRows17_11.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_11_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_11 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
