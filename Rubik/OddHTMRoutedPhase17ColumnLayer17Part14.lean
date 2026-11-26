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

def phase17ColumnRows17_14 : List RawColumnExpansion := [
  .full 964 ⟨none, 964, 0, false, 964⟩,
  .full 969 ⟨none, 969, 0, false, 969⟩,
  .full 980 ⟨(some 2), 3869, 10, true, 1246⟩,
  .full 989 ⟨(some 2), 3914, 10, true, 758⟩,
  .replay ⟨991, rawFullColumns, [⟨(some 0), 1432, 0, false, 1432⟩, ⟨none, 991, 0, false, 991⟩]⟩,
  .full 993 ⟨(some 0), 1428, 0, false, 1428⟩
]

private theorem phase17ColumnRows17_14_checked :
    phase17ColumnRows17_14.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_14_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_14 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_14_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
