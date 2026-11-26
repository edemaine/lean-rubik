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

def phase17ColumnRows17_16 : List RawColumnExpansion := [
  .full 1040 ⟨(some 2), 3942, 10, true, 1105⟩,
  .full 1041 ⟨(some 6), 26001, 5, false, 6308⟩,
  .replay ⟨1044, rawFullColumns, [⟨(some 3), 4573, 15, true, 1090⟩, ⟨none, 1044, 0, false, 1044⟩]⟩,
  .replay ⟨1052, (rawFullColumns ^^^ rawColumnHoleMask [13534, 20380]), [⟨(some 0), 1368, 4, true, 68⟩, ⟨(some 4), 1721, 10, true, 1293⟩, ⟨(some 2), 3959, 10, true, 1127⟩]⟩,
  .replay ⟨1063, rawFullColumns, [⟨(some 4), 1761, 10, true, 1403⟩, ⟨none, 1063, 0, false, 1063⟩]⟩,
  .full 1075 ⟨(some 2), 3840, 6, false, 26⟩,
  .full 1087 ⟨(some 8), 911, 0, false, 911⟩
]

private theorem phase17ColumnRows17_16_checked :
    phase17ColumnRows17_16.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_16_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_16 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_16_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
