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

def phase17ColumnRows17_61 : List RawColumnExpansion := [
  .full 7785 ⟨none, 7785, 0, false, 7785⟩,
  .full 7859 ⟨(some 4), 7747, 7, false, 6308⟩,
  .replay ⟨7865, rawFullColumns, [⟨(some 8), 37694, 1, false, 1347⟩, ⟨none, 7865, 0, false, 7865⟩]⟩,
  .full 7867 ⟨none, 7867, 0, false, 7867⟩,
  .replay ⟨7871, rawFullColumns, [⟨(some 2), 7382, 6, false, 1403⟩, ⟨none, 7871, 0, false, 7871⟩]⟩,
  .full 7874 ⟨none, 7874, 0, false, 7874⟩,
  .replay ⟨7878, rawFullColumns, [⟨(some 5), 3558, 10, false, 2838⟩, ⟨none, 7878, 0, false, 7878⟩]⟩,
  .full 7892 ⟨(some 0), 9648, 14, true, 764⟩
]

private theorem phase17ColumnRows17_61_checked :
    phase17ColumnRows17_61.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_61_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_61 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_61_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
