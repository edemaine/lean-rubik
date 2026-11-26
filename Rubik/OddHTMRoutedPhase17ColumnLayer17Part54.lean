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

def phase17ColumnRows17_54 : List RawColumnExpansion := [
  .full 6640 ⟨(some 2), 5806, 5, true, 1147⟩,
  .full 6641 ⟨none, 6641, 0, false, 6641⟩,
  .replay ⟨6644, rawFullColumns, [⟨(some 0), 6696, 8, false, 83⟩, ⟨none, 6644, 0, false, 6644⟩]⟩,
  .full 6760 ⟨none, 6760, 0, false, 6760⟩,
  .full 6764 ⟨(some 9), 6527, 13, true, 2145⟩,
  .replay ⟨6765, rawFullColumns, [⟨(some 0), 7177, 3, false, 183⟩, ⟨none, 6765, 0, false, 6765⟩]⟩,
  .full 6773 ⟨none, 6773, 0, false, 6773⟩,
  .full 6781 ⟨none, 6781, 0, false, 6781⟩,
  .full 6783 ⟨none, 6783, 0, false, 6783⟩
]

private theorem phase17ColumnRows17_54_checked :
    phase17ColumnRows17_54.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_54_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_54 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_54_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
