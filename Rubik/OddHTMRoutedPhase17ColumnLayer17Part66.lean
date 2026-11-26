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

def phase17ColumnRows17_66 : List RawColumnExpansion := [
  .replay ⟨11970, rawFullColumns, [⟨(some 2), 31436, 6, true, 9046⟩, ⟨none, 11970, 0, false, 11970⟩]⟩,
  .full 12208 ⟨(some 2), 31197, 1, true, 6453⟩,
  .full 12209 ⟨none, 12209, 0, false, 12209⟩,
  .full 12308 ⟨none, 12308, 0, false, 12308⟩,
  .full 12316 ⟨none, 12316, 0, false, 12316⟩,
  .replay ⟨12328, rawFullColumns, [⟨(some 3), 38056, 1, false, 2080⟩, ⟨(some 8), 12319, 6, false, 7396⟩, ⟨(some 0), 14455, 3, false, 8788⟩]⟩,
  .full 12329 ⟨none, 12329, 0, false, 12329⟩,
  .replay ⟨12332, rawFullColumns, [⟨(some 2), 32996, 15, false, 6398⟩, ⟨(some 1), 7415, 0, false, 7415⟩]⟩,
  .replay ⟨12525, rawFullColumns, [⟨(some 4), 17535, 5, false, 6644⟩, ⟨none, 12525, 0, false, 12525⟩]⟩,
  .full 12569 ⟨none, 12569, 0, false, 12569⟩,
  .full 12573 ⟨none, 12573, 0, false, 12573⟩,
  .full 12574 ⟨(some 1), 7293, 7, false, 1265⟩,
  .full 12645 ⟨(some 2), 32789, 7, true, 6208⟩,
  .full 12676 ⟨none, 12676, 0, false, 12676⟩,
  .full 12690 ⟨none, 12690, 0, false, 12690⟩,
  .replay ⟨12896, rawFullColumns, [⟨(some 8), 12489, 1, false, 1439⟩, ⟨none, 12896, 0, false, 12896⟩]⟩,
  .full 12897 ⟨none, 12897, 0, false, 12897⟩,
  .replay ⟨12916, rawFullColumns, [⟨(some 0), 14711, 9, false, 7893⟩, ⟨(some 1), 7893, 0, false, 7893⟩]⟩
]

private theorem phase17ColumnRows17_66_checked :
    phase17ColumnRows17_66.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_66_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_66 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_66_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
