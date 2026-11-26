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

def phase17ColumnRows17_38 : List RawColumnExpansion := [
  .replay ⟨2762, rawFullColumns, [⟨(some 8), 2468, 0, true, 1412⟩, ⟨(some 1), 17900, 0, false, 17900⟩]⟩,
  .full 2810 ⟨(some 2), 2333, 0, false, 2333⟩,
  .full 2816 ⟨none, 2816, 0, false, 2816⟩,
  .replay ⟨2832, rawFullColumns, [⟨(some 2), 2377, 0, false, 2377⟩, ⟨(some 8), 2492, 0, true, 1388⟩]⟩,
  .full 2838 ⟨(some 3), 2166, 13, false, 73⟩,
  .full 2844 ⟨(some 2), 2395, 10, false, 1237⟩,
  .full 2905 ⟨none, 2905, 0, false, 2905⟩,
  .replay ⟨2909, rawFullColumns, [⟨(some 3), 3521, 10, false, 2075⟩, ⟨none, 2909, 0, false, 2909⟩]⟩,
  .full 2927 ⟨(some 7), 7247, 13, false, 935⟩,
  .replay ⟨2999, rawFullColumns, [⟨(some 4), 3095, 0, false, 3095⟩, ⟨(some 0), 3628, 0, false, 3628⟩]⟩,
  .replay ⟨3044, rawFullColumns, [⟨(some 4), 3521, 10, false, 2075⟩, ⟨none, 3044, 0, false, 3044⟩]⟩,
  .replay ⟨3045, rawFullColumns, [⟨(some 6), 28268, 0, true, 7052⟩, ⟨none, 3045, 0, false, 3045⟩]⟩,
  .replay ⟨3095, rawFullColumns, [⟨none, 3095, 0, false, 3095⟩, ⟨(some 0), 3772, 4, true, 451⟩]⟩
]

private theorem phase17ColumnRows17_38_checked :
    phase17ColumnRows17_38.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_38_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_38 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_38_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
