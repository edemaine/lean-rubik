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

def phase17ColumnRows17_35 : List RawColumnExpansion := [
  .full 2353 ⟨(some 1), 17485, 12, true, 1265⟩,
  .full 2355 ⟨(some 2), 2259, 10, true, 2213⟩,
  .full 2356 ⟨none, 2356, 0, false, 2356⟩,
  .full 2358 ⟨none, 2358, 0, false, 2358⟩,
  .full 2361 ⟨none, 2361, 0, false, 2361⟩,
  .full 2362 ⟨(some 4), 2865, 10, true, 2711⟩,
  .full 2372 ⟨(some 2), 2276, 10, true, 2227⟩,
  .replay ⟨2377, rawFullColumns, [⟨(some 0), 4485, 0, true, 2729⟩, ⟨(some 8), 2567, 0, true, 1977⟩]⟩
]

private theorem phase17ColumnRows17_35_checked :
    phase17ColumnRows17_35.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_35_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_35 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_35_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
