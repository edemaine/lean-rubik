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

def phase17ColumnRows17_6 : List RawColumnExpansion := [
  .full 321 ⟨none, 321, 0, false, 321⟩,
  .replay ⟨330, rawFullColumns, [⟨(some 8), 4652, 10, true, 1412⟩, ⟨none, 330, 0, false, 330⟩]⟩,
  .full 332 ⟨(some 2), 359, 0, false, 359⟩,
  .full 334 ⟨(some 0), 653, 11, false, 325⟩,
  .full 342 ⟨(some 4), 320, 0, false, 320⟩,
  .replay ⟨345, rawFullColumns, [⟨(some 2), 251, 11, false, 63⟩, ⟨none, 345, 0, false, 345⟩]⟩,
  .full 347 ⟨none, 347, 0, false, 347⟩,
  .full 352 ⟨none, 352, 0, false, 352⟩,
  .replay ⟨357, rawFullColumns, [⟨(some 4), 334, 0, false, 334⟩, ⟨none, 357, 0, false, 357⟩]⟩
]

private theorem phase17ColumnRows17_6_checked :
    phase17ColumnRows17_6.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_6_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_6 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
