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

def phase17ColumnRows17_0 : List RawColumnExpansion := [
  .full 1 ⟨(some 2), 552, 3, false, 73⟩,
  .replay ⟨2, rawFullColumns, [⟨(some 8), 4370, 10, true, 68⟩, ⟨(some 2), 557, 10, false, 173⟩]⟩,
  .replay ⟨4, (rawFullColumns ^^^ rawColumnHoleMask [11527]), [⟨(some 3), 676, 0, true, 436⟩, ⟨(some 8), 4372, 4, false, 9⟩, ⟨(some 2), 555, 0, true, 173⟩]⟩,
  .full 7 ⟨none, 7, 0, false, 7⟩,
  .replay ⟨9, rawFullColumns, [⟨(some 2), 562, 0, true, 214⟩, ⟨(some 6), 27369, 1, true, 345⟩, ⟨(some 0), 12, 1, false, 4⟩]⟩,
  .full 16 ⟨none, 16, 0, false, 16⟩,
  .full 17 ⟨(some 2), 572, 0, true, 188⟩,
  .replay ⟨24, rawFullColumns, [⟨(some 3), 636, 2, false, 436⟩, ⟨(some 0), 116, 0, true, 44⟩, ⟨none, 24, 0, false, 24⟩]⟩,
  .full 26 ⟨none, 26, 0, false, 26⟩,
  .replay ⟨34, rawFullColumns, [⟨(some 7), 7972, 14, true, 63⟩, ⟨none, 34, 0, false, 34⟩]⟩,
  .full 35 ⟨(some 9), 30515, 2, false, 1967⟩,
  .full 36 ⟨none, 36, 0, false, 36⟩
]

private theorem phase17ColumnRows17_0_checked :
    phase17ColumnRows17_0.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_0_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_0 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
