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

def phase17ColumnRows17_69 : List RawColumnExpansion := [
  .full 19122 ⟨(some 5), 19268, 8, false, 18983⟩,
  .full 19361 ⟨none, 19361, 0, false, 19361⟩,
  .full 19367 ⟨none, 19367, 0, false, 19367⟩,
  .replay ⟨19386, rawFullColumns, [⟨(some 8), 29293, 1, false, 1174⟩, ⟨none, 19386, 0, false, 19386⟩]⟩,
  .full 19682 ⟨(some 0), 17898, 12, true, 1386⟩,
  .full 20108 ⟨none, 20108, 0, false, 20108⟩,
  .full 28032 ⟨(some 0), 34868, 2, false, 17612⟩,
  .replay ⟨28036, (rawFullColumns ^^^ rawColumnHoleMask [15860]), [⟨(some 3), 27364, 7, true, 436⟩, ⟨(some 0), 34871, 7, false, 17615⟩, ⟨none, 28036, 0, false, 28036⟩]⟩,
  .full 28048 ⟨none, 28048, 0, false, 28048⟩,
  .full 29424 ⟨none, 29424, 0, false, 29424⟩,
  .replay ⟨29428, (rawFullColumns ^^^ rawColumnHoleMask [34552, 36596]), [⟨(some 3), 26680, 7, true, 1840⟩, ⟨(some 1), 29433, 4, false, 7401⟩]⟩,
  .full 39264 ⟨(some 2), 19833, 0, false, 19833⟩
]

private theorem phase17ColumnRows17_69_checked :
    phase17ColumnRows17_69.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_69_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_69 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_69_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
