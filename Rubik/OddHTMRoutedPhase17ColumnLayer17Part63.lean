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

def phase17ColumnRows17_63 : List RawColumnExpansion := [
  .replay ⟨8927, rawFullColumns, [⟨(some 2), 9686, 11, true, 9046⟩, ⟨none, 8927, 0, false, 8927⟩]⟩,
  .replay ⟨8933, rawFullColumns, [⟨(some 3), 6790, 5, true, 1019⟩, ⟨(some 0), 8614, 2, false, 8552⟩]⟩,
  .replay ⟨9025, (rawFullColumns ^^^ rawColumnHoleMask [8808, 36356]), [⟨(some 0), 8517, 7, false, 6993⟩, ⟨(some 5), 4137, 0, true, 1127⟩]⟩,
  .full 9029 ⟨(some 2), 9750, 14, true, 1124⟩,
  .full 9042 ⟨none, 9042, 0, false, 9042⟩,
  .replay ⟨9046, rawFullColumns, [⟨(some 0), 8501, 4, true, 921⟩, ⟨none, 9046, 0, false, 9046⟩]⟩,
  .replay ⟨9059, rawFullColumns, [⟨(some 4), 6141, 1, true, 885⟩, ⟨(some 9), 5429, 0, false, 5429⟩]⟩,
  .full 9066 ⟨none, 9066, 0, false, 9066⟩,
  .full 9119 ⟨(some 4), 6214, 0, false, 6214⟩
]

private theorem phase17ColumnRows17_63_checked :
    phase17ColumnRows17_63.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_63_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_63 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_63_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
