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

def phase17ColumnRows17_60 : List RawColumnExpansion := [
  .full 7652 ⟨none, 7652, 0, false, 7652⟩,
  .replay ⟨7655, rawFullColumns, [⟨(some 0), 9892, 4, true, 2303⟩, ⟨none, 7655, 0, false, 7655⟩]⟩,
  .replay ⟨7657, rawFullColumns, [⟨(some 8), 37607, 9, false, 6231⟩, ⟨none, 7657, 0, false, 7657⟩]⟩,
  .full 7665 ⟨(some 7), 28419, 15, false, 6308⟩,
  .full 7669 ⟨(some 1), 12710, 15, true, 5201⟩,
  .replay ⟨7671, rawFullColumns, [⟨(some 5), 3351, 0, true, 1403⟩, ⟨none, 7671, 0, false, 7671⟩]⟩,
  .full 7677 ⟨none, 7677, 0, false, 7677⟩,
  .full 7751 ⟨none, 7751, 0, false, 7751⟩
]

private theorem phase17ColumnRows17_60_checked :
    phase17ColumnRows17_60.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_60_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_60 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_60_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
