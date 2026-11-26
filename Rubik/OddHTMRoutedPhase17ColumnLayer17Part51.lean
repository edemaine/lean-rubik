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

def phase17ColumnRows17_51 : List RawColumnExpansion := [
  .full 6285 ⟨(some 7), 26468, 7, false, 7867⟩,
  .full 6295 ⟨(some 0), 6208, 0, false, 6208⟩,
  .replay ⟨6299, rawFullColumns, [⟨(some 0), 6207, 0, false, 6207⟩, ⟨none, 6299, 0, false, 6299⟩]⟩,
  .replay ⟨6303, rawFullColumns, [⟨(some 0), 6203, 0, false, 6203⟩, ⟨(some 1), 10615, 2, true, 1195⟩]⟩,
  .replay ⟨6306, rawFullColumns, [⟨(some 1), 10628, 2, true, 1387⟩, ⟨none, 6306, 0, false, 6306⟩]⟩,
  .full 6307 ⟨none, 6307, 0, false, 6307⟩,
  .full 6323 ⟨none, 6323, 0, false, 6323⟩
]

private theorem phase17ColumnRows17_51_checked :
    phase17ColumnRows17_51.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_51_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_51 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_51_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
