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

def phase17ColumnRows17_7 : List RawColumnExpansion := [
  .full 359 ⟨none, 359, 0, false, 359⟩,
  .full 384 ⟨(some 2), 393, 0, true, 359⟩,
  .full 404 ⟨(some 2), 388, 0, false, 388⟩,
  .full 405 ⟨(some 2), 389, 0, false, 389⟩,
  .full 433 ⟨(some 2), 459, 4, true, 325⟩,
  .replay ⟨436, rawFullColumns, [⟨(some 1), 16276, 4, true, 1376⟩, ⟨(some 2), 461, 4, false, 163⟩]⟩,
  .replay ⟨447, rawFullColumns, [⟨(some 2), 463, 0, true, 319⟩, ⟨none, 447, 0, false, 447⟩]⟩
]

private theorem phase17ColumnRows17_7_checked :
    phase17ColumnRows17_7.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_7_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_7 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
