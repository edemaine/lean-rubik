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

def phase17ColumnRows17_58 : List RawColumnExpansion := [
  .full 7141 ⟨none, 7141, 0, false, 7141⟩,
  .full 7145 ⟨none, 7145, 0, false, 7145⟩,
  .full 7163 ⟨none, 7163, 0, false, 7163⟩,
  .replay ⟨7187, rawFullColumns, [⟨(some 2), 5960, 9, false, 2159⟩, ⟨none, 7187, 0, false, 7187⟩]⟩,
  .replay ⟨7193, rawFullColumns, [⟨(some 5), 2151, 10, false, 2079⟩, ⟨none, 7193, 0, false, 7193⟩]⟩,
  .replay ⟨7388, rawFullColumns, [⟨(some 9), 5947, 5, true, 5831⟩, ⟨none, 7388, 0, false, 7388⟩]⟩,
  .full 7389 ⟨none, 7389, 0, false, 7389⟩,
  .replay ⟨7396, rawFullColumns, [⟨(some 3), 7683, 15, false, 2071⟩, ⟨(some 2), 7300, 7, true, 214⟩]⟩
]

private theorem phase17ColumnRows17_58_checked :
    phase17ColumnRows17_58.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_58_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_58 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_58_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
