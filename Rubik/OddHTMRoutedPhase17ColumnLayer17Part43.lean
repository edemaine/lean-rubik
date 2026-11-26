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

def phase17ColumnRows17_43 : List RawColumnExpansion := [
  .replay ⟨5373, rawFullColumns, [⟨(some 0), 5689, 4, false, 3090⟩, ⟨none, 5373, 0, false, 5373⟩]⟩,
  .replay ⟨5374, rawFullColumns, [⟨(some 4), 5319, 11, false, 5219⟩, ⟨none, 5374, 0, false, 5374⟩]⟩,
  .replay ⟨5375, rawFullColumns, [⟨(some 8), 39934, 0, true, 7642⟩, ⟨none, 5375, 0, false, 5375⟩]⟩,
  .replay ⟨5384, rawFullColumns, [⟨(some 0), 5677, 3, false, 2023⟩, ⟨none, 5384, 0, false, 5384⟩]⟩,
  .full 5385 ⟨none, 5385, 0, false, 5385⟩,
  .replay ⟨5396, rawFullColumns, [⟨(some 0), 5664, 5, false, 2521⟩, ⟨none, 5396, 0, false, 5396⟩]⟩,
  .full 5425 ⟨none, 5425, 0, false, 5425⟩,
  .full 5427 ⟨(some 4), 5442, 5, true, 1105⟩
]

private theorem phase17ColumnRows17_43_checked :
    phase17ColumnRows17_43.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_43_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_43 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_43_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
