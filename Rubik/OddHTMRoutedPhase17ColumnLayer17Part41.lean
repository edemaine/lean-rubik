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

def phase17ColumnRows17_41 : List RawColumnExpansion := [
  .full 5189 ⟨none, 5189, 0, false, 5189⟩,
  .replay ⟨5191, rawFullColumns, [⟨(some 0), 5272, 11, true, 5200⟩, ⟨(some 2), 5072, 9, true, 865⟩]⟩,
  .full 5195 ⟨(some 2), 5070, 9, true, 145⟩,
  .full 5199 ⟨(some 2), 5085, 13, true, 2301⟩,
  .full 5201 ⟨none, 5201, 0, false, 5201⟩,
  .full 5205 ⟨none, 5205, 0, false, 5205⟩,
  .replay ⟨5207, rawFullColumns, [⟨(some 3), 5561, 0, true, 5397⟩, ⟨none, 5207, 0, false, 5207⟩]⟩,
  .replay ⟨5215, rawFullColumns, [⟨(some 8), 39967, 15, false, 3476⟩, ⟨none, 5215, 0, false, 5215⟩]⟩,
  .full 5219 ⟨(some 0), 5247, 11, true, 5223⟩,
  .replay ⟨5224, rawFullColumns, [⟨(some 9), 8825, 4, false, 8153⟩, ⟨none, 5224, 0, false, 5224⟩]⟩,
  .full 5239 ⟨(some 2), 5143, 13, true, 2287⟩,
  .full 5243 ⟨none, 5243, 0, false, 5243⟩
]

private theorem phase17ColumnRows17_41_checked :
    phase17ColumnRows17_41.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_41_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_41 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_41_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
