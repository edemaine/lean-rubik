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

def phase17ColumnRows17_18 : List RawColumnExpansion := [
  .full 1136 ⟨(some 2), 4043, 10, false, 1139⟩,
  .replay ⟨1137, rawFullColumns, [⟨(some 1), 15537, 11, false, 887⟩, ⟨none, 1137, 0, false, 1137⟩]⟩,
  .replay ⟨1141, rawFullColumns, [⟨(some 7), 6061, 0, false, 6061⟩, ⟨none, 1141, 0, false, 1141⟩]⟩,
  .full 1143 ⟨(some 0), 1283, 0, false, 1283⟩,
  .full 1158 ⟨none, 1158, 0, false, 1158⟩,
  .replay ⟨1159, rawFullColumns, [⟨(some 5), 20953, 3, true, 3090⟩, ⟨none, 1159, 0, false, 1159⟩]⟩,
  .full 1166 ⟨(some 2), 4062, 10, false, 1105⟩
]

private theorem phase17ColumnRows17_18_checked :
    phase17ColumnRows17_18.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_18_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_18 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
