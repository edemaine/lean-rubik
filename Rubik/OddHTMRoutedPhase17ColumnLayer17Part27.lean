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

def phase17ColumnRows17_27 : List RawColumnExpansion := [
  .full 1475 ⟨none, 1475, 0, false, 1475⟩,
  .full 1479 ⟨none, 1479, 0, false, 1479⟩,
  .full 1495 ⟨none, 1495, 0, false, 1495⟩,
  .full 1497 ⟨(some 2), 1265, 0, false, 1265⟩,
  .full 1499 ⟨(some 2), 1260, 6, false, 782⟩,
  .full 1503 ⟨(some 5), 21613, 12, false, 1814⟩,
  .replay ⟨1524, rawFullColumns, [⟨(some 0), 1497, 0, false, 1497⟩, ⟨(some 2), 1308, 0, false, 1308⟩]⟩,
  .replay ⟨1527, rawFullColumns, [⟨(some 7), 6561, 13, true, 2159⟩, ⟨(some 0), 1499, 0, false, 1499⟩]⟩,
  .full 1547 ⟨none, 1547, 0, false, 1547⟩
]

private theorem phase17ColumnRows17_27_checked :
    phase17ColumnRows17_27.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_27_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_27 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_27_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
