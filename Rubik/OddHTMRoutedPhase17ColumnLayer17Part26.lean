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

def phase17ColumnRows17_26 : List RawColumnExpansion := [
  .full 1425 ⟨(some 1), 15825, 11, false, 935⟩,
  .full 1429 ⟨none, 1429, 0, false, 1429⟩,
  .replay ⟨1447, rawFullColumns, [⟨(some 2), 1278, 0, false, 1278⟩, ⟨(some 3), 4279, 0, true, 2023⟩]⟩,
  .replay ⟨1451, rawFullColumns, [⟨(some 3), 4283, 10, true, 1839⟩, ⟨none, 1451, 0, false, 1451⟩]⟩,
  .full 1452 ⟨(some 0), 1449, 0, false, 1449⟩,
  .replay ⟨1456, (rawFullColumns ^^^ rawColumnHoleMask [20520, 26881]), [⟨(some 3), 4288, 0, true, 1840⟩, ⟨(some 8), 2988, 7, false, 1447⟩, ⟨none, 1456, 0, false, 1456⟩]⟩,
  .full 1457 ⟨none, 1457, 0, false, 1457⟩,
  .replay ⟨1460, rawFullColumns, [⟨(some 2), 1289, 0, false, 1289⟩, ⟨(some 0), 1440, 4, false, 4⟩]⟩,
  .replay ⟨1469, rawFullColumns, [⟨none, 1469, 0, false, 1469⟩, ⟨(some 0), 1558, 7, false, 83⟩]⟩
]

private theorem phase17ColumnRows17_26_checked :
    phase17ColumnRows17_26.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_26_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_26 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_26_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
