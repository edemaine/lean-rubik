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

def phase17ColumnRows17_28 : List RawColumnExpansion := [
  .replay ⟨1812, rawFullColumns, [⟨(some 2), 1149, 0, false, 1149⟩, ⟨(some 0), 1929, 0, true, 1823⟩]⟩,
  .full 1814 ⟨none, 1814, 0, false, 1814⟩,
  .replay ⟨1827, rawFullColumns, [⟨(some 0), 2035, 0, false, 2035⟩, ⟨none, 1827, 0, false, 1827⟩]⟩,
  .replay ⟨1840, rawFullColumns, [⟨(some 0), 2023, 0, false, 2023⟩, ⟨(some 2), 1127, 0, false, 1127⟩]⟩
]

private theorem phase17ColumnRows17_28_checked :
    phase17ColumnRows17_28.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_28_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_28 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_28_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
