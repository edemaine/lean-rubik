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

def phase17ColumnRows17_19 : List RawColumnExpansion := [
  .full 1171 ⟨(some 4), 1860, 10, false, 1814⟩,
  .full 1184 ⟨none, 1184, 0, false, 1184⟩,
  .replay ⟨1186, rawFullColumns, [⟨(some 0), 1238, 6, true, 1040⟩, ⟨none, 1186, 0, false, 1186⟩]⟩,
  .replay ⟨1190, rawFullColumns, [⟨(some 0), 1234, 0, false, 1234⟩, ⟨none, 1190, 0, false, 1190⟩]⟩
]

private theorem phase17ColumnRows17_19_checked :
    phase17ColumnRows17_19.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_19_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_19 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
