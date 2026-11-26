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

def phase17ColumnRows17_17 : List RawColumnExpansion := [
  .full 1103 ⟨(some 7), 6023, 1, true, 935⟩,
  .replay ⟨1114, rawFullColumns, [⟨(some 0), 1310, 0, false, 1310⟩, ⟨none, 1114, 0, false, 1114⟩]⟩,
  .replay ⟨1115, rawFullColumns, [⟨(some 9), 32813, 13, true, 7642⟩, ⟨none, 1115, 0, false, 1115⟩]⟩,
  .replay ⟨1116, rawFullColumns, [⟨(some 0), 1305, 0, false, 1305⟩, ⟨none, 1116, 0, false, 1116⟩]⟩,
  .full 1123 ⟨(some 5), 20951, 5, true, 6308⟩
]

private theorem phase17ColumnRows17_17_checked :
    phase17ColumnRows17_17.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_17_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_17 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
