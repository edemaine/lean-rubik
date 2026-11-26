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

def phase17ColumnRows17_33 : List RawColumnExpansion := [
  .full 2103 ⟨none, 2103, 0, false, 2103⟩,
  .full 2120 ⟨(some 2), 947, 0, false, 947⟩,
  .replay ⟨2122, rawFullColumns, [⟨(some 1), 17241, 11, false, 6455⟩, ⟨none, 2122, 0, false, 2122⟩]⟩,
  .replay ⟨2142, rawFullColumns, [⟨(some 3), 3703, 13, true, 2215⟩, ⟨none, 2142, 0, false, 2142⟩]⟩,
  .replay ⟨2159, rawFullColumns, [⟨(some 0), 1708, 10, true, 1216⟩, ⟨none, 2159, 0, false, 2159⟩]⟩
]

private theorem phase17ColumnRows17_33_checked :
    phase17ColumnRows17_33.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_33_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_33 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_33_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
