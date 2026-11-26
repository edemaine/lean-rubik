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

def phase17ColumnRows17_32 : List RawColumnExpansion := [
  .replay ⟨2064, rawFullColumns, [⟨(some 0), 1796, 10, true, 1387⟩, ⟨none, 2064, 0, false, 2064⟩]⟩,
  .full 2066 ⟨(some 0), 1794, 10, true, 1339⟩,
  .replay ⟨2071, rawFullColumns, [⟨(some 1), 17195, 11, false, 6207⟩, ⟨none, 2071, 0, false, 2071⟩]⟩,
  .full 2075 ⟨(some 0), 1791, 10, true, 1139⟩,
  .full 2079 ⟨(some 0), 1787, 10, true, 947⟩,
  .replay ⟨2080, rawFullColumns, [⟨(some 1), 17199, 11, false, 6203⟩, ⟨none, 2080, 0, false, 2080⟩]⟩,
  .full 2096 ⟨none, 2096, 0, false, 2096⟩
]

private theorem phase17ColumnRows17_32_checked :
    phase17ColumnRows17_32.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_32_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_32 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
