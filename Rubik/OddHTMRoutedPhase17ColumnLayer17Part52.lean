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

def phase17ColumnRows17_52 : List RawColumnExpansion := [
  .replay ⟨6357, rawFullColumns, [⟨(some 8), 36563, 7, false, 6951⟩, ⟨none, 6357, 0, false, 6357⟩]⟩,
  .full 6386 ⟨none, 6386, 0, false, 6386⟩,
  .replay ⟨6387, rawFullColumns, [⟨(some 1), 10725, 11, false, 1893⟩, ⟨none, 6387, 0, false, 6387⟩]⟩,
  .full 6395 ⟨(some 0), 6111, 0, false, 6111⟩,
  .replay ⟨6400, rawFullColumns, [⟨(some 0), 6103, 0, false, 6103⟩, ⟨none, 6400, 0, false, 6400⟩]⟩,
  .replay ⟨6404, rawFullColumns, [⟨(some 0), 6096, 14, false, 942⟩, ⟨none, 6404, 0, false, 6404⟩]⟩,
  .full 6417 ⟨none, 6417, 0, false, 6417⟩,
  .full 6422 ⟨none, 6422, 0, false, 6422⟩
]

private theorem phase17ColumnRows17_52_checked :
    phase17ColumnRows17_52.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_52_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_52 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_52_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
