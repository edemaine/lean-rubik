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

def phase17ColumnRows17_46 : List RawColumnExpansion := [
  .full 5879 ⟨(some 0), 5788, 5, false, 1813⟩,
  .full 5889 ⟨(some 0), 5892, 3, true, 1449⟩,
  .replay ⟨5891, rawFullColumns, [⟨(some 6), 21053, 10, true, 5397⟩, ⟨none, 5891, 0, false, 5891⟩]⟩,
  .replay ⟨5896, rawFullColumns, [⟨(some 2), 8733, 13, false, 881⟩, ⟨(some 1), 10096, 1, false, 1456⟩]⟩,
  .full 5897 ⟨none, 5897, 0, false, 5897⟩,
  .replay ⟨5900, rawFullColumns, [⟨(some 2), 8729, 13, false, 885⟩, ⟨(some 0), 5880, 5, false, 9⟩, ⟨(some 1), 10100, 1, false, 1460⟩]⟩,
  .full 5903 ⟨none, 5903, 0, false, 5903⟩,
  .full 5913 ⟨(some 2), 8675, 13, true, 2579⟩,
  .full 5921 ⟨none, 5921, 0, false, 5921⟩,
  .full 5924 ⟨none, 5924, 0, false, 5924⟩,
  .full 5948 ⟨(some 2), 8698, 7, false, 1246⟩
]

private theorem phase17ColumnRows17_46_checked :
    phase17ColumnRows17_46.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_46_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_46 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_46_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
