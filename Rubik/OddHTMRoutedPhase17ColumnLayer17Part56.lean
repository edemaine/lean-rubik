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

def phase17ColumnRows17_56 : List RawColumnExpansion := [
  .replay ⟨6930, rawFullColumns, [⟨(some 2), 6236, 0, false, 6236⟩, ⟨none, 6930, 0, false, 6930⟩]⟩,
  .full 6931 ⟨none, 6931, 0, false, 6931⟩,
  .replay ⟨6943, rawFullColumns, [⟨(some 3), 9070, 3, false, 6295⟩, ⟨(some 0), 7000, 14, true, 6184⟩]⟩,
  .replay ⟨6947, rawFullColumns, [⟨(some 8), 38339, 13, false, 6951⟩, ⟨none, 6947, 0, false, 6947⟩]⟩,
  .replay ⟨6948, rawFullColumns, [⟨(some 0), 6993, 0, false, 6993⟩, ⟨(some 5), 1673, 0, true, 1149⟩]⟩,
  .full 6950 ⟨(some 0), 6994, 7, true, 5441⟩,
  .replay ⟨6952, rawFullColumns, [⟨(some 3), 9056, 9, false, 2075⟩, ⟨none, 6952, 0, false, 6952⟩]⟩,
  .replay ⟨6959, rawFullColumns, [⟨(some 1), 11279, 11, false, 6993⟩, ⟨(some 4), 9814, 4, false, 8552⟩]⟩,
  .full 6991 ⟨(some 3), 8792, 6, true, 3479⟩,
  .full 7004 ⟨(some 2), 6386, 0, false, 6386⟩
]

private theorem phase17ColumnRows17_56_checked :
    phase17ColumnRows17_56.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_56_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_56 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_56_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
