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

def phase17ColumnRows17_67 : List RawColumnExpansion := [
  .full 12929 ⟨none, 12929, 0, false, 12929⟩,
  .replay ⟨12957, rawFullColumns, [⟨(some 7), 11516, 0, true, 6644⟩, ⟨none, 12957, 0, false, 12957⟩]⟩,
  .replay ⟨13709, rawFullColumns, [⟨(some 2), 35078, 13, false, 13987⟩, ⟨(some 0), 13078, 14, false, 1823⟩]⟩,
  .replay ⟨13949, rawFullColumns, [⟨(some 8), 13952, 6, true, 2729⟩, ⟨none, 13949, 0, false, 13949⟩]⟩,
  .full 13967 ⟨(some 2), 34886, 2, false, 18983⟩,
  .full 13978 ⟨(some 1), 8944, 6, false, 5793⟩,
  .full 13987 ⟨(some 9), 22386, 7, false, 188⟩,
  .replay ⟨14009, rawFullColumns, [⟨(some 2), 34901, 11, true, 13987⟩, ⟨(some 0), 13614, 14, true, 1947⟩]⟩,
  .replay ⟨14068, rawFullColumns, [⟨(some 5), 14218, 10, false, 13949⟩, ⟨(some 0), 13559, 14, true, 6993⟩]⟩,
  .replay ⟨14308, rawFullColumns, [⟨(some 0), 13319, 2, false, 7433⟩, ⟨none, 14308, 0, false, 14308⟩]⟩
]

private theorem phase17ColumnRows17_67_checked :
    phase17ColumnRows17_67.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_67_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_67 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_67_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
