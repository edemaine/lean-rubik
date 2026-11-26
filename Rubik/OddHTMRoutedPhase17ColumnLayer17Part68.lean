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

def phase17ColumnRows17_68 : List RawColumnExpansion := [
  .replay ⟨15884, rawFullColumns, [⟨(some 5), 16028, 7, false, 13987⟩, ⟨(some 0), 15936, 8, false, 44⟩]⟩,
  .replay ⟨15908, rawFullColumns, [⟨(some 2), 14218, 10, false, 13949⟩, ⟨(some 0), 15912, 3, false, 68⟩]⟩,
  .replay ⟨15932, rawFullColumns, [⟨(some 0), 15888, 5, true, 68⟩, ⟨(some 4), 36857, 1, false, 5805⟩, ⟨(some 3), 35180, 1, false, 1028⟩]⟩,
  .replay ⟨16149, rawFullColumns, [⟨(some 5), 16268, 2, true, 13987⟩, ⟨none, 16149, 0, false, 16149⟩]⟩,
  .full 16172 ⟨(some 2), 14039, 15, false, 6213⟩,
  .replay ⟨16244, rawFullColumns, [⟨(some 0), 16416, 3, false, 404⟩, ⟨(some 6), 15981, 1, false, 11657⟩]⟩,
  .replay ⟨17615, rawFullColumns, [⟨(some 4), 37718, 1, false, 6387⟩, ⟨(some 0), 20092, 5, false, 3647⟩]⟩,
  .full 17731 ⟨none, 17731, 0, false, 17731⟩,
  .full 17733 ⟨(some 5), 18454, 3, false, 6428⟩,
  .full 17882 ⟨(some 0), 19698, 12, false, 1386⟩,
  .replay ⟨17900, rawFullColumns, [⟨(some 8), 27650, 9, true, 1412⟩, ⟨(some 2), 12377, 13, false, 5853⟩]⟩,
  .full 17930 ⟨(some 4), 37971, 6, false, 6214⟩,
  .replay ⟨17954, rawFullColumns, [⟨(some 2), 12461, 9, false, 6454⟩, ⟨(some 0), 19746, 14, false, 1388⟩]⟩,
  .replay ⟨17957, rawFullColumns, [⟨(some 3), 32405, 13, false, 334⟩, ⟨none, 17957, 0, false, 17957⟩]⟩,
  .full 17972 ⟨(some 2), 12473, 15, false, 6453⟩,
  .full 18983 ⟨none, 18983, 0, false, 18983⟩
]

private theorem phase17ColumnRows17_68_checked :
    phase17ColumnRows17_68.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_68_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_68 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_68_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
