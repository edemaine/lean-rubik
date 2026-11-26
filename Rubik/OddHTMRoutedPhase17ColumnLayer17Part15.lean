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

def phase17ColumnRows17_15 : List RawColumnExpansion := [
  .full 1010 ⟨(some 2), 3904, 10, true, 867⟩,
  .full 1016 ⟨none, 1016, 0, false, 1016⟩,
  .replay ⟨1019, rawFullColumns, [⟨(some 8), 967, 0, false, 967⟩, ⟨none, 1019, 0, false, 1019⟩]⟩,
  .replay ⟨1028, rawFullColumns, [⟨(some 9), 32468, 7, true, 1412⟩, ⟨(some 0), 1392, 3, false, 330⟩]⟩,
  .full 1031 ⟨(some 0), 1396, 10, true, 322⟩,
  .replay ⟨1032, rawFullColumns, [⟨(some 1), 15432, 12, true, 68⟩, ⟨(some 2), 3948, 10, true, 865⟩, ⟨(some 0), 1388, 0, false, 1388⟩]⟩,
  .full 1034 ⟨none, 1034, 0, false, 1034⟩,
  .replay ⟨1035, rawFullColumns, [⟨(some 4), 1708, 10, true, 1216⟩, ⟨none, 1035, 0, false, 1035⟩]⟩,
  .replay ⟨1036, rawFullColumns, [⟨(some 3), 4582, 10, true, 1090⟩, ⟨none, 1036, 0, false, 1036⟩]⟩
]

private theorem phase17ColumnRows17_15_checked :
    phase17ColumnRows17_15.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_15_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_15 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_15_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
