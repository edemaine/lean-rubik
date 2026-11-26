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

def phase17ColumnRows17_34 : List RawColumnExpansion := [
  .full 2228 ⟨(some 2), 2698, 10, true, 2301⟩,
  .full 2231 ⟨none, 2231, 0, false, 2231⟩,
  .full 2232 ⟨none, 2232, 0, false, 2232⟩,
  .full 2233 ⟨(some 4), 2280, 9, false, 78⟩,
  .replay ⟨2236, rawFullColumns, [⟨(some 2), 2740, 10, false, 2283⟩, ⟨(some 8), 2255, 7, true, 2241⟩, ⟨none, 2236, 0, false, 2236⟩]⟩,
  .full 2239 ⟨none, 2239, 0, false, 2239⟩,
  .replay ⟨2244, rawFullColumns, [⟨(some 2), 2748, 10, false, 865⟩, ⟨(some 1), 17604, 6, false, 2241⟩, ⟨(some 6), 25284, 7, false, 2064⟩]⟩,
  .full 2248 ⟨none, 2248, 0, false, 2248⟩,
  .full 2249 ⟨none, 2249, 0, false, 2249⟩,
  .full 2275 ⟨none, 2275, 0, false, 2275⟩,
  .replay ⟨2283, rawFullColumns, [⟨(some 9), 31107, 1, true, 6440⟩, ⟨none, 2283, 0, false, 2283⟩]⟩
]

private theorem phase17ColumnRows17_34_checked :
    phase17ColumnRows17_34.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_34_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_34 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_34_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
