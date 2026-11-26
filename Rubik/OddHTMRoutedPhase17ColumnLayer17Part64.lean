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

def phase17ColumnRows17_64 : List RawColumnExpansion := [
  .replay ⟨9270, rawFullColumns, [⟨(some 7), 29448, 4, false, 2610⟩, ⟨none, 9270, 0, false, 9270⟩]⟩,
  .replay ⟨9311, rawFullColumns, [⟨(some 4), 6295, 0, false, 6295⟩, ⟨none, 9311, 0, false, 9311⟩]⟩,
  .full 9535 ⟨none, 9535, 0, false, 9535⟩,
  .replay ⟨9537, (rawFullColumns ^^^ rawColumnHoleMask [8856, 20119]), [⟨(some 2), 6545, 7, false, 1293⟩, ⟨(some 9), 9532, 5, false, 2241⟩, ⟨(some 0), 7404, 3, true, 2241⟩]⟩,
  .full 9631 ⟨(some 2), 6798, 6, true, 2036⟩,
  .replay ⟨9649, rawFullColumns, [⟨(some 0), 7893, 0, false, 7893⟩, ⟨(some 1), 14711, 9, false, 7893⟩]⟩,
  .full 9681 ⟨(some 2), 6823, 0, false, 6823⟩,
  .replay ⟨9687, rawFullColumns, [⟨(some 4), 8926, 0, false, 8926⟩, ⟨none, 9687, 0, false, 9687⟩]⟩,
  .full 9747 ⟨none, 9747, 0, false, 9747⟩,
  .full 11536 ⟨(some 2), 31533, 1, false, 11705⟩,
  .full 11537 ⟨(some 5), 11800, 3, false, 11561⟩,
  .replay ⟨11560, rawFullColumns, [⟨(some 2), 31486, 9, false, 13949⟩, ⟨(some 0), 11623, 3, false, 5200⟩]⟩
]

private theorem phase17ColumnRows17_64_checked :
    phase17ColumnRows17_64.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_64_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_64 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_64_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
