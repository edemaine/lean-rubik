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

def phase17ColumnRows17_62 : List RawColumnExpansion := [
  .full 8085 ⟨none, 8085, 0, false, 8085⟩,
  .replay ⟨8145, (rawFullColumns ^^^ rawColumnHoleMask [29848]), [⟨(some 2), 7930, 7, true, 173⟩, ⟨(some 1), 13076, 6, true, 8788⟩]⟩,
  .full 8153 ⟨(some 2), 7940, 1, true, 188⟩,
  .full 8156 ⟨none, 8156, 0, false, 8156⟩,
  .full 8427 ⟨(some 2), 8565, 0, false, 8565⟩,
  .replay ⟨8433, rawFullColumns, [⟨(some 4), 7950, 7, true, 163⟩, ⟨(some 0), 9108, 15, false, 5429⟩, ⟨(some 1), 13465, 12, false, 5429⟩]⟩,
  .replay ⟨8546, rawFullColumns, [⟨(some 4), 8444, 7, false, 6295⟩, ⟨none, 8546, 0, false, 8546⟩]⟩,
  .full 8560 ⟨(some 1), 13597, 12, false, 5201⟩,
  .replay ⟨8788, rawFullColumns, [⟨(some 2), 9399, 7, false, 1289⟩, ⟨(some 0), 8159, 2, false, 8145⟩]⟩,
  .replay ⟨8807, rawFullColumns, [⟨(some 4), 6398, 0, false, 6398⟩, ⟨(some 6), 23973, 4, true, 6161⟩]⟩,
  .full 8818 ⟨none, 8818, 0, false, 8818⟩
]

private theorem phase17ColumnRows17_62_checked :
    phase17ColumnRows17_62.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_62_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_62 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_62_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
