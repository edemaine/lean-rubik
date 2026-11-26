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

def phase17ColumnRows17_40 : List RawColumnExpansion := [
  .full 3624 ⟨none, 3624, 0, false, 3624⟩,
  .replay ⟨3628, rawFullColumns, [⟨(some 2), 4839, 10, false, 885⟩, ⟨(some 9), 34108, 0, true, 8788⟩, ⟨(some 0), 2999, 0, false, 2999⟩]⟩,
  .full 3629 ⟨none, 3629, 0, false, 3629⟩,
  .replay ⟨3647, rawFullColumns, [⟨(some 2), 4826, 10, false, 3786⟩, ⟨(some 0), 2980, 7, false, 9⟩]⟩,
  .full 3666 ⟨none, 3666, 0, false, 3666⟩,
  .full 3767 ⟨none, 3767, 0, false, 3767⟩,
  .replay ⟨3786, rawFullColumns, [⟨(some 1), 18908, 2, true, 6061⟩, ⟨none, 3786, 0, false, 3786⟩]⟩,
  .replay ⟨3984, rawFullColumns, [⟨(some 0), 3476, 0, false, 3476⟩, ⟨none, 3984, 0, false, 3984⟩]⟩,
  .replay ⟨4003, rawFullColumns, [⟨(some 5), 24308, 4, true, 9046⟩, ⟨none, 4003, 0, false, 4003⟩]⟩,
  .full 4224 ⟨none, 4224, 0, false, 4224⟩,
  .replay ⟨5167, (rawFullColumns ^^^ rawColumnHoleMask [5160]), [⟨(some 0), 5176, 0, false, 5176⟩, ⟨none, 5167, 0, false, 5167⟩]⟩,
  .replay ⟨5169, rawFullColumns, [⟨(some 3), 5626, 11, true, 5384⟩, ⟨(some 7), 25323, 8, false, 865⟩, ⟨none, 5169, 0, false, 5169⟩]⟩,
  .replay ⟨5171, (rawFullColumns ^^^ rawColumnHoleMask [39792]), [⟨(some 8), 40019, 9, false, 6993⟩, ⟨(some 2), 5120, 6, true, 1308⟩]⟩,
  .full 5177 ⟨(some 2), 5132, 13, false, 2300⟩,
  .full 5180 ⟨none, 5180, 0, false, 5180⟩
]

private theorem phase17ColumnRows17_40_checked :
    phase17ColumnRows17_40.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_40_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_40 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_40_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
