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

def phase17ColumnRows17_65 : List RawColumnExpansion := [
  .replay ⟨11608, (rawFullColumns ^^^ rawColumnHoleMask [22552]), [⟨(some 3), 39496, 1, false, 1840⟩, ⟨(some 0), 11575, 5, true, 5224⟩, ⟨(some 1), 5248, 11, true, 5224⟩]⟩,
  .replay ⟨11657, rawFullColumns, [⟨(some 8), 13669, 2, false, 5345⟩, ⟨(some 0), 11646, 5, true, 137⟩]⟩,
  .replay ⟨11660, rawFullColumns, [⟨(some 2), 31049, 6, true, 13987⟩, ⟨(some 0), 11640, 3, false, 17⟩]⟩,
  .full 11708 ⟨(some 0), 11712, 3, false, 65⟩,
  .replay ⟨11829, rawFullColumns, [⟨(some 2), 31258, 3, false, 13987⟩, ⟨none, 11829, 0, false, 11829⟩]⟩,
  .full 11920 ⟨(some 0), 12103, 3, false, 5441⟩,
  .full 11925 ⟨(some 1), 5444, 0, false, 5444⟩
]

private theorem phase17ColumnRows17_65_checked :
    phase17ColumnRows17_65.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_65_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_65 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_65_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
