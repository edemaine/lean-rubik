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

def phase17ColumnRows17_47 : List RawColumnExpansion := [
  .replay ⟨5972, rawFullColumns, [⟨(some 6), 21091, 3, false, 1031⟩, ⟨none, 5972, 0, false, 5972⟩]⟩,
  .full 5973 ⟨(some 4), 7192, 0, false, 7192⟩,
  .replay ⟨5999, rawFullColumns, [⟨(some 8), 36431, 9, false, 7433⟩, ⟨(some 0), 5908, 5, true, 1823⟩]⟩,
  .replay ⟨6035, rawFullColumns, [⟨(some 8), 36359, 9, false, 6287⟩, ⟨none, 6035, 0, false, 6035⟩]⟩,
  .full 6040 ⟨none, 6040, 0, false, 6040⟩,
  .full 6044 ⟨none, 6044, 0, false, 6044⟩,
  .replay ⟨6047, rawFullColumns, [⟨(some 8), 36337, 3, false, 2372⟩, ⟨(some 0), 6460, 5, false, 1497⟩]⟩,
  .replay ⟨6053, rawFullColumns, [⟨(some 6), 20915, 5, true, 7052⟩, ⟨none, 6053, 0, false, 6053⟩]⟩,
  .replay ⟨6057, rawFullColumns, [⟨(some 4), 6790, 5, true, 1019⟩, ⟨none, 6057, 0, false, 6057⟩]⟩,
  .full 6059 ⟨(some 2), 8928, 6, false, 764⟩,
  .replay ⟨6069, rawFullColumns, [⟨(some 1), 10388, 2, true, 1376⟩, ⟨none, 6069, 0, false, 6069⟩]⟩
]

private theorem phase17ColumnRows17_47_checked :
    phase17ColumnRows17_47.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_47_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_47 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_47_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
