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

def phase17ColumnRows17_59 : List RawColumnExpansion := [
  .full 7399 ⟨none, 7399, 0, false, 7399⟩,
  .replay ⟨7415, rawFullColumns, [⟨(some 2), 7319, 13, false, 3095⟩, ⟨(some 0), 9532, 5, false, 2241⟩]⟩,
  .replay ⟨7418, rawFullColumns, [⟨(some 5), 3098, 4, true, 319⟩, ⟨none, 7418, 0, false, 7418⟩]⟩,
  .full 7628 ⟨none, 7628, 0, false, 7628⟩,
  .full 7629 ⟨(some 0), 9913, 8, false, 347⟩,
  .full 7633 ⟨none, 7633, 0, false, 7633⟩,
  .replay ⟨7635, rawFullColumns, [⟨(some 9), 6181, 5, false, 5817⟩, ⟨none, 7635, 0, false, 7635⟩]⟩,
  .full 7636 ⟨(some 1), 12689, 12, false, 12569⟩,
  .full 7641 ⟨(some 7), 28395, 11, false, 7867⟩,
  .full 7642 ⟨(some 0), 9902, 14, true, 6284⟩,
  .replay ⟨7645, rawFullColumns, [⟨(some 3), 7577, 15, true, 1955⟩, ⟨(some 0), 9896, 7, false, 7004⟩]⟩,
  .full 7647 ⟨none, 7647, 0, false, 7647⟩,
  .full 7648 ⟨(some 0), 9895, 7, false, 6284⟩,
  .full 7649 ⟨none, 7649, 0, false, 7649⟩
]

private theorem phase17ColumnRows17_59_checked :
    phase17ColumnRows17_59.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_59_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_59 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
