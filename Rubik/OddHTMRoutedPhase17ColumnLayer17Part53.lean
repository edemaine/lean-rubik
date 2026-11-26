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

def phase17ColumnRows17_53 : List RawColumnExpansion := [
  .full 6443 ⟨(some 4), 7040, 6, true, 2027⟩,
  .full 6446 ⟨none, 6446, 0, false, 6446⟩,
  .replay ⟨6449, rawFullColumns, [⟨(some 5), 1407, 0, false, 1407⟩, ⟨none, 6449, 0, false, 6449⟩]⟩,
  .full 6453 ⟨none, 6453, 0, false, 6453⟩,
  .replay ⟨6454, rawFullColumns, [⟨(some 1), 10767, 2, true, 1893⟩, ⟨(some 0), 6053, 0, false, 6053⟩]⟩,
  .full 6455 ⟨(some 2), 8870, 8, true, 6223⟩,
  .full 6465 ⟨(some 2), 8842, 3, true, 5793⟩,
  .replay ⟨6471, rawFullColumns, [⟨(some 2), 8854, 3, false, 5879⟩, ⟨none, 6471, 0, false, 6471⟩]⟩,
  .full 6611 ⟨none, 6611, 0, false, 6611⟩,
  .replay ⟨6616, (rawFullColumns ^^^ rawColumnHoleMask [9336, 27031]), [⟨(some 8), 38868, 2, true, 5200⟩, ⟨(some 2), 5853, 0, false, 5853⟩, ⟨none, 6616, 0, false, 6616⟩]⟩,
  .full 6620 ⟨none, 6620, 0, false, 6620⟩,
  .replay ⟨6639, rawFullColumns, [⟨(some 0), 6707, 11, true, 6635⟩, ⟨(some 1), 10959, 9, true, 6635⟩]⟩
]

private theorem phase17ColumnRows17_53_checked :
    phase17ColumnRows17_53.all (RawColumnExpansion.checkCachedMoveOrbit savedMoveOrbitRoute phase17ColumnLayer16) = true := by
  decide +kernel

theorem phase17ColumnRows17_53_sound :
    ∀ c, RawColumnSound 17 c (savedRawColumnExpansion phase17ColumnRows17_53 c) :=
  savedRawColumnExpansion_sound_cachedMoveOrbit savedMoveOrbitRoute_valid phase17ColumnLayer16_sound phase17ColumnRows17_53_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
