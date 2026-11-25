module

public import Rubik.OddHTMRoutedPhaseFusedReplay
public import Rubik.OddHTMRoutedPhaseRawExpansion

/-! Replay partial outer-edge rows with a single orbit permutation network. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def RawColumnExpansion.checkFused (prior : Fin 40320 → Nat) : RawColumnExpansion → Bool
  | .replay row => row.check phaseRawMoveRoute phaseFusedOrbitRoute prior 0
  | .full corner pred => pred.check corner && (prior pred.anchor == rawFullColumns)

theorem RawColumnExpansion.checkFused_eq (prior : Fin 40320 → Nat) (row : RawColumnExpansion) :
    row.checkFused prior = row.check prior := by
  cases row with
  | full corner pred => rfl
  | replay row =>
    simp only [RawColumnExpansion.checkFused, RawColumnExpansion.check, RawColumnReplayRow.check,
      RawColumnReplayRow.union, RawColumnPredecessor.pull, phaseFusedOrbitRoute_apply]

theorem savedRawColumnExpansion_sound_fused {radius : Nat} {prior : Fin 40320 → Nat}
    (proved : ∀ c, RawColumnSound radius c (prior c)) {rows : List RawColumnExpansion}
    (checked : rows.all (RawColumnExpansion.checkFused prior) = true) (c : Fin 40320) :
    RawColumnSound (radius + 1) c (savedRawColumnExpansion rows c) := by
  have same : RawColumnExpansion.checkFused prior = RawColumnExpansion.check prior :=
    funext (RawColumnExpansion.checkFused_eq prior)
  rw [same] at checked
  exact savedRawColumnExpansion_sound proved checked c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
