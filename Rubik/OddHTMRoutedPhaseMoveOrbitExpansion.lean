module

public import Rubik.OddHTMRoutedPhaseFusedExpansion
public import Rubik.OddHTMRoutedPhaseMoveOrbitReplay

/-! Partial subgroup rows can use the same saved edge routes as mixed rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def RawColumnExpansion.checkCachedMoveOrbit (routes : MoveOrbitCache)
    (prior : Fin 40320 → Nat) : RawColumnExpansion → Bool
  | .replay row => row.checkCachedMoveOrbit routes prior 0
  | .full c pred => pred.check c && (prior pred.anchor == rawFullColumns)

theorem RawColumnExpansion.checkCachedMoveOrbit_eq {routes : MoveOrbitCache} (sound : routes.Sound)
    (prior : Fin 40320 → Nat) (row : RawColumnExpansion) :
    row.checkCachedMoveOrbit routes prior = row.checkFused prior := by
  cases row with
  | full c pred => rfl
  | replay row =>
    simp only [RawColumnExpansion.checkCachedMoveOrbit, RawColumnExpansion.checkFused,
      RawColumnReplayRow.checkCachedMoveOrbit, RawColumnReplayRow.check, RawColumnReplayRow.union,
      RawColumnPredecessor.applyCachedMoveOrbit_eq sound, RawColumnPredecessor.applySingle,
      RawColumnPredecessor.pull, RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
      RawColumnRoute.applyFast_eq (phaseRawMoveRoute_valid _)]

theorem savedRawColumnExpansion_sound_cachedMoveOrbit {radius : Nat} {prior : Fin 40320 → Nat}
    {routes : MoveOrbitCache} (routesSound : routes.Sound)
    (proved : ∀ c, RawColumnSound radius c (prior c)) {rows : List RawColumnExpansion}
    (checked : rows.all (RawColumnExpansion.checkCachedMoveOrbit routes prior) = true) (c : Fin 40320) :
    RawColumnSound (radius + 1) c (savedRawColumnExpansion rows c) := by
  have same : RawColumnExpansion.checkCachedMoveOrbit routes prior = RawColumnExpansion.checkFused prior :=
    funext (RawColumnExpansion.checkCachedMoveOrbit_eq routesSound prior)
  rw [same] at checked
  exact savedRawColumnExpansion_sound_fused proved checked c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
