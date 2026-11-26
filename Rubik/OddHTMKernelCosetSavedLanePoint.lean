module

public import Rubik.OddHTMKernelFastRepairLanes
public import Rubik.OddHTMRoutedPhaseSavedLanes

/-! Look up a point in a previously verified paired subgroup row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo CosetBitmap

def CosetColumnSource.savedLaneMarkedAt {n : Nat} (source : CosetColumnSource n)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → SavedLanes) (q : DensePhaseTwo) : Bool :=
  let lane := orbitMiddlePull source.axis source.invert (middle source.entry (pairedMiddleFromRank q))
  let edge := routeIndex (routes source.entry).stages q.2.1.val
  let address := routeIndex (phaseRawOrbitRoute source.axis source.invert).stages edge
  (savedLane (prior source.entry source.anchor) lane).testBit (address / 2)

set_option maxHeartbeats 1000000 in
theorem CosetColumnSource.savedLaneMarkedAt_sound {n radius budget : Nat} {entries : Fin n → CosetEntryWord}
    {base : PositionPerm} {routes : Fin n → RawColumnRoute} {prior : Fin n → Fin 40320 → SavedLanes}
    {middleRanks : Fin n → Fin 24 → Fin 24} {source : CosetColumnSource n} {corner : Fin 40320}
    (entry : CosetHit base (entries source.entry).moves.length (routedPhaseWord (entries source.entry).shift).val)
    (fit : (entries source.entry).moves.length + radius ≤ budget)
    (move : (routes source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (middleEq : ∀ lane, middleRanks source.entry lane =
      (step (routedPhaseWord (entries source.entry).shift) (0, 0, lane)).2.2)
    (rows : ∀ c, RowSound radius c (packSavedLanes (prior source.entry c)))
    (checked : source.check entries corner = true)
    (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = corner)
    (marked : source.savedLaneMarkedAt routes middleRanks prior (rowCoords g) = true) :
    CosetHit base budget (g⁻¹).val := by
  let a := routedPhaseWord (entries source.entry).shift
  let h := a * g
  let q := phaseRowOrbit source.axis source.invert h
  obtain ⟨entryCorner, orbitCorner⟩ := Bool.and_eq_true_iff.mp checked
  have movedCorner : (PairedPhaseTwo.coords h).1 = source.mappedCorner := by
    unfold h
    rw [← step_correct]
    change (permIndex 8) (corners a * (permIndex 8).symm (PairedPhaseTwo.coords g).1) = source.mappedCorner
    rw [hc]
    change (step a (corner, 0, 0)).1 = source.mappedCorner
    exact (routedCornerImage_correct _ _).symm ▸ beq_iff_eq.mp entryCorner
  have movedMiddle : (PairedPhaseTwo.coords h).2.2 =
      (step a (0, 0, (PairedPhaseTwo.coords g).2.2)).2.2 := by
    change (permIndex 4) (middle (a * g)) =
      (permIndex 4) (middle a * (permIndex 4).symm ((permIndex 4) (middle g)))
    rw [map_mul, Equiv.symm_apply_apply]
  have movedEdge : rawEdgeRank h = rawEdgeMul a (rawEdgeRank g) := by
    unfold h rawEdgeRank rawEdgeMul
    rw [map_mul, Equiv.symm_apply_apply]
  have anchor : (PairedPhaseTwo.coords q).1 = source.anchor := by
    unfold q
    rw [phaseRowOrbit_corner, movedCorner]
    exact checkOrbitCorner_sound orbitCorner
  have qMiddle : (PairedPhaseTwo.coords q).2.2 =
      orbitMiddlePull source.axis source.invert (PairedPhaseTwo.coords h).2.2 :=
    phaseRowOrbit_middle source.axis source.invert h
  have qEdge : rawEdgeRank q = orbitRawEdgePull source.axis source.invert (rawEdgeRank h) :=
    phaseRowOrbit_edge source.axis source.invert h
  have raw : (rowCoords g).2.1 = rawEdgeRank g := rfl
  have paired : (PairedPhaseTwo.coords q).2.1.val = (rawEdgeRank q).val / 2 := rfl
  have sourceMark :
      (savedLane (prior source.entry source.anchor) (PairedPhaseTwo.coords q).2.2).testBit
        (PairedPhaseTwo.coords q).2.1.val = true := by
    simp only [CosetColumnSource.savedLaneMarkedAt, pairedMiddleFromRank_eq, pairedOfLegacy_rowCoords,
      middleEq, raw, move.pull, (phaseRawOrbitRoute_valid source.axis source.invert).pull] at marked
    change (savedLane (prior source.entry source.anchor)
        (orbitMiddlePull source.axis source.invert (step a (0, 0, (PairedPhaseTwo.coords g).2.2)).2.2)).testBit
      ((orbitRawEdgePull source.axis source.invert (rawEdgeMul a (rawEdgeRank g))).val / 2) = true at marked
    simpa only [qMiddle, paired, qEdge, movedMiddle, movedEdge] using marked
  have solved : CosetHit 1 radius q.val := by
    apply rows source.anchor q anchor
    rw [← laneAt_packSavedLanes] at sourceMark
    simpa only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true (PairedPhaseTwo.coords q).2.1.isLt, Bool.true_and] using sourceMark
  have priorHit : CosetHit 1 radius h.val := phaseRowOrbit_hit (a := source.axis) (invert := source.invert) solved
  have hit := cosetHit_of_translated_ball (g := g⁻¹) entry (by simpa only [inv_inv] using priorHit)
  exact ⟨hit.1, solvedBy_mono hit.2 fit⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
