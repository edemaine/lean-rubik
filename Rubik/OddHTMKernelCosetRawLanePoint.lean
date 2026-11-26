module

public import Rubik.OddHTMKernelCosetRawLanes

/-! Read one translated subgroup bit by transporting its index. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo CosetBitmap

set_option maxRecDepth 8192

def CosetColumnSource.laneMarkedAt {n : Nat} (source : CosetColumnSource n)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (q : DensePhaseTwo) : Bool :=
  let lane := middle source.entry (pairedOfLegacy q).2.2
  let image := orbitMiddlePull source.axis source.invert lane
  let edge := routeIndex (routes source.entry).stages q.2.1.val
  let address := routeIndex (phaseRawOrbitRoute source.axis source.invert).stages edge
  ((prior source.entry source.anchor).get image).testBit address

theorem CosetColumnSource.laneMarkedAt_eq {n : Nat} {entries : Fin n → CosetEntryWord}
    {routes : Fin n → RawColumnRoute} {middle : Fin n → Fin 24 → Fin 24}
    {prior : Fin n → Fin 40320 → RawLanes} {source : CosetColumnSource n}
    (move : (routes source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (middleEq : ∀ lane, middle source.entry lane =
      (step (routedPhaseWord (entries source.entry).shift) (0, 0, lane)).2.2)
    (g : preservedPhase) :
    source.laneMarkedAt routes middle prior (rowCoords g) =
      (source.pullLane entries routes prior (PairedPhaseTwo.coords g).2.2).testBit (rawEdgeRank g).val := by
  unfold CosetColumnSource.laneMarkedAt CosetColumnSource.pullLane
  simp only [pairedOfLegacy_rowCoords, middleEq, CosetColumnSource.lane]
  have edge : (rowCoords g).2.1 = rawEdgeRank g := rfl
  rw [edge, move.pull, (phaseRawOrbitRoute_valid source.axis source.invert).pull,
    (routes source.entry).apply_testBit move,
    (phaseRawOrbitRoute source.axis source.invert).apply_testBit (phaseRawOrbitRoute_valid _ _)]

theorem CosetColumnSource.laneMarkedAt_sound {n radius budget : Nat} {entries : Fin n → CosetEntryWord}
    {base : PositionPerm} {routes : Fin n → RawColumnRoute} {prior : Fin n → Fin 40320 → RawLanes}
    {middle : Fin n → Fin 24 → Fin 24} {source : CosetColumnSource n} {corner : Fin 40320}
    (entry : CosetHit base (entries source.entry).moves.length (routedPhaseWord (entries source.entry).shift).val)
    (fit : (entries source.entry).moves.length + radius ≤ budget)
    (move : (routes source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (middleEq : ∀ lane, middle source.entry lane =
      (step (routedPhaseWord (entries source.entry).shift) (0, 0, lane)).2.2)
    (rows : ∀ c, RawLaneSound radius c (prior source.entry c))
    (checked : source.check entries corner = true)
    (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = corner)
    (marked : source.laneMarkedAt routes middle prior (rowCoords g) = true) :
    CosetHit base budget (g⁻¹).val := by
  rw [source.laneMarkedAt_eq move middleEq] at marked
  exact CosetColumnSource.sound_lane entry fit move rows checked g hc marked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
