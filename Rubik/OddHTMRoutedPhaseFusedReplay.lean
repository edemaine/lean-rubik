module

public import Rubik.OddHTMRoutedPhaseFusedOrbit
public import Rubik.OddHTMRoutedPhaseRawMixed

/-! Replay the same subgroup certificates with one network per orbit route. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

theorem phaseFusedOrbitRoute_apply (a : Fin 16) (invert : Bool) (bits : Nat) :
    (phaseFusedOrbitRoute a invert).apply bits = (phaseRawOrbitRoute a invert).apply bits :=
  RawColumnRoute.apply_eq_of_valid (phaseFusedOrbitRoute_valid a invert) (phaseRawOrbitRoute_valid a invert) bits

def RawColumnPredecessor.pullLaneFused (pred : RawColumnPredecessor)
    (prior : Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  let moved := (pred.move.map fun t => recordedMoves[t.val].pull.middle lane).getD lane
  let source := (phaseFusedOrbitRoute pred.axis pred.invert).apply
    ((prior pred.anchor).get (orbitMiddlePull pred.axis pred.invert moved))
  (pred.move.map fun t => (phaseRawMoveRoute t).apply source).getD source

private theorem RawColumnPredecessor.pullLaneFused_eq (pred : RawColumnPredecessor)
    (prior : Fin 40320 → RawLanes) (lane : Fin 24) :
    pred.pullLaneFused prior lane = pred.pullLane prior lane := by
  simp only [RawColumnPredecessor.pullLaneFused, RawColumnPredecessor.pullLane, phaseFusedOrbitRoute_apply]

def rawLaneFusedUnion (prior : Fin 40320 → RawLanes) (lane : Fin 24) :
    List RawColumnPredecessor → Nat
  | [] => 0
  | pred :: rest => pred.pullLaneFused prior lane ||| rawLaneFusedUnion prior lane rest

private theorem rawLaneFusedUnion_eq (prior : Fin 40320 → RawLanes) (lane : Fin 24)
    (steps : List RawColumnPredecessor) :
    rawLaneFusedUnion prior lane steps = rawLaneUnion prior lane steps := by
  induction steps with
  | nil => rfl
  | cons pred rest ih =>
    simp only [rawLaneFusedUnion, rawLaneUnion, pred.pullLaneFused_eq, ih]

def RawLaneReplayRow.checkFused (row : RawLaneReplayRow) (prior : Fin 40320 → RawLanes) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    (List.finRange 24).all fun m =>
      let wanted := row.lanes[m.val]
      if wanted = 0 then true else
        let used := row.predecessors.filter fun pred => row.selected.testBit (11 * m.val + pred.code)
        (wanted &&& rawLaneFusedUnion prior m used) == wanted

private theorem RawLaneReplayRow.checkFused_eq (row : RawLaneReplayRow) (prior : Fin 40320 → RawLanes) :
    row.checkFused prior = row.check prior := by
  simp only [RawLaneReplayRow.checkFused, RawLaneReplayRow.check, rawLaneFusedUnion_eq]

private theorem rawScalarCheck_fused (row : RawColumnReplayRow)
    (prior : Fin 40320 → Nat) (fallback : Nat) :
    row.check phaseRawMoveRoute phaseFusedOrbitRoute prior fallback =
      row.check phaseRawMoveRoute phaseRawOrbitRoute prior fallback := by
  simp only [RawColumnReplayRow.check, RawColumnReplayRow.union, RawColumnPredecessor.pull,
    phaseFusedOrbitRoute_apply]

def RawMixedReplayRow.checkFused (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) : Bool :=
  (row.lane.corner == row.scalar.corner) &&
    row.lane.checkFused (fun c => mergeRawColumns (prior c).1 (prior c).2) &&
    checkRawColumnsInLanes row.lane.corner row.fallbackColumns row.lane.lanes &&
    row.scalar.check phaseRawMoveRoute phaseFusedOrbitRoute (fun c => (prior c).1) row.fallbackColumns

theorem RawMixedReplayRow.checkFused_eq (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) :
    row.checkFused prior = row.check prior := by
  simp only [RawMixedReplayRow.checkFused, RawMixedReplayRow.check, RawLaneReplayRow.checkFused_eq,
    rawScalarCheck_fused]

theorem savedRawMixedLayer_sound_fused {r : Nat} {rows : List RawMixedReplayRow}
    {prior : Fin 40320 → RawMixedRow} (proved : ∀ c, (prior c).Sound r c)
    (checked : rows.all (fun row => row.checkFused prior) = true) (corner : Fin 40320) :
    (savedRawMixedLayer rows corner).Sound (r + 1) corner :=
  savedRawMixedLayer_sound proved (by simpa only [RawMixedReplayRow.checkFused_eq] using checked) corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
