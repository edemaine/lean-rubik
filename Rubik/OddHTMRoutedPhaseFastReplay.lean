module

public import Rubik.OddHTMRoutedPhaseFusedReplay
public import Rubik.OddHTMRoutedPhaseRawFastRoute

/-! Replay the saved lane and column certificates with direct bitmap swaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def RawColumnPredecessor.applyFast (pred : RawColumnPredecessor) (bits : Nat) : Nat :=
  let source := (phaseFusedOrbitRoute pred.axis pred.invert).applyFast bits
  (pred.move.map fun t => (phaseRawMoveRoute t).applyFast source).getD source

private theorem RawColumnPredecessor.applyFast_eq (pred : RawColumnPredecessor) (bits : Nat) :
    pred.applyFast bits =
      let source := (phaseFusedOrbitRoute pred.axis pred.invert).apply bits
      (pred.move.map fun t => (phaseRawMoveRoute t).apply source).getD source := by
  simp only [RawColumnPredecessor.applyFast,
    RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid pred.axis pred.invert),
    fun t => RawColumnRoute.applyFast_eq (phaseRawMoveRoute_valid t)]

def RawColumnPredecessor.pullLaneFast (pred : RawColumnPredecessor)
    (prior : Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  let moved := (pred.move.map fun t => recordedMoves[t.val].pull.middle lane).getD lane
  pred.applyFast ((prior pred.anchor).get (orbitMiddlePull pred.axis pred.invert moved))

private theorem RawColumnPredecessor.pullLaneFast_eq (pred : RawColumnPredecessor)
    (prior : Fin 40320 → RawLanes) (lane : Fin 24) :
    pred.pullLaneFast prior lane = pred.pullLaneFused prior lane := by
  simp only [RawColumnPredecessor.pullLaneFast, RawColumnPredecessor.pullLaneFused, pred.applyFast_eq]

def rawLaneFastUnion (prior : Fin 40320 → RawLanes) (lane : Fin 24) :
    List RawColumnPredecessor → Nat
  | [] => 0
  | pred :: rest => pred.pullLaneFast prior lane ||| rawLaneFastUnion prior lane rest

private theorem rawLaneFastUnion_eq (prior : Fin 40320 → RawLanes) (lane : Fin 24)
    (steps : List RawColumnPredecessor) : rawLaneFastUnion prior lane steps = rawLaneFusedUnion prior lane steps := by
  induction steps with
  | nil => rfl
  | cons pred rest ih => simp only [rawLaneFastUnion, rawLaneFusedUnion, pred.pullLaneFast_eq, ih]

def RawLaneReplayRow.checkFast (row : RawLaneReplayRow) (prior : Fin 40320 → RawLanes) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    (List.finRange 24).all fun m =>
      let wanted := row.lanes[m.val]
      if wanted = 0 then true else
        let used := row.predecessors.filter fun pred => row.selected.testBit (11 * m.val + pred.code)
        (wanted &&& rawLaneFastUnion prior m used) == wanted

private theorem RawLaneReplayRow.checkFast_eq (row : RawLaneReplayRow) (prior : Fin 40320 → RawLanes) :
    row.checkFast prior = row.checkFused prior := by
  simp only [RawLaneReplayRow.checkFast, RawLaneReplayRow.checkFused, rawLaneFastUnion_eq]

def RawColumnReplayRow.checkFast (row : RawColumnReplayRow) (prior : Fin 40320 → Nat) (fallback : Nat) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    ((row.columns &&& row.predecessors.foldl (fun bits pred => bits ||| pred.applyFast (prior pred.anchor))
      fallback) == row.columns)

private theorem RawColumnReplayRow.checkFast_eq (row : RawColumnReplayRow)
    (prior : Fin 40320 → Nat) (fallback : Nat) : row.checkFast prior fallback =
      row.check phaseRawMoveRoute phaseFusedOrbitRoute prior fallback := by
  simp only [RawColumnReplayRow.checkFast, RawColumnReplayRow.check, RawColumnReplayRow.union,
    RawColumnPredecessor.applyFast_eq, RawColumnPredecessor.pull]

def RawMixedReplayRow.checkFast (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) : Bool :=
  (row.lane.corner == row.scalar.corner) &&
    row.lane.checkFast (fun c => mergeRawColumns (prior c).1 (prior c).2) &&
    checkRawColumnsInLanes row.lane.corner row.fallbackColumns row.lane.lanes &&
    row.scalar.checkFast (fun c => (prior c).1) row.fallbackColumns

theorem RawMixedReplayRow.checkFast_eq (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) :
    row.checkFast prior = row.checkFused prior := by
  simp only [RawMixedReplayRow.checkFast, RawMixedReplayRow.checkFused, RawLaneReplayRow.checkFast_eq,
    RawColumnReplayRow.checkFast_eq]

theorem savedRawMixedLayer_sound_fast {r : Nat} {rows : List RawMixedReplayRow}
    {prior : Fin 40320 → RawMixedRow} (proved : ∀ c, (prior c).Sound r c)
    (checked : rows.all (fun row => row.checkFast prior) = true) (corner : Fin 40320) :
    (savedRawMixedLayer rows corner).Sound (r + 1) corner :=
  savedRawMixedLayer_sound_fused proved (by simpa only [RawMixedReplayRow.checkFast_eq] using checked) corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
