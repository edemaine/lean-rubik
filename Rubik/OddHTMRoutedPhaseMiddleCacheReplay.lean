module

public import Rubik.OddHTMRoutedPhaseFusedReplay
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Middle-edge ranks have only 24 values. Verify their saved permutations once
and use table lookups when replaying subgroup rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

abbrev MiddleOrbitCache := Fin 16 → Bool → Fin 24 → Fin 24
abbrev MiddleMoveCache := Fin 10 → Fin 24 → Fin 24

def RawColumnPredecessor.applySingle (pred : RawColumnPredecessor) (bits : Nat) : Nat :=
  let src := (phaseFusedOrbitRoute pred.axis pred.invert).applyFast bits
  (pred.move.map fun t => (phaseRawMoveRoute t).applyFast src).getD src

private theorem RawColumnPredecessor.applySingle_eq (pred : RawColumnPredecessor) (bits : Nat) :
    pred.applySingle bits =
    let src := (phaseFusedOrbitRoute pred.axis pred.invert).apply bits
    (pred.move.map fun t => (phaseRawMoveRoute t).apply src).getD src := by
  simp only [RawColumnPredecessor.applySingle, RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
    RawColumnRoute.applyFast_eq (phaseRawMoveRoute_valid _)]

def rawMiddleCachedUnion (orbits : MiddleOrbitCache) (moves : MiddleMoveCache)
    (prior : Fin 40320 → RawMixedRow) (lane : Fin 24) : List RawColumnPredecessor → Nat
  | [] => 0
  | pred :: rest =>
    let m := orbits pred.axis pred.invert ((pred.move.map fun t => moves t lane).getD lane)
    let row := prior pred.anchor
    pred.applySingle (row.1 ||| row.2[m.val]) ||| rawMiddleCachedUnion orbits moves prior lane rest

private theorem rawMiddleCachedUnion_eq {orbits : MiddleOrbitCache} {moves : MiddleMoveCache}
    (orbit : ∀ a i m, orbits a i m = orbitMiddlePull a i m)
    (move : ∀ t m, moves t m = recordedMoves[t.val].pull.middle m)
    (prior : Fin 40320 → RawMixedRow) (lane : Fin 24) (steps : List RawColumnPredecessor) :
    rawMiddleCachedUnion orbits moves prior lane steps =
    rawLaneFusedUnion (fun c => mergeRawColumns (prior c).1 (prior c).2) lane steps := by
  have get (c : Fin 40320) (m : Fin 24) :
      (mergeRawColumns (prior c).1 (prior c).2).get m = (prior c).1 ||| (prior c).2[m.val] := by
    change (mergeRawColumns (prior c).1 (prior c).2)[m.val] = _
    simp only [mergeRawColumns, Vector.getElem_ofFn]
  induction steps with
  | nil => rfl
  | cons pred rest ih =>
    simp only [rawMiddleCachedUnion, rawLaneFusedUnion, ih, RawColumnPredecessor.pullLaneFused,
      RawColumnPredecessor.applySingle_eq, orbit, move, get]

def RawLaneReplayRow.checkMiddleCached (row : RawLaneReplayRow) (orbits : MiddleOrbitCache)
    (moves : MiddleMoveCache) (prior : Fin 40320 → RawMixedRow) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    (List.finRange 24).all fun lane =>
      let wanted := row.lanes[lane.val]
      if wanted = 0 then true else
        let used := row.predecessors.filter fun pred => row.selected.testBit (11 * lane.val + pred.code)
        (wanted &&& rawMiddleCachedUnion orbits moves prior lane used) == wanted

def RawColumnReplayRow.checkSingle (row : RawColumnReplayRow)
    (prior : Fin 40320 → Nat) (fallback : Nat) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    ((row.columns &&& row.predecessors.foldl
      (fun bits pred => bits ||| pred.applySingle (prior pred.anchor)) fallback) == row.columns)

def RawMixedReplayRow.checkMiddleCached (row : RawMixedReplayRow) (orbits : MiddleOrbitCache)
    (moves : MiddleMoveCache) (prior : Fin 40320 → RawMixedRow) : Bool :=
  (row.lane.corner == row.scalar.corner) &&
    row.lane.checkMiddleCached orbits moves prior &&
    checkRawColumnsInLanes row.lane.corner row.fallbackColumns row.lane.lanes &&
    row.scalar.checkSingle (fun c => (prior c).1) row.fallbackColumns

private theorem RawMixedReplayRow.checkMiddleCached_eq {orbits : MiddleOrbitCache} {moves : MiddleMoveCache}
    (orbit : ∀ a i m, orbits a i m = orbitMiddlePull a i m)
    (move : ∀ t m, moves t m = recordedMoves[t.val].pull.middle m)
    (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) :
    row.checkMiddleCached orbits moves prior = row.checkFused prior := by
  simp only [RawMixedReplayRow.checkMiddleCached, RawMixedReplayRow.checkFused,
    RawLaneReplayRow.checkMiddleCached, RawLaneReplayRow.checkFused, rawMiddleCachedUnion_eq orbit move,
    RawColumnReplayRow.checkSingle, RawColumnReplayRow.check, RawColumnReplayRow.union,
    RawColumnPredecessor.pull, RawColumnPredecessor.applySingle_eq]

private theorem savedRawMixedLayer_sound_middleCached {r : Nat} {rows : List RawMixedReplayRow}
    {prior : Fin 40320 → RawMixedRow} {orbits : MiddleOrbitCache} {moves : MiddleMoveCache}
    (orbit : ∀ a i m, orbits a i m = orbitMiddlePull a i m)
    (move : ∀ t m, moves t m = recordedMoves[t.val].pull.middle m)
    (proved : ∀ c, (prior c).Sound r c)
    (checked : rows.all (fun row => row.checkMiddleCached orbits moves prior) = true)
    (corner : Fin 40320) : (savedRawMixedLayer rows corner).Sound (r + 1) corner :=
  savedRawMixedLayer_sound_fused proved (by simpa only [RawMixedReplayRow.checkMiddleCached_eq orbit move] using checked) corner

def orbitRankTable : Vector (Vector (Fin 24) 24 × Vector (Fin 24) 24) 16 := #v[
  (#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], #v[0, 1, 2, 5, 4, 3, 6, 7, 14, 23, 22, 15, 12, 19, 8, 11, 16, 21, 18, 13, 20, 17, 10, 9]),
  (#v[0, 1, 18, 19, 12, 13, 6, 7, 22, 23, 14, 15, 4, 5, 10, 11, 16, 17, 2, 3, 20, 21, 8, 9], #v[0, 1, 18, 13, 12, 19, 6, 7, 10, 9, 8, 11, 4, 3, 22, 15, 16, 21, 2, 5, 20, 17, 14, 23]),
  (#v[0, 4, 18, 22, 6, 10, 12, 16, 19, 21, 8, 11, 1, 3, 13, 15, 7, 9, 2, 5, 20, 23, 14, 17], #v[0, 4, 18, 10, 6, 22, 12, 16, 13, 17, 14, 15, 1, 5, 19, 11, 7, 23, 2, 3, 20, 9, 8, 21]),
  (#v[0, 6, 2, 14, 12, 8, 1, 7, 5, 23, 19, 11, 4, 22, 3, 15, 16, 21, 18, 10, 20, 17, 13, 9], #v[0, 6, 2, 8, 12, 14, 1, 7, 3, 9, 13, 15, 4, 10, 5, 11, 16, 17, 18, 22, 20, 21, 19, 23]),
  (#v[0, 12, 18, 13, 1, 19, 4, 16, 10, 17, 5, 11, 6, 14, 22, 15, 7, 23, 2, 8, 20, 9, 3, 21], #v[0, 12, 18, 19, 1, 13, 4, 16, 22, 21, 3, 15, 6, 8, 10, 11, 7, 9, 2, 14, 20, 23, 5, 17]),
  (#v[0, 6, 18, 10, 4, 22, 1, 7, 13, 9, 3, 15, 12, 8, 19, 11, 16, 21, 2, 14, 20, 17, 5, 23], #v[0, 6, 18, 22, 4, 10, 1, 7, 19, 23, 5, 11, 12, 14, 13, 15, 16, 17, 2, 8, 20, 21, 3, 9]),
  (#v[0, 12, 2, 8, 6, 14, 4, 16, 3, 21, 22, 15, 1, 19, 5, 11, 7, 23, 18, 13, 20, 9, 10, 17], #v[0, 12, 2, 14, 6, 8, 4, 16, 5, 17, 10, 11, 1, 13, 3, 15, 7, 9, 18, 19, 20, 23, 22, 21]),
  (#v[0, 4, 2, 5, 1, 3, 12, 16, 14, 17, 13, 15, 6, 10, 8, 11, 7, 9, 18, 22, 20, 23, 19, 21], #v[0, 4, 2, 3, 1, 5, 12, 16, 8, 21, 19, 11, 6, 22, 14, 15, 7, 23, 18, 10, 20, 9, 13, 17]),
  (#v[0, 6, 18, 10, 4, 22, 1, 7, 13, 9, 3, 15, 12, 8, 19, 11, 16, 21, 2, 14, 20, 17, 5, 23], #v[0, 6, 18, 22, 4, 10, 1, 7, 19, 23, 5, 11, 12, 14, 13, 15, 16, 17, 2, 8, 20, 21, 3, 9]),
  (#v[0, 6, 2, 14, 12, 8, 1, 7, 5, 23, 19, 11, 4, 22, 3, 15, 16, 21, 18, 10, 20, 17, 13, 9], #v[0, 6, 2, 8, 12, 14, 1, 7, 3, 9, 13, 15, 4, 10, 5, 11, 16, 17, 18, 22, 20, 21, 19, 23]),
  (#v[0, 4, 2, 5, 1, 3, 12, 16, 14, 17, 13, 15, 6, 10, 8, 11, 7, 9, 18, 22, 20, 23, 19, 21], #v[0, 4, 2, 3, 1, 5, 12, 16, 8, 21, 19, 11, 6, 22, 14, 15, 7, 23, 18, 10, 20, 9, 13, 17]),
  (#v[0, 1, 18, 19, 12, 13, 6, 7, 22, 23, 14, 15, 4, 5, 10, 11, 16, 17, 2, 3, 20, 21, 8, 9], #v[0, 1, 18, 13, 12, 19, 6, 7, 10, 9, 8, 11, 4, 3, 22, 15, 16, 21, 2, 5, 20, 17, 14, 23]),
  (#v[0, 12, 2, 8, 6, 14, 4, 16, 3, 21, 22, 15, 1, 19, 5, 11, 7, 23, 18, 13, 20, 9, 10, 17], #v[0, 12, 2, 14, 6, 8, 4, 16, 5, 17, 10, 11, 1, 13, 3, 15, 7, 9, 18, 19, 20, 23, 22, 21]),
  (#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], #v[0, 1, 2, 5, 4, 3, 6, 7, 14, 23, 22, 15, 12, 19, 8, 11, 16, 21, 18, 13, 20, 17, 10, 9]),
  (#v[0, 12, 18, 13, 1, 19, 4, 16, 10, 17, 5, 11, 6, 14, 22, 15, 7, 23, 2, 8, 20, 9, 3, 21], #v[0, 12, 18, 19, 1, 13, 4, 16, 22, 21, 3, 15, 6, 8, 10, 11, 7, 9, 2, 14, 20, 23, 5, 17]),
  (#v[0, 4, 18, 22, 6, 10, 12, 16, 19, 21, 8, 11, 1, 3, 13, 15, 7, 9, 2, 5, 20, 23, 14, 17], #v[0, 4, 18, 10, 6, 22, 12, 16, 13, 17, 14, 15, 1, 5, 19, 11, 7, 23, 2, 3, 20, 9, 8, 21])
]

def movedRankTable : Vector (Vector (Fin 24) 24) 10 := #v[
  #v[1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8, 19, 18, 23, 22, 21, 20, 13, 12, 17, 16, 15, 14],
  #v[6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 22, 23, 21, 20, 18, 19],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[4, 5, 3, 2, 0, 1, 22, 23, 21, 20, 18, 19, 16, 17, 15, 14, 12, 13, 10, 11, 9, 8, 6, 7],
  #v[12, 13, 14, 15, 16, 17, 8, 9, 6, 7, 11, 10, 0, 1, 2, 3, 4, 5, 19, 18, 23, 22, 21, 20]
]

def savedMiddleOrbit : MiddleOrbitCache := fun a i m =>
  let row := orbitRankTable[a.val]
  (if i then row.2 else row.1)[m.val]

def savedMiddleMove : MiddleMoveCache := fun t m => movedRankTable[t.val][m.val]

private theorem savedMiddleOrbit_correct (a : Fin 16) (i : Bool) (m : Fin 24) :
    savedMiddleOrbit a i m = orbitMiddlePull a i m := by
  suffices h : (List.finRange 24).all (fun k =>
      savedMiddleOrbit a i k == orbitMiddlePull a i k) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp h m (List.mem_finRange m))
  fin_cases a <;> cases i <;> decide +kernel

private theorem savedMiddleMove_correct (t : Fin 10) (m : Fin 24) :
    savedMiddleMove t m = recordedMoves[t.val].pull.middle m := by
  suffices h : (List.finRange 24).all (fun k =>
      savedMiddleMove t k == recordedMoves[t.val].pull.middle k) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp h m (List.mem_finRange m))
  fin_cases t <;> decide +kernel


def RawMixedReplayRow.checkCachedRanks (row : RawMixedReplayRow)
    (prior : Fin 40320 → RawMixedRow) : Bool :=
  row.checkMiddleCached savedMiddleOrbit savedMiddleMove prior

theorem savedRawMixedLayer_sound_cachedRanks {r : Nat} {rows : List RawMixedReplayRow}
    {prior : Fin 40320 → RawMixedRow} (proved : ∀ c, (prior c).Sound r c)
    (checked : rows.all (fun row => row.checkCachedRanks prior) = true)
    (corner : Fin 40320) : (savedRawMixedLayer rows corner).Sound (r + 1) corner :=
  savedRawMixedLayer_sound_middleCached savedMiddleOrbit_correct savedMiddleMove_correct proved checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
