module

public import Rubik.OddHTMRoutedPhaseMiddleCacheReplay
public import Rubik.OddHTMRoutedPhaseMoveOrbitModel

/-! Replay subgroup rows using the saved combined edge routes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

abbrev MoveOrbitCache := Fin 16 → Bool → Fin 10 → Option RawColumnRoute

def MoveOrbitCache.Sound (cache : MoveOrbitCache) : Prop :=
  ∀ axis invert turn route, cache axis invert turn = some route →
    route.Valid (orbitRawEdgePull axis invert ∘ rawEdgeMul (recordedInverse turn))

def RawColumnPredecessor.applyCachedMoveOrbit (pred : RawColumnPredecessor)
    (routes : MoveOrbitCache) (bits : Nat) : Nat :=
  let cached := pred.move.bind fun turn => routes pred.axis pred.invert turn
  (cached.map fun route => route.applyFast bits).getD (pred.applySingle bits)

theorem RawColumnPredecessor.applyCachedMoveOrbit_eq {routes : MoveOrbitCache} (sound : routes.Sound)
    (pred : RawColumnPredecessor) (bits : Nat) :
    pred.applyCachedMoveOrbit routes bits = pred.applySingle bits := by
  cases moved : pred.move with
  | none =>
    simp only [applyCachedMoveOrbit, moved, Option.bind_none, Option.map_none, Option.getD_none]
  | some turn =>
    cases selected : routes pred.axis pred.invert turn with
    | none =>
      simp only [applyCachedMoveOrbit, moved, Option.bind_some, selected, Option.map_none, Option.getD_none]
    | some route =>
      simp only [applyCachedMoveOrbit, moved, Option.bind_some, selected, Option.map_some, Option.getD_some,
        RawColumnPredecessor.applySingle]
      exact RawColumnRoute.applyFast_eq_moveOrbit (sound _ _ _ _ selected) bits

def rawMoveOrbitCachedUnion (routes : MoveOrbitCache)
    (orbits : MiddleOrbitCache) (moves : MiddleMoveCache)
    (prior : Fin 40320 → RawMixedRow) (lane : Fin 24) : List RawColumnPredecessor → Nat
  | [] => 0
  | pred :: rest =>
    let m := orbits pred.axis pred.invert ((pred.move.map fun t => moves t lane).getD lane)
    let row := prior pred.anchor
    pred.applyCachedMoveOrbit routes (row.1 ||| row.2[m.val]) |||
      rawMoveOrbitCachedUnion routes orbits moves prior lane rest

theorem rawMoveOrbitCachedUnion_eq {routes : MoveOrbitCache} (sound : routes.Sound)
    (orbits : MiddleOrbitCache) (moves : MiddleMoveCache)
    (prior : Fin 40320 → RawMixedRow) (lane : Fin 24) (steps : List RawColumnPredecessor) :
    rawMoveOrbitCachedUnion routes orbits moves prior lane steps =
      rawMiddleCachedUnion orbits moves prior lane steps := by
  induction steps with
  | nil => rfl
  | cons pred rest ih =>
    simp only [rawMoveOrbitCachedUnion, rawMiddleCachedUnion,
      RawColumnPredecessor.applyCachedMoveOrbit_eq sound, ih]

def RawLaneReplayRow.checkCachedMoveOrbit (row : RawLaneReplayRow) (routes : MoveOrbitCache)
    (prior : Fin 40320 → RawMixedRow) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    (List.finRange 24).all fun lane =>
      let wanted := row.lanes[lane.val]
      if wanted = 0 then true else
        let used := row.predecessors.filter fun pred => row.selected.testBit (11 * lane.val + pred.code)
        (wanted &&& rawMoveOrbitCachedUnion routes savedMiddleOrbit savedMiddleMove prior lane used) == wanted

def RawColumnReplayRow.checkCachedMoveOrbit (row : RawColumnReplayRow) (routes : MoveOrbitCache)
    (prior : Fin 40320 → Nat) (fallback : Nat) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    ((row.columns &&& row.predecessors.foldl
      (fun bits pred => bits ||| pred.applyCachedMoveOrbit routes (prior pred.anchor)) fallback) == row.columns)

def RawMixedReplayRow.checkCachedMoveOrbit (row : RawMixedReplayRow) (routes : MoveOrbitCache)
    (prior : Fin 40320 → RawMixedRow) : Bool :=
  (row.lane.corner == row.scalar.corner) &&
    row.lane.checkCachedMoveOrbit routes prior &&
    checkRawColumnsInLanes row.lane.corner row.fallbackColumns row.lane.lanes &&
    row.scalar.checkCachedMoveOrbit routes (fun c => (prior c).1) row.fallbackColumns

theorem RawMixedReplayRow.checkCachedMoveOrbit_eq {routes : MoveOrbitCache} (sound : routes.Sound)
    (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) :
    row.checkCachedMoveOrbit routes prior = row.checkCachedRanks prior := by
  simp only [checkCachedMoveOrbit, RawLaneReplayRow.checkCachedMoveOrbit,
    RawColumnReplayRow.checkCachedMoveOrbit, RawMixedReplayRow.checkCachedRanks,
    RawMixedReplayRow.checkMiddleCached, RawLaneReplayRow.checkMiddleCached, RawColumnReplayRow.checkSingle,
    RawColumnPredecessor.applyCachedMoveOrbit_eq sound, rawMoveOrbitCachedUnion_eq sound]

theorem savedRawMixedLayer_sound_cachedMoveOrbit {r : Nat} {rows : List RawMixedReplayRow}
    {prior : Fin 40320 → RawMixedRow} {routes : MoveOrbitCache}
    (routesSound : routes.Sound) (proved : ∀ c, (prior c).Sound r c)
    (checked : rows.all (fun row => row.checkCachedMoveOrbit routes prior) = true)
    (corner : Fin 40320) : (savedRawMixedLayer rows corner).Sound (r + 1) corner :=
  savedRawMixedLayer_sound_cachedRanks proved
    (by simpa only [RawMixedReplayRow.checkCachedMoveOrbit_eq routesSound] using checked) corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
