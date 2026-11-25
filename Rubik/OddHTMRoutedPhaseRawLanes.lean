module

public import Rubik.OddHTMRoutedPhaseRawOrbitReplay
public import Rubik.OddHTMRoutedPhaseMiddleOrbit
import Mathlib.Tactic

/-! Partial outer-edge columns use independently saved middle-edge lanes,
with the same symmetry and move routes as the full columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev RawLanes := Vector Nat 24

def RawLaneSound (radius : Nat) (corner : Fin 40320) (lanes : RawLanes) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
    (lanes[(PairedPhaseTwo.coords g).2.2.val]).testBit (rawEdgeRank g).val = true → CosetHit 1 radius g.val

def mergeRawColumns (columns : Nat) (lanes : RawLanes) : RawLanes :=
  Vector.ofFn fun m => columns ||| lanes[m.val]

theorem RawColumnSound.merge_lanes {radius : Nat} {corner : Fin 40320} {columns : Nat} {lanes : RawLanes}
    (shared : RawColumnSound radius corner columns) (remaining : RawLaneSound radius corner lanes) :
    RawLaneSound radius corner (mergeRawColumns columns lanes) := by
  intro g hc marked
  simp only [mergeRawColumns, Vector.getElem_ofFn, Nat.testBit_or, Bool.or_eq_true] at marked
  exact marked.elim (shared g hc) (remaining g hc)

theorem RawLaneSound.orbit_lane {r : Nat} {c : Fin 40320} {lanes : RawLanes}
    (axis : Fin 16) (invert : Bool) (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = c)
    (proved : RawLaneSound r (orbitCornerPull axis invert c) lanes)
    (mark : ((phaseRawOrbitRoute axis invert).apply
      (lanes.get (orbitMiddlePull axis invert (PairedPhaseTwo.coords g).2.2))).testBit
      (rawEdgeRank g).val = true) :
    CosetHit 1 r g.val := by
  let h := phaseRowOrbit axis invert g
  have corner : (PairedPhaseTwo.coords h).1 = orbitCornerPull axis invert c := by
    rw [phaseRowOrbit_corner, hc]
  have middleEq : (PairedPhaseTwo.coords h).2.2 = orbitMiddlePull axis invert (PairedPhaseTwo.coords g).2.2 :=
    phaseRowOrbit_middle axis invert g
  have edgeEq : rawEdgeRank h = orbitRawEdgePull axis invert (rawEdgeRank g) := phaseRowOrbit_edge axis invert g
  apply phaseRowOrbit_hit (a := axis) (invert := invert)
  apply proved h corner
  change (lanes.get (PairedPhaseTwo.coords h).2.2).testBit (rawEdgeRank h).val = true
  rw [middleEq, edgeEq, ← (phaseRawOrbitRoute axis invert).apply_testBit
    (phaseRawOrbitRoute_valid axis invert)]
  exact mark

def RawColumnPredecessor.pullLane (pred : RawColumnPredecessor)
    (prior : Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  let pulledLane := (pred.move.map fun t => recordedMoves[t.val].pull.middle lane).getD lane
  let source := (phaseRawOrbitRoute pred.axis pred.invert).apply
    ((prior pred.anchor).get (orbitMiddlePull pred.axis pred.invert pulledLane))
  (pred.move.map fun t => (phaseRawMoveRoute t).apply source).getD source

theorem RawColumnPredecessor.sound_lane {pred : RawColumnPredecessor} {corner : Fin 40320}
    {r : Nat} {prior : Fin 40320 → RawLanes}
    (priorSound : ∀ c, RawLaneSound r c (prior c)) (checked : pred.check corner = true)
    (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = corner)
    (marked : (pred.pullLane prior (PairedPhaseTwo.coords g).2.2).testBit (rawEdgeRank g).val = true) :
    CosetHit 1 (r + 1) g.val := by
  obtain ⟨source, orbit⟩ := Bool.and_eq_true_iff.mp checked
  have anchor := checkOrbitCorner_sound orbit
  have row : RawLaneSound r (orbitCornerPull pred.axis pred.invert pred.source) (prior pred.anchor) := by
    rw [anchor]
    exact priorSound pred.anchor
  cases hm : pred.move with
  | none =>
    have same : corner = pred.source :=
      beq_iff_eq.mp (by simpa only [hm, Option.map_none, Option.getD_none] using source)
    have hit := RawLaneSound.orbit_lane pred.axis pred.invert g (hc.trans same) row
      (by simpa only [RawColumnPredecessor.pullLane, hm, Option.map_none, Option.getD_none] using marked)
    exact ⟨hit.1, solvedBy_mono hit.2 (Nat.le_succ _)⟩
  | some t =>
    let a := recordedInverse t
    let h := a * g
    have earlier : PairedPhaseTwo.coords h = step a (PairedPhaseTwo.coords g) :=
      (step_correct a g).symm
    have hcorner : (PairedPhaseTwo.coords h).1 = pred.source := by
      rw [earlier, ← (recordedPulls_valid t).corner, hc]
      exact beq_iff_eq.mp (by simpa only [hm, Option.map_some, Option.getD_some] using source)
    have mid : (PairedPhaseTwo.coords h).2.2 = recordedMoves[t.val].pull.middle (PairedPhaseTwo.coords g).2.2 := by
      rw [earlier, (recordedPulls_valid t).middle]
    have edge : rawEdgeRank h = rawEdgeMul a (rawEdgeRank g) := by
      unfold rawEdgeRank rawEdgeMul h
      rw [map_mul, Equiv.symm_apply_apply]
    let pulled := recordedMoves[t.val].pull.middle (PairedPhaseTwo.coords g).2.2
    let src := (phaseRawOrbitRoute pred.axis pred.invert).apply
      ((prior pred.anchor).get (orbitMiddlePull pred.axis pred.invert pulled))
    have mark : ((phaseRawMoveRoute t).apply src).testBit (rawEdgeRank g).val = true := by
      simpa only [RawColumnPredecessor.pullLane, hm, Option.map_some, Option.getD_some, src, pulled] using marked
    rw [(phaseRawMoveRoute t).apply_testBit (phaseRawMoveRoute_valid t)] at mark
    have hit := RawLaneSound.orbit_lane pred.axis pred.invert h hcorner row (by
      rw [mid, edge]
      exact mark)
    have prepass := cosetHit_prepass hit (recordedTurn_mem t)
    let b := phaseTwoTurn (recordedTurn t) (recordedTurn_mem t)
    change CosetHit 1 (r + 1) (b * (b⁻¹ * g)).val at prepass
    rwa [mul_inv_cancel_left] at prepass

structure RawLaneReplayRow where
  corner : Fin 40320
  lanes : RawLanes
  predecessors : List RawColumnPredecessor
  selected : Nat

def RawColumnPredecessor.code (pred : RawColumnPredecessor) : Nat :=
  (pred.move.map fun t => t.val + 1).getD 0

def rawLaneUnion (prior : Fin 40320 → RawLanes) (lane : Fin 24) :
    List RawColumnPredecessor → Nat
  | [] => 0
  | pred :: rest => pred.pullLane prior lane ||| rawLaneUnion prior lane rest

def RawLaneReplayRow.check (row : RawLaneReplayRow) (prior : Fin 40320 → RawLanes) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    (List.finRange 24).all fun m =>
      let wanted := row.lanes[m.val]
      if wanted = 0 then true else
        let used := row.predecessors.filter fun pred => row.selected.testBit (11 * m.val + pred.code)
        (wanted &&& rawLaneUnion prior m used) == wanted

private theorem rawLaneUnion_marks {prior : Fin 40320 → RawLanes} {lane : Fin 24} {edge : Nat}
    {steps : List RawColumnPredecessor} (hit : (rawLaneUnion prior lane steps).testBit edge = true) :
    ∃ step ∈ steps, (step.pullLane prior lane).testBit edge = true := by
  induction steps with
  | nil => simp [rawLaneUnion] at hit
  | cons step rest ih =>
    simp only [rawLaneUnion, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with first | tail
    · exact ⟨step, List.mem_cons_self, first⟩
    · obtain ⟨s, used, marked⟩ := ih tail
      exact ⟨s, List.mem_cons_of_mem _ used, marked⟩

theorem RawLaneReplayRow.sound {row : RawLaneReplayRow} {r : Nat} {prior : Fin 40320 → RawLanes}
    (priorSound : ∀ c, RawLaneSound r c (prior c)) (checked : row.check prior = true) :
    RawLaneSound (r + 1) row.corner row.lanes := by
  obtain ⟨steps, lanes⟩ := Bool.and_eq_true_iff.mp checked
  intro g corner marked
  let m := (PairedPhaseTwo.coords g).2.2
  let e := (rawEdgeRank g).val
  let wanted := row.lanes[m.val]
  have nonzero : wanted ≠ 0 := by
    intro empty
    change wanted.testBit e = true at marked
    simp only [empty, Nat.zero_testBit, Bool.false_eq_true] at marked
  let used := row.predecessors.filter fun pred => row.selected.testBit (11 * m.val + pred.code)
  have cover := List.all_eq_true.mp lanes m (List.mem_finRange m)
  change (if wanted = 0 then true else (wanted &&& rawLaneUnion prior m used) == wanted) = true at cover
  simp only [nonzero, ite_false] at cover
  have step := congrArg (fun n : Nat => n.testBit e) (beq_iff_eq.mp cover)
  change wanted.testBit e = true at marked
  rw [Nat.testBit_and, marked, Bool.true_and] at step
  obtain ⟨pred, belongs, inherited⟩ := rawLaneUnion_marks step
  have valid := List.all_eq_true.mp steps pred (List.mem_of_mem_filter belongs)
  exact pred.sound_lane priorSound valid g corner inherited

theorem RawLaneSound.zero (r : Nat) (corner : Fin 40320) :
    RawLaneSound r corner (Vector.replicate 24 0) := by
  intro g _ marked
  simp at marked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
