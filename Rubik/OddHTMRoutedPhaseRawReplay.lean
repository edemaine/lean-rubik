module

public import Rubik.OddHTMRoutedPhaseRawMoveModel
import Mathlib.Tactic

/-! Replay full outer-edge columns from representative corner rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

structure RawColumnPredecessor where
  move : Option (Fin 10)
  source : Fin 40320
  axis : Fin 16
  invert : Bool
  anchor : Fin 40320

def RawColumnPredecessor.check (pred : RawColumnPredecessor) (corner : Fin 40320) : Bool :=
  let source := (pred.move.map fun t => recordedMoves[t.val].pull.corner corner).getD corner
  (source == pred.source) && checkOrbitCorner pred.axis pred.invert pred.source pred.anchor

def RawColumnPredecessor.pull (pred : RawColumnPredecessor)
    (moves : Fin 10 → RawColumnRoute) (orbits : Fin 16 → Bool → RawColumnRoute)
    (prior : Fin 40320 → Nat) : Nat :=
  let source := (orbits pred.axis pred.invert).apply (prior pred.anchor)
  (pred.move.map fun t => (moves t).apply source).getD source

theorem RawColumnPredecessor.sound {pred : RawColumnPredecessor} {corner : Fin 40320} {radius : Nat}
    {moves : Fin 10 → RawColumnRoute} {orbits : Fin 16 → Bool → RawColumnRoute} {prior : Fin 40320 → Nat}
    (moveValid : ∀ t, (moves t).Valid (rawEdgeMul (recordedInverse t)))
    (orbitValid : ∀ a inv, (orbits a inv).Valid (orbitRawEdgePull a inv))
    (sound : ∀ c, RawColumnSound radius c (prior c)) (checked : pred.check corner = true) :
    RawColumnSound (radius + 1) corner (pred.pull moves orbits prior) := by
  obtain ⟨source, orbit⟩ := Bool.and_eq_true_iff.mp checked
  have anchor := checkOrbitCorner_sound orbit
  have fromAnchor : RawColumnSound radius (orbitCornerPull pred.axis pred.invert pred.source)
      (prior pred.anchor) := by
    rw [anchor]
    exact sound pred.anchor
  have row := RawColumnSound.orbit (orbitValid pred.axis pred.invert) fromAnchor
  cases hm : pred.move with
  | none =>
    have same : corner = pred.source := beq_iff_eq.mp (by simpa only [hm, Option.map_none, Option.getD_none] using source)
    intro g hc marked
    have hit := row g (hc.trans same) (by simpa only [RawColumnPredecessor.pull, hm, Option.map_none,
      Option.getD_none] using marked)
    exact ⟨hit.1, solvedBy_mono hit.2 (Nat.le_succ _)⟩
  | some t =>
    have same : recordedMoves[t.val].pull.corner corner = pred.source :=
      beq_iff_eq.mp (by simpa only [hm, Option.map_some, Option.getD_some] using source)
    rw [(recordedPulls_valid t).corner (corner, 0, 0)] at same
    have prepared : RawColumnSound radius (step (recordedInverse t) (corner, 0, 0)).1
        ((orbits pred.axis pred.invert).apply (prior pred.anchor)) := by
      rw [same]
      exact row
    have solved := RawColumnSound.prepass (moveValid t) prepared
    simpa only [RawColumnPredecessor.pull, hm, Option.map_some, Option.getD_some] using solved

structure RawColumnReplayRow where
  corner : Fin 40320
  columns : Nat
  predecessors : List RawColumnPredecessor

def RawColumnReplayRow.union (row : RawColumnReplayRow)
    (moves : Fin 10 → RawColumnRoute) (orbits : Fin 16 → Bool → RawColumnRoute)
    (prior : Fin 40320 → Nat) (fallback : Nat) : Nat :=
  row.predecessors.foldl (fun bits pred => bits ||| pred.pull moves orbits prior) fallback

def RawColumnReplayRow.check (row : RawColumnReplayRow)
    (moves : Fin 10 → RawColumnRoute) (orbits : Fin 16 → Bool → RawColumnRoute)
    (prior : Fin 40320 → Nat) (fallback : Nat) : Bool :=
  row.predecessors.all (fun pred => pred.check row.corner) &&
    ((row.columns &&& row.union moves orbits prior fallback) == row.columns)

private theorem rawColumnFold_sound {radius : Nat} {corner : Fin 40320}
    (steps : List RawColumnPredecessor) (pulled : RawColumnPredecessor → Nat)
    (sound : ∀ p ∈ steps, RawColumnSound radius corner (pulled p)) {fallback : Nat}
    (fromFallback : RawColumnSound radius corner fallback) :
    RawColumnSound radius corner (steps.foldl (fun bits p => bits ||| pulled p) fallback) := by
  induction steps generalizing fallback with
  | nil => exact fromFallback
  | cons p rest ih =>
    apply ih (fun q hq => sound q (List.mem_cons_of_mem _ hq))
    intro g hc mark
    rw [Nat.testBit_or] at mark
    exact (Bool.or_eq_true_iff.mp mark).elim (fromFallback g hc) (sound p List.mem_cons_self g hc)

theorem RawColumnReplayRow.sound {row : RawColumnReplayRow} {radius fallback : Nat}
    {moves : Fin 10 → RawColumnRoute} {orbits : Fin 16 → Bool → RawColumnRoute} {prior : Fin 40320 → Nat}
    (moveValid : ∀ t, (moves t).Valid (rawEdgeMul (recordedInverse t)))
    (orbitValid : ∀ a inv, (orbits a inv).Valid (orbitRawEdgePull a inv))
    (sound : ∀ c, RawColumnSound radius c (prior c))
    (fromFallback : RawColumnSound (radius + 1) row.corner fallback)
    (checked : row.check moves orbits prior fallback = true) :
    RawColumnSound (radius + 1) row.corner row.columns := by
  obtain ⟨sources, bits⟩ := Bool.and_eq_true_iff.mp checked
  have reached : RawColumnSound (radius + 1) row.corner (row.union moves orbits prior fallback) :=
    rawColumnFold_sound row.predecessors (fun pred => pred.pull moves orbits prior)
      (fun pred hp => pred.sound moveValid orbitValid sound (List.all_eq_true.mp sources pred hp)) fromFallback
  intro g hc marked
  have included := congrArg (fun n : Nat => n.testBit (rawEdgeRank g).val) (beq_iff_eq.mp bits)
  rw [Nat.testBit_and, marked, Bool.true_and] at included
  exact reached g hc included

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
