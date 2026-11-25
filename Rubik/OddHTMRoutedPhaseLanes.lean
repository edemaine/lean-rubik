module

public import Rubik.OddHTMRoutedPhaseSparse
import Mathlib.Tactic

/-! Check a saved row one requested middle-edge lane at a time. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

private theorem laneAt_marked (bits : Nat) (e : Fin 20160) (m : Fin 24) :
    (laneAt bits m).testBit e.val = bits.testBit (bitIndex e m) := by
  simp only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true e.isLt, Bool.true_and]

private theorem RowPull.moveLane_testBit {pull : RowPull} {a : preservedPhase}
    (h : pull.Valid a) (bits : Nat) (q : Coordinates) :
    (pull.moveLane bits q.2.2).testBit q.2.1.val =
      bits.testBit (bitIndex (step a q).2.1 (step a q).2.2) := by
  have hb : (pull.applyByLane bits).testBit (bitIndex q.2.1 q.2.2) =
      (pull.moveLane bits q.2.2).testBit q.2.1.val := by
    unfold RowPull.applyByLane bitIndex
    rw [packRows_testBit _ _ _ _ q.2.1.isLt]
    have hi : q.2.2.val < ((List.finRange 24).map (pull.moveLane bits)).length := by simp
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map, List.getElem_finRange]
    rfl
  rw [← hb, pull.applyByLane_eq h, pull.apply_testBit h]

def gatherLane (m : Fin 24) (prior : Nat) (sources : List (RowPull × Nat)) : Nat :=
  sources.foldl (fun bits (pull, row) => bits ||| pull.moveLane row m) (laneAt prior m)

def checkRowLanes (next prior : Nat) (sources : List (RowPull × Nat)) : Bool :=
  (List.finRange 24).all fun m =>
    let want := laneAt next m
    if want = 0 then true else (want &&& gatherLane m prior sources) == want

def RecordedRow.checkLanes (r : RecordedRow) (prior : Fin 40320 → Nat) : Bool :=
  checkRowLanes r.bits (prior r.corner) (r.sources prior)

theorem RecordedRow.soundLanes {r : RecordedRow} {prior : Fin 40320 → Nat} {radius : Nat}
    (sound : ∀ c, RowSound radius c (prior c)) (checked : r.checkLanes prior = true) :
    RowSound (radius + 1) r.corner r.bits := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  have hmark : (laneAt r.bits q.2.2).testBit q.2.1.val = true :=
    (laneAt_marked _ _ _).trans marked
  have hn : laneAt r.bits q.2.2 ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_testBit] at hmark
    contradiction
  have hm := List.all_eq_true.mp checked q.2.2 (List.mem_finRange q.2.2)
  change (if laneAt r.bits q.2.2 = 0 then true else
    (laneAt r.bits q.2.2 &&& gatherLane q.2.2 (prior r.corner) (r.sources prior)) ==
      laneAt r.bits q.2.2) = true at hm
  rw [ite_eq_right hn] at hm
  have hbit := congrArg (fun n : Nat => n.testBit q.2.1.val) (beq_iff_eq.mp hm)
  rw [Nat.testBit_and, hmark, Bool.true_and] at hbit
  revert hbit
  unfold gatherLane
  refine List.foldlRecOn
    (motive := fun n : Nat => n.testBit q.2.1.val = true → CosetHit 1 (radius + 1) g.val)
    _ _ ?_ ?_
  · intro hi
    exact (sound r.corner).mono (Nat.le_succ radius) g hc ((laneAt_marked _ _ _).symm.trans hi)
  · intro bits earlier p hp hnew
    rw [Nat.testBit_or] at hnew
    rcases Bool.or_eq_true_iff.mp hnew with hold | hpull
    · exact earlier hold
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    let pull := recordedMoves[i.val].pull
    let t := recordedTurn i
    let a := phaseTwoTurn t (recordedTurn_mem i)
    have hstep : step (recordedInverse i) q = PairedPhaseTwo.coords (a⁻¹ * g) :=
      step_correct a⁻¹ g
    have hcorner : q.1 = r.corner := hc
    have hsource : (PairedPhaseTwo.coords (a⁻¹ * g)).1 = pull.corner r.corner := by
      rw [← hstep, ← (recordedPulls_valid i).corner, hcorner]
    rw [RowPull.moveLane_testBit (recordedPulls_valid i), hstep] at hpull
    have h := cosetHit_prepass (sound _ (a⁻¹ * g) hsource hpull) (recordedTurn_mem i)
    change CosetHit 1 (radius + 1) (a * (a⁻¹ * g)).val at h
    rwa [mul_inv_cancel_left] at h

/-- Save each predecessor corner so the lane checks can reuse its rank. -/
structure IndexedRow where
  corner : Fin 40320
  bits : Nat
  predecessors : List (Fin 10 × Fin 40320)

def IndexedRow.asRow (r : IndexedRow) : RecordedRow :=
  ⟨r.corner, r.bits, r.predecessors.map Prod.fst⟩

def IndexedRow.checkPredecessors (r : IndexedRow) : Bool :=
  r.predecessors.all fun (t, c) => recordedMoves[t.val].pull.corner r.corner == c

def IndexedRow.sources (r : IndexedRow) (prior : Fin 40320 → Nat) : List (RowPull × Nat) :=
  r.predecessors.map fun (t,c) => (recordedMoves[t.val].pull, prior c)

def IndexedRow.check (r : IndexedRow) (prior : Fin 40320 → Nat) : Bool :=
  r.checkPredecessors && checkRowLanes r.bits (prior r.corner) (r.sources prior)

private theorem IndexedRow.sources_eq {r : IndexedRow} (prior : Fin 40320 → Nat)
    (valid : r.checkPredecessors = true) : r.asRow.sources prior = r.sources prior := by
  unfold RecordedRow.sources IndexedRow.asRow IndexedRow.sources
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨t, c⟩ hm
  exact Prod.ext rfl (congrArg prior (beq_iff_eq.mp (List.all_eq_true.mp valid (t,c) hm)))

theorem IndexedRow.sound {r : IndexedRow} {prior : Fin 40320 → Nat} {radius : Nat}
    (sound : ∀ c, RowSound radius c (prior c)) (checked : r.check prior = true) :
    RowSound (radius + 1) r.corner r.bits := by
  obtain ⟨valid, rows⟩ := Bool.and_eq_true_iff.mp checked
  apply RecordedRow.soundLanes (r := r.asRow) sound
  unfold RecordedRow.checkLanes
  rw [r.sources_eq prior valid]
  exact rows

theorem checkedIndexedBatch_sound {radius : Nat} {prior : Fin 40320 → Nat}
    {rows : List IndexedRow}
    (sound : ∀ c, RowSound radius c (prior c))
    (checked : rows.all (fun r => r.check prior) = true) (c : Fin 40320) :
    RowSound (radius + 1) c (savedLayer (rows.map IndexedRow.asRow) c) := by
  apply savedLayer_sound _ c
  intro r hr
  obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
  exact IndexedRow.sound sound (List.all_eq_true.mp checked row hm)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
