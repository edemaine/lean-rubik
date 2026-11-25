module

public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

/-! Sparse rows can skip the edge route on empty middle-edge lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

/-- Swap the marked pairs on one lane with a single masked difference. -/
def applyLaneStage (stage : BitRouteStage) (bits : Nat) : Nat :=
  let change := (bits ^^^ (bits >>> stage.distance)) &&& stage.lower
  bits ^^^ change ^^^ (change <<< stage.distance)

def applyLaneRoute (stages : List BitRouteStage) (bits : Nat) : Nat :=
  stages.foldl (fun data stage => applyLaneStage stage data) bits

private theorem shiftedDifference (bits lower distance : Nat) :
    (((bits ^^^ (bits >>> distance)) &&& lower) <<< distance) =
      (((bits <<< distance) ^^^ bits) &&& (lower <<< distance)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : distance ≤ j
  · simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_shiftRight, decide_eq_true h, Bool.true_and, Nat.add_sub_of_le h]
  · simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      decide_eq_false h, Bool.false_and, Bool.and_false]

private theorem spreadRows_single {width mask : Nat} (hw : 0 < width) (h : mask < 2 ^ width) :
    spreadRows width 1 mask = mask := by
  have hm : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  simp only [spreadRows, pow_one, Nat.mod_eq_of_lt h, Nat.div_self hm, Nat.mul_one]

private theorem applyLaneStage_eq {width : Nat} (hw : 0 < width) (stage : BitRouteStage) (bits : Nat)
    (bound : stage.lower <<< stage.distance < 2 ^ width) :
    applyLaneStage stage bits = applyRowsStage width 1 stage bits := by
  unfold applyLaneStage applyRowsStage
  rw [spreadRows_single hw (Nat.le_shiftLeft.trans_lt bound), spreadRows_single hw bound]
  dsimp only
  rw [shiftedDifference]

private theorem applyLaneRoute_eq {width : Nat} (hw : 0 < width) (stages : List BitRouteStage) (bits : Nat)
    (bounds : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ width) :
    applyLaneRoute stages bits = applyRowsRoute width 1 stages bits := by
  induction stages generalizing bits with
  | nil => rfl
  | cons s ss ih =>
    change applyLaneRoute ss (applyLaneStage s bits) =
      applyRowsRoute width 1 ss (applyRowsStage width 1 s bits)
    rw [applyLaneStage_eq hw s bits (bounds s List.mem_cons_self)]
    exact ih _ (fun t ht => bounds t (List.mem_cons_of_mem _ ht))

def RowPull.moveLane (pull : RowPull) (bits : Nat) (m : Fin 24) : Nat :=
  let lane := laneAt bits (pull.middle m)
  if lane = 0 then 0 else (applyLaneRoute pull.edge lane) % 2 ^ 20160

def RowPull.applyByLane (pull : RowPull) (bits : Nat) : Nat :=
  packRows 20160 ((List.finRange 24).map (pull.moveLane bits))

private theorem laneAt_test (bits j : Nat) (m : Fin 24) (hj : j < 20160) :
    (laneAt bits m).testBit j = bits.testBit (20160 * m.val + j) := by
  simp only [laneAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true hj, Bool.true_and]

theorem RowPull.applyByLane_eq {pull : RowPull} {a : preservedPhase} (h : pull.Valid a)
    (bits : Nat) : pull.applyByLane bits = pull.apply bits := by
  unfold RowPull.applyByLane RowPull.apply
  congr 1
  apply List.map_congr_left
  intro m _
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 20160
  · let e : Fin 20160 := ⟨j, hj⟩
    have hr : routeIndex pull.edge j < 20160 := by
      have he := h.edge (0, e, m)
      rw [show j = e.val from rfl, he]
      exact (step a (0, e, m)).2.1.isLt
    rw [laneAt_test _ _ _ hj, applyRowsRoute_testBit 20160 24 _ h.stages h.bounds
      _ _ _ (pull.middle m).isLt hj, ← laneAt_test _ _ _ hr]
    unfold RowPull.moveLane
    dsimp only
    split
    · rename_i he
      simp only [he, Nat.zero_testBit]
    · rw [applyLaneRoute_eq (by decide : 0 < 20160) _ _ h.bounds, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      have hbit := applyRowsRoute_testBit 20160 1 pull.edge h.stages h.bounds
        (laneAt bits (pull.middle m)) 0 j (by decide) hj
      simpa only [Nat.mul_zero, Nat.zero_add] using hbit
  · unfold RowPull.moveLane laneAt
    dsimp only
    split <;> simp only [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and, Nat.zero_testBit]

def gatherByLane (prior : Nat) (sources : List (RowPull × Nat)) : Nat :=
  sources.foldl (fun bits (pull, row) => bits ||| pull.applyByLane row) prior

private theorem gatherByLane_eq (prior : Nat) (sources : List (RowPull × Nat))
    (valid : ∀ p ∈ sources, ∃ a, p.1.Valid a) :
    gatherByLane prior sources = gather prior sources := by
  induction sources generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := valid p List.mem_cons_self
    simp only [gatherByLane, gather, List.foldl_cons, RowPull.applyByLane_eq ha]
    exact ih _ (fun q hq => valid q (List.mem_cons_of_mem _ hq))

def RecordedRow.checkByLane (r : RecordedRow) (prior : Fin 40320 → Nat) : Bool :=
  (r.bits &&& gatherByLane (prior r.corner) (r.sources prior)) == r.bits

theorem checkedBatchByLane_sound {radius : Nat} {prior : Fin 40320 → Nat} {rows : List RecordedRow}
    (sound : ∀ c, RowSound radius c (prior c))
    (checked : rows.all (fun r => r.checkByLane prior) = true) (c : Fin 40320) :
    RowSound (radius + 1) c (savedLayer rows c) := by
  apply savedLayer_sound _ c
  intro r hr
  have h := List.all_eq_true.mp checked r hr
  have hv : ∀ p ∈ r.sources prior, ∃ a, p.1.Valid a := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨recordedInverse i, recordedPulls_valid i⟩
  unfold RecordedRow.checkByLane at h
  rw [gatherByLane_eq _ _ hv] at h
  exact RecordedRow.sound sound h

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
