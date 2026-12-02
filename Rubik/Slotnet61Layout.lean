module

public import Rubik.Slotnet61Idle
public import Rubik.Slotnet61Widths
public import Rubik.OneTurnStageSubstrips
public import Rubik.OneTurnSchedule
public import Rubik.RowChunks
import Mathlib.Tactic

/-! Replace every ordinary stage by a walk over its own sub-strip width. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def schedule : OneTurnSchedule where
  stages := physicalStages
  checked := physicalStages_checked
  idle := physical_reference_idle
  cancelReference := physical_columns_cancel
  cancelOver := fun _ => physical_columns_cancel_over

def stageAt (i : Fin 61) : OneTurnStage :=
  physicalStages.get (i.cast physicalStages_length.symm)

theorem stageAt_mem (i : Fin 61) : stageAt i ∈ physicalStages :=
  List.get_mem _ _

theorem exists_stageAt (t : OneTurnStage) (ht : t ∈ physicalStages) :
    ∃ i, stageAt i = t := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
  exact ⟨i.cast physicalStages_length, hi⟩

/-- The position of a stage in the physical table. -/
noncomputable def stageNumber (t : OneTurnStage) : Fin 61 := by
  classical
  exact if ht : t ∈ physicalStages then Classical.choose (exists_stageAt t ht) else 0

theorem stageAt_stageNumber (t : OneTurnStage) (ht : t ∈ physicalStages) :
    stageAt (stageNumber t) = t := by
  classical
  unfold stageNumber
  rw [dite_eq_left ht]
  exact Classical.choose_spec (exists_stageAt t ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem physicalStages_nodup : physicalStages.Nodup := by
  apply List.Nodup.of_map (f := fun t : OneTurnStage =>
    (t.cyclesOff, t.cyclesOn, t.baseline.length, t.switch.length))
  decide +kernel

theorem stageNumber_stageAt (i : Fin 61) : stageNumber (stageAt i) = i := by
  have h := physicalStages_nodup.get_inj_iff.mp
    (stageAt_stageNumber (stageAt i) (stageAt_mem i))
  exact Fin.ext (congrArg Fin.val h)

theorem substripWidth_pos (stage : Fin 61) {u : ℕ} (hu : 0 < u) :
    0 < substripWidth stage u := by
  exact (Nat.mul_pos (by decide : 0 < 176) hu).trans_le (substripWidth_bounds stage u).1

/-- Compile this stage with a width and weight limit chosen from its index. -/
noncomputable def compileStage {m : ℕ} (i : Fin 61) (unit : ℕ)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    List (Move m) :=
  (stageAt i).substripWord cols choice
    (fun block => OneTurnStage.sparsePatterns block cols (substripLimit i unit) choice)
    (RowChunks.chunks (substripWidth i unit) rows)

theorem compileStage_action {m : ℕ} (hm : 2 ≤ m) (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (compileStage i u rows cols choice) =
      eval permutation ((stageAt i).stripWord rows cols choice) := by
  unfold compileStage
  apply OneTurnStage.substripWord_action hm _ (physicalStages_checked _ (stageAt_mem i))
    (physical_column_form _ (stageAt_mem i)) (physical_reference_idle _ (stageAt_mem i))
    rows cols hr hc hr0 hc0 hdis
  · exact RowChunks.chunks_flatten _ (substripWidth_pos i hu) rows
  · intro block hb
    exact (RowChunks.mem_chunks _ _ _ hb).1.nodup hr
  · intro block _ col hcol
    exact OneTurnStage.sparsePatterns_complete block cols _ choice col hcol

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch0_word_limits :
    physicalBatch0.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch1_word_limits :
    physicalBatch1.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch2_word_limits :
    physicalBatch2.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch3_word_limits :
    physicalBatch3.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch4_word_limits :
    physicalBatch4.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch5_word_limits :
    physicalBatch5.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch6_word_limits :
    physicalBatch6.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem batch7_word_limits :
    physicalBatch7.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  decide +kernel

private theorem physical_word_limits :
    physicalStages.all (fun t => decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)) = true := by
  simp only [physicalStages, List.all_append, batch0_word_limits, batch1_word_limits,
    batch2_word_limits, batch3_word_limits, batch4_word_limits, batch5_word_limits,
    batch6_word_limits, batch7_word_limits, Bool.and_self]

theorem stageWord_limits (i : Fin 61) : (stageAt i).baseline.length ≤ 64 ∧ (stageAt i).switch.length ≤ 52 :=
  of_decide_eq_true (List.all_eq_true.mp physical_word_limits _ (stageAt_mem i))

def overweightCost {m : ℕ} (i : Fin 61) (unit : ℕ) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (blocks : List (List (Fin (m + 1)))) : ℕ :=
  (blocks.map fun rows =>
    rows.length * (OneTurnStage.heavyColumns rows cols (substripLimit i unit) choice).length).sum

theorem stage_length_of_pattern_count_of {m : ℕ} (t : OneTurnStage)
    (hlim : t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)
    (cols : List (Fin (m + 1))) (blocks : List (List (Fin (m + 1))))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (Z : ℕ) (heavy : List (Fin (m + 1)) → ℕ)
    (hpatterns : ∀ block ∈ blocks, (patterns block).length ≤ Z + heavy block) :
    (t.substripWord cols choice patterns blocks).length ≤
      (blocks.length + OneTurnStage.padding blocks.length) * cols.length +
        404 * (blocks.flatten.length + blocks.length) +
        208 * (blocks.flatten.length * Z +
          (blocks.map fun b => b.length * heavy b).sum) := by
  have hblock (b : List (Fin (m + 1))) (hb : b ∈ blocks) (index : ℕ) :
      ((SlotnetColumnFrame.framedStage t index).sparseStripWord b cols (patterns b) choice).length ≤
        cols.length + 404 * (b.length + 1) +
          208 * (b.length * Z + b.length * heavy b) := by
    have hB := SlotnetColumnFrame.framedStage_baseline_length t index
    have hbase : (SlotnetColumnFrame.framedStage t index).baseline.length ≤ 202 := by omega
    have hwalk := OneTurnStage.sparseStripWord_length_le
      (SlotnetColumnFrame.framedStage t index) b cols (patterns b) choice
      202 52 hbase hlim.2
    calc
      _ ≤ cols.length + 2 * (202 * (b.length + 1)) +
          (Z + heavy b) * (2 * (b.length * (52 * 2))) := by
        apply hwalk.trans
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpatterns b hb)) _
      _ = _ := by ring
  have hfold (bs : List (List (Fin (m + 1)))) (hs : ∀ b ∈ bs, b ∈ blocks) (j : ℕ) :
      (OneTurnStage.framedBlocks t cols choice patterns j bs).length ≤
        bs.length * cols.length + 404 * (bs.flatten.length + bs.length) +
          208 * (bs.flatten.length * Z + (bs.map fun b => b.length * heavy b).sum) := by
    induction bs generalizing j with
    | nil => simp [OneTurnStage.framedBlocks]
    | cons b rest ih =>
      have ha := hblock b (hs b List.mem_cons_self) j
      have hb := ih (fun r hr' => hs r (List.mem_cons_of_mem _ hr')) (j + 1)
      simp only [OneTurnStage.framedBlocks, List.length_append]
      apply (Nat.add_le_add ha hb).trans_eq
      simp only [List.length_cons, List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
      ring
  have hw := hfold blocks (fun _ h => h) 0
  simp only [List.length_flatten] at hw
  simp only [OneTurnStage.substripWord, List.length_append, List.length_flatten,
    List.map_replicate, List.sum_replicate, List.length_map, nsmul_eq_mul, Nat.cast_id]
  refine (Nat.add_le_add_right hw _).trans_eq ?_
  ring

theorem stage_length_of_pattern_count {m : ℕ} (i : Fin 61)
    (cols : List (Fin (m + 1))) (blocks : List (List (Fin (m + 1))))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (Z : ℕ) (heavy : List (Fin (m + 1)) → ℕ)
    (hpatterns : ∀ block ∈ blocks, (patterns block).length ≤ Z + heavy block) :
    ((stageAt i).substripWord cols choice patterns blocks).length ≤
      (blocks.length + OneTurnStage.padding blocks.length) * cols.length +
        404 * (blocks.flatten.length + blocks.length) +
        208 * (blocks.flatten.length * Z +
          (blocks.map fun b => b.length * heavy b).sum) :=
  stage_length_of_pattern_count_of _ (stageWord_limits i) cols blocks choice patterns Z heavy hpatterns

theorem compileStage_length_le {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    let blocks := RowChunks.chunks (substripWidth i u) rows
    (compileStage i u rows cols choice).length ≤
      (blocks.length + OneTurnStage.padding blocks.length) * cols.length +
        404 * (rows.length + blocks.length) +
        208 * (rows.length * 2 ^ (176 * u) + overweightCost i u cols choice blocks) := by
  let blocks := RowChunks.chunks (substripWidth i u) rows
  let K := substripLimit i u
  have h := stage_length_of_pattern_count i cols blocks choice
    (fun block => OneTurnStage.sparsePatterns block cols K choice)
    (2 ^ (176 * u)) (fun b => (OneTurnStage.heavyColumns b cols K choice).length) (by
      intro b hb
      have hblock := RowChunks.mem_chunks _ _ _ hb
      rw [OneTurnStage.sparsePatterns_length b cols (hblock.1.nodup hr)]
      exact Nat.add_le_add_right (block_patterns_le i u b.length hblock.2) _)
  rw [show blocks.flatten = rows from RowChunks.chunks_flatten _ (substripWidth_pos i hu) rows] at h
  exact h

/-- All stages for this strip, in the physical table order. -/
noncomputable def compileStrip {m : ℕ} (unit : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  physicalStages.flatMap fun t => compileStage (stageNumber t) unit rows cols (choice t)

theorem compileStrip_action {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (compileStrip u rows cols choice) =
      eval permutation (schedule.runStrip rows cols choice) := by
  change eval permutation (physicalStages.flatMap _) = eval permutation (physicalStages.flatMap _)
  apply OneTurnSchedule.eval_flatMap_congr
  intro t ht
  rw [compileStage_action hm _ hu rows cols hr hc hr0 hc0 hdis, stageAt_stageNumber t ht]

end Rubik.Cube.Slotnet61
