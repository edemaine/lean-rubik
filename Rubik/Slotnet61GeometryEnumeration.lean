module

public import Rubik.Slotnet61GridJobs
public import Rubik.Slotnet61DepthIncidence
import Mathlib.Tactic

/-! Arithmetic scans for the size-dependent solver geometry. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GeometryEnumeration

open IntegerScores Slotnet59

/-- The representation used by the scan contains no row or column lists. -/
structure Block (m : ℕ) where
  strip : ℕ
  stage : Fin 61
  interval : SubstripInterval m

def nonemptyBlocks {m d : ℕ} (hd : d ≤ m) (W u k : ℕ) (i : Fin 61) : List (Block m) :=
  ((stripBlocks hd W (substripWidth i u) k).filter fun b => decide (0 < b.height)).map
    fun b => ⟨k, i, b⟩

def blocks {m d : ℕ} (hd : d ≤ m) (u W : ℕ) : List (Block m) :=
  (List.range (m / W + 1)).flatMap fun k => sparseStages.flatMap (nonemptyBlocks hd W u k)

theorem block_height_pos {m d : ℕ} {hd : d ≤ m} {u W : ℕ} {b : Block m}
    (hb : b ∈ blocks hd u W) : 0 < b.interval.height := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.mem_filter.mp hr).2

def Block.toEntry {m : ℕ} (b : Block m) (c : Fin m) : Entry m :=
  ⟨b.stage, Finset.univ.map (rowInterval b.interval.fit), c⟩

/-- At a row incidence scan the columns once. At a column incidence the
single column is available directly from the current depth. -/
def Block.columnsAt {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : List (Fin m) :=
  if b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height then
    BlockRecords.outside m d W b.strip
  else if j.val < d ∧ j.val / W ≠ b.strip then [j] else []

def Block.atDepth {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : List (Entry m) :=
  (b.columnsAt d W j).map b.toEntry

def depthEntries {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) : List (Entry m) :=
  (blocks hd u W).flatMap (Block.atDepth d W j)

def Block.toSelectionBlock {m : ℕ} (d W : ℕ) (b : Block m) : SelectionBlock m :=
  ⟨b.stage, Finset.univ.map (rowInterval b.interval.fit), BlockRecords.outside m d W b.strip⟩

private theorem interval_set {m first height : ℕ} (hs : first + height ≤ m) :
    (innerDepths (intervalRows hs)).toFinset = Finset.univ.map (rowInterval hs) := by
  rw [intervalRows_eq]
  ext r
  exact List.mem_toFinset.trans ((mem_innerDepths (depthList_nonzero _)).trans (mem_depthList _ _))

private theorem interval_nonempty {m : ℕ} (b : SubstripInterval m) :
    (!b.rows.isEmpty) = decide (0 < b.height) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
  rw [← List.length_pos_iff, SubstripInterval.rows, intervalRows_length]

theorem blocks_eq {m d : ℕ} (hd : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W) :
    (blocks hd u W).map (Block.toSelectionBlock d W) = gridSelection u W (activeDepths m d) := by
  simp only [blocks, gridSelection, partitionStrips, chunkSelection, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  apply List.flatMap_congr
  intro i _
  rw [← stripBlocks_rows hd hW]
  simp only [nonemptyBlocks, List.map_map, List.filter_map, Function.comp_def, interval_nonempty]
  apply List.map_congr_left
  intro b _
  have hcol : innerDepths (depthList (activeDepths m d \ stripRowsWithin (activeDepths m d) W k)) =
      BlockRecords.outside m d W k := by
    apply List.map_injective_iff.mpr (Fin.succ_injective m)
    rw [map_succ_innerDepths _ (depthList_nonzero _)]
    exact outside_depths m d W k
  simp only [Block.toSelectionBlock, hcol, SubstripInterval.rows, interval_set]

private theorem Block.atDepth_eq {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) :
    b.atDepth d W j = scanBlock b.stage (innerDepths b.interval.rows).toFinset
      (BlockRecords.outside m d W b.strip) j (decide (j.val < d ∧ j.val / W ≠ b.strip)) := by
  have hrow : j ∈ (innerDepths b.interval.rows).toFinset ↔
      b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height := by
    have hn : 0 ∉ b.interval.rows := by
      rw [SubstripInterval.rows, intervalRows_eq]
      exact depthList_nonzero _
    exact List.mem_toFinset.trans ((mem_innerDepths hn).trans (b.interval.mem_rows j))
  unfold Block.atDepth Block.columnsAt scanBlock
  simp only [hrow]
  simp only [decide_eq_true_eq, SubstripInterval.rows, interval_set]
  split
  · rfl
  · split <;> rfl

/-- The arithmetic scan returns the incidences in the exact order consumed by
the trial descriptors. -/
theorem depthEntries_eq {m d : ℕ} (hd : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W) (j : Fin m) :
    depthEntries hd u W j = adjacent (gridSelection u W (activeDepths m d)) j := by
  rw [← scanDepth_eq d u W j]
  simp only [depthEntries, blocks, scanDepth, List.flatMap_assoc]
  apply List.flatMap_congr
  intro k _
  apply List.flatMap_congr
  intro i _
  rw [← stripBlocks_rows hd hW]
  simp only [nonemptyBlocks, List.flatMap_map, List.filter_map, Function.comp_def]
  simp only [interval_nonempty]
  apply List.flatMap_congr
  intro b _
  exact Block.atDepth_eq d W j ⟨k, i, b⟩

/-- Charge one interval test for every block and one column test per
possible column only when the depth belongs to the interval. -/
def depthChecks {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) : ℕ :=
  ((blocks hd u W).map fun b => if
    b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height
    then 1 + m else 1).sum

theorem depthChecks_le {m d : ℕ} (hd : d ≤ m) {u W : ℕ} (hu : 0 < u) (hW : 0 < W) :
    ∑ j : Fin m, depthChecks hd u W j ≤ 6 * m ^ 2 := by
  have he (j : Fin m) : depthChecks hd u W j =
      depthVisits (gridSelection u W (activeDepths m d)) j := by
    rw [← blocks_eq hd u hW]
    simp only [depthChecks, depthVisits, List.length_map, List.map_map, Function.comp_def]
    have hb (b : Block m) : (j ∈ (b.toSelectionBlock d W).rows) ↔
        b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height := by
      rw [show (b.toSelectionBlock d W).rows = (innerDepths b.interval.rows).toFinset by
        exact (interval_set b.interval.fit).symm]
      have hn : 0 ∉ b.interval.rows := by
        rw [SubstripInterval.rows, intervalRows_eq]
        exact depthList_nonzero _
      exact List.mem_toFinset.trans ((mem_innerDepths hn).trans (b.interval.mem_rows j))
    rw [show ((blocks hd u W).map fun b =>
        if b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height then 1 + m else 1) =
        (blocks hd u W).map (fun b => 1 + m * (if j ∈ (b.toSelectionBlock d W).rows then 1 else 0)) by
          apply List.map_congr_left
          intro b _
          simp only [hb]
          split <;> simp]
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp
  simp only [he]
  exact gridDepthVisits_le hu _

theorem blocks_length_le {m d : ℕ} (hd : d ≤ m) {u W : ℕ} (hu : 0 < u) (hW : 0 < W) :
    (blocks hd u W).length ≤ 3 * m := by
  let bs := gridSelection u W (activeDepths m d)
  have he : (blocks hd u W).length = bs.length := by
    change _ = (gridSelection u W (activeDepths m d)).length
    rw [← blocks_eq hd u hW, List.length_map]
  rw [he]
  have hb : bs.length ≤ (bs.map fun b => b.rows.card).sum := by
    have hl : bs.length = (bs.map fun _ => (1 : ℕ)).sum := by simp
    nth_rw 1 [hl]
    exact List.sum_le_sum (fun b hb => Finset.card_pos.mpr (gridSelection_valid _ hb).1.1)
  have hr := (Finset.card_le_univ (activeDepths m d)).trans_eq (Fintype.card_fin m)
  exact hb.trans (by rw [gridSelection_rows hu]; exact Nat.mul_le_mul_left _ hr)

private theorem stageJobs_length_le {m d : ℕ} (hd : d ≤ m) (u W k : ℕ) (i : Fin 61) :
    (GridJobs.stageJobs hd u W k i).length ≤ (stripBlocks hd W (substripWidth i u) k).length + 3 := by
  simp only [GridJobs.stageJobs, List.length_append, List.length_map, List.length_zipIdx,
    List.length_replicate]
  have h := OneTurnStage.padding_lt (stripBlocks hd W (substripWidth i u) k).length
  omega

/-- A strip contributes at most three padding descriptors per stage. The
non-padding descriptors partition the active rows, allowing one empty
descriptor at the end of each strip and stage. -/
theorem gridJobs_length_le {m d : ℕ} (hd : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W) :
    (GridJobs.jobs hd u W).length ≤ 305 * (m + 1) := by
  unfold GridJobs.jobs
  simp only [List.length_flatMap]
  calc
    _ ≤ ((List.range (m / W + 1)).map fun k => ((List.finRange 61).map fun i =>
        (stripBlocks hd W (substripWidth i u) k).length + 3).sum).sum := by
      apply List.sum_le_sum
      intro k _
      exact List.sum_le_sum fun i _ => stageJobs_length_le hd u W k i
    _ = ((List.finRange 61).map fun i => ((List.range (m / W + 1)).map fun k =>
        (stripBlocks hd W (substripWidth i u) k).length + 3).sum).sum := by
      simp only [← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ (List.nodup_finRange 61)]
      rw [Finset.sum_comm]
    _ ≤ ((List.finRange 61).map fun _ => 5 * (m + 1)).sum := by
      apply List.sum_le_sum
      intro i _
      rw [List.sum_map_add]
      have ha := stripBlocks_total hd hW (substripWidth i u)
      have hb : ((List.range (m / W + 1)).map fun _ => (3 : ℕ)).sum = 3 * (m / W + 1) := by
        simp [Nat.mul_comm]
      rw [hb]
      have hc := Nat.div_le_self m W
      omega
    _ = _ := by
      change ((List.finRange 61).map (Function.const _ (5 * (m + 1)))).sum = _
      simp only [List.map_const, List.sum_replicate, List.length_finRange, nsmul_eq_mul]
      ring

/-- Count the geometry scans before expanding each event over the fixed
letter alphabet. The two incidence scans count and then write the trial
descriptors. The separate block-and-column scan initializes the cache. The
grid scan allows one step per row of a block even if its mask is computed by
repeated doubling. The final square scan visits possible repair pairs. -/
def checks {m d : ℕ} (hd : d ≤ m) (u W : ℕ) : ℕ :=
  61 * (m / W + 1) + 2 * (∑ j : Fin m, depthChecks hd u W j) +
    (blocks hd u W).length * m + (GridJobs.jobs hd u W).length * (m + 1) + m ^ 2

theorem checks_le {m d : ℕ} (hd : d ≤ m) {u W : ℕ} (hu : 0 < u) (hW : 0 < W) :
    checks hd u W ≤ 382 * (m + 1) ^ 2 := by
  have hsq : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hg : (GridJobs.jobs hd u W).length * (m + 1) ≤ 305 * (m + 1) ^ 2 := by
    calc
      _ ≤ (305 * (m + 1)) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (gridJobs_length_le hd u hW)
      _ = _ := by ring
  have hb : (blocks hd u W).length * m ≤ 3 * m ^ 2 := by
    calc
      _ ≤ (3 * m) * m := Nat.mul_le_mul_right m (blocks_length_le hd hu hW)
      _ = _ := by ring
  have hs : m / W + 1 ≤ (m + 1) ^ 2 :=
    (Nat.succ_le_succ (Nat.div_le_self ..)).trans (by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hc := depthChecks_le hd hu hW
  unfold checks
  omega

end Rubik.Cube.Slotnet61.GeometryEnumeration
