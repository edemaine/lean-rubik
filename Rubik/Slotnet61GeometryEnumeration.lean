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

/-- Selector setup can read the grid schedule it just produced. Only
nonempty blocks of the eight sparse stages contribute incidences. -/
def selectorBlock {m : ℕ} (j : GridJobs.Job m) : Option (Block m) :=
  match j.task with
  | .pad => none
  | .block b _ =>
    if j.stage ∈ sparseStages ∧ 0 < b.height then some ⟨j.strip, j.stage, b⟩ else none

theorem blocks_eq_gridJobs {m d : ℕ} (hd : d ≤ m) (u W : ℕ) :
    (GridJobs.jobs hd u W).filterMap selectorBlock = blocks hd u W := by
  simp only [GridJobs.jobs, blocks, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro k _
  have part (i : Fin 61) : (GridJobs.stageJobs hd u W k i).filterMap selectorBlock =
      if i ∈ sparseStages then nonemptyBlocks hd W u k i else [] := by
    unfold GridJobs.stageJobs
    simp only [List.filterMap_append, List.filterMap_map, Function.comp_def]
    have hp (n : ℕ) : (List.replicate n (⟨k, i, .pad⟩ : GridJobs.Job m)).filterMap selectorBlock = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, List.filterMap_cons, selectorBlock, ih]
    rw [hp, List.append_nil]
    by_cases h : i ∈ sparseStages
    · rw [ite_eq_left h]
      simp only [selectorBlock, h, true_and, nonemptyBlocks]
      let xs := stripBlocks hd W (substripWidth i u) k
      change xs.zipIdx.filterMap (fun b => if 0 < b.1.height then some (⟨k, i, b.1⟩ : Block m) else none) =
        (xs.filter (fun b => decide (0 < b.height))).map fun b => (⟨k, i, b⟩ : Block m)
      rw [show (fun b : SubstripInterval m × ℕ =>
        if 0 < b.1.height then some (⟨k, i, b.1⟩ : Block m) else none) =
        (fun b : SubstripInterval m => if 0 < b.height then some (⟨k, i, b⟩ : Block m) else none) ∘ Prod.fst
        from rfl, ← List.filterMap_map, List.zipIdx_map_fst]
      induction xs with
      | nil => rfl
      | cons a as ih =>
        by_cases h₀ : 0 < a.height <;> simp [h₀, ih]
    · simp only [selectorBlock, h, false_and, ite_false]
      exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simp only [part]
  have hs : ((List.finRange 61).filter fun i => decide (i ∈ sparseStages)) = sparseStages := by decide
  conv_rhs => rw [← hs]
  generalize List.finRange 61 = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i ∈ sparseStages <;> simp [h, ih]

def Block.toEntry {m : ℕ} (b : Block m) (c : Fin m) : Entry m :=
  ⟨b.stage, Finset.univ.map (rowInterval b.interval.fit), c⟩

/-- At a row incidence scan the columns once. At a column incidence the
single column is available directly from the current depth. -/
def Block.columnsAt {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : List (Fin m) :=
  if b.interval.first ≤ j.val ∧ j.val < b.interval.first + b.interval.height then
    BlockRecords.outside m d W b.strip
  else if j.val < d ∧ j.val / W ≠ b.strip then [j] else []

/-- The outside columns are a prefix followed by a suffix. Map an ordinal
in their concatenation directly to its column. -/
def outsideColumn (d W k j : ℕ) : ℕ :=
  if j < stripStart d W k then j else j + stripHeight d W k

theorem outsideColumn_lt {d W k j : ℕ} (hj : j < d - stripHeight d W k) :
    outsideColumn d W k j < d := by
  unfold outsideColumn
  split <;> omega

def outsideColumns {m d : ℕ} (hd : d ≤ m) (W k : ℕ) : List (Fin m) :=
  List.ofFn fun j : Fin (d - stripHeight d W k) => ⟨outsideColumn d W k j.val,
    (outsideColumn_lt j.isLt).trans_le hd⟩

theorem outsideColumns_eq {m d : ℕ} (hd : d ≤ m) {W : ℕ} (hW : 0 < W) (k : ℕ) :
    outsideColumns hd W k = BlockRecords.outside m d W k := by
  let lo := stripStart d W k
  let hi := stripEnd d W k
  let h := stripHeight d W k
  have hs : lo + h = hi := Nat.add_sub_of_le (stripStart_le_end ..)
  have hhi : hi ≤ d := min_le_left ..
  have hlo : lo ≤ hi := stripStart_le_end ..
  have hrel (r : ℕ) : r < d → (r / W ≠ k ↔ r < lo ∨ hi ≤ r) := by
    intro hr
    have h₁ := Nat.le_div_iff_mul_le (k := W) hW (x := k) (y := r)
    have h₂ := Nat.div_lt_iff_lt_mul (k := W) hW (x := r) (y := k + 1)
    change r / W ≠ k ↔ r < min d (k * W) ∨ min d ((k + 1) * W) ≤ r
    omega
  have hm (r : Fin m) : r ∈ outsideColumns hd W k ↔ r ∈ BlockRecords.outside m d W k := by
    simp only [outsideColumns, List.mem_ofFn, BlockRecords.outside, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha⟩
      have he := congrArg Fin.val ha
      change outsideColumn d W k a.val = r.val at he
      have hr := he ▸ outsideColumn_lt a.isLt
      refine ⟨hr, (hrel r.val hr).mpr ?_⟩
      unfold outsideColumn at he
      change (if a.val < lo then a.val else a.val + h) = r.val at he
      split at he <;> omega
    · rintro ⟨hr, hne⟩
      rcases (hrel r.val hr).mp hne with hleft | hright
      · refine ⟨⟨r.val, by change r.val < d - h; omega⟩, Fin.ext ?_⟩
        exact ite_eq_left hleft
      · have hp : r.val - h < d - h := by omega
        refine ⟨⟨r.val - h, hp⟩, Fin.ext ?_⟩
        change (if r.val - h < lo then r.val - h else r.val - h + h) = r.val
        rw [ite_eq_right (by omega)]
        omega
  have hmono : StrictMono (fun i : Fin (d - h) => outsideColumn d W k i.val) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change (if i.val < lo then i.val else i.val + h) < (if j.val < lo then j.val else j.val + h)
    split <;> split <;> omega
  have hsort : (outsideColumns hd W k).Pairwise (· < ·) := by
    rw [outsideColumns, List.ofFn_eq_map]
    exact (List.pairwise_lt_finRange _).map _ (fun _ _ hh => hmono hh)
  have hsort' : (BlockRecords.outside m d W k).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hp := (List.perm_ext_iff_of_nodup (hsort.imp (fun h => h.ne))
    (hsort'.imp (fun h => h.ne))).mpr hm
  exact hp.eq_of_pairwise' (hsort.imp (fun h => h.le)) (hsort'.imp (fun h => h.le))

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
    ∑ j : Fin m, depthChecks hd u W j ≤ 22 * m ^ 2 := by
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
    (blocks hd u W).length ≤ 11 * m := by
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
    checks hd u W ≤ 422 * (m + 1) ^ 2 := by
  have hsq : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hg : (GridJobs.jobs hd u W).length * (m + 1) ≤ 305 * (m + 1) ^ 2 := by
    calc
      _ ≤ (305 * (m + 1)) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (gridJobs_length_le hd u hW)
      _ = _ := by ring
  have hb : (blocks hd u W).length * m ≤ 11 * m ^ 2 := by
    calc
      _ ≤ (11 * m) * m := Nat.mul_le_mul_right m (blocks_length_le hd hu hW)
      _ = _ := by ring
  have hs : m / W + 1 ≤ (m + 1) ^ 2 :=
    (Nat.succ_le_succ (Nat.div_le_self ..)).trans (by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hc := depthChecks_le hd hu hW
  unfold checks
  omega

def nonemptyBlocksFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W k : ℕ) (i : Fin 61) : List (Block m) :=
  ((stripBlocks hd W (width i) k).filter fun b => decide (0 < b.height)).map
    fun b => ⟨k, i, b⟩

def blocksFor (stages : List (Fin 61)) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) : List (Block m) :=
  (List.range (m / W + 1)).flatMap fun k => stages.flatMap (nonemptyBlocksFor hd width W k)

theorem block_height_posFor (stages : List (Fin 61)) {m d : ℕ} {hd : d ≤ m} {width : Fin 61 → ℕ} {W : ℕ} {b : Block m}
    (hb : b ∈ blocksFor stages hd width W) : 0 < b.interval.height := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.mem_filter.mp hr).2

/-- Selector setup can read the grid schedule it just produced. Only
nonempty blocksFor of the eight sparse stages contribute incidences. -/
def selectorBlockFor (stages : List (Fin 61)) {m : ℕ} (j : GridJobs.Job m) : Option (Block m) :=
  match j.task with
  | .pad => none
  | .block b _ =>
    if j.stage ∈ stages ∧ 0 < b.height then some ⟨j.strip, j.stage, b⟩ else none

theorem blocks_eq_gridJobsFor (stages : List (Fin 61))
    (hs : ((List.finRange 61).filter fun i => decide (i ∈ stages)) = stages) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) :
    (GridJobs.jobsFor hd width W).filterMap (selectorBlockFor stages) = blocksFor stages hd width W := by
  simp only [GridJobs.jobsFor, blocksFor, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro k _
  have part (i : Fin 61) : (GridJobs.stageJobsFor hd width W k i).filterMap (selectorBlockFor stages) =
      if i ∈ stages then nonemptyBlocksFor hd width W k i else [] := by
    unfold GridJobs.stageJobsFor
    simp only [List.filterMap_append, List.filterMap_map, Function.comp_def]
    have hp (n : ℕ) : (List.replicate n (⟨k, i, .pad⟩ : GridJobs.Job m)).filterMap (selectorBlockFor stages) = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, List.filterMap_cons, selectorBlockFor, ih]
    rw [hp, List.append_nil]
    by_cases h : i ∈ stages
    · rw [ite_eq_left h]
      simp only [selectorBlockFor, h, true_and, nonemptyBlocksFor]
      let xs := stripBlocks hd W (width i) k
      change xs.zipIdx.filterMap (fun b => if 0 < b.1.height then some (⟨k, i, b.1⟩ : Block m) else none) =
        (xs.filter (fun b => decide (0 < b.height))).map fun b => (⟨k, i, b⟩ : Block m)
      rw [show (fun b : SubstripInterval m × ℕ =>
        if 0 < b.1.height then some (⟨k, i, b.1⟩ : Block m) else none) =
        (fun b : SubstripInterval m => if 0 < b.height then some (⟨k, i, b⟩ : Block m) else none) ∘ Prod.fst
        from rfl, ← List.filterMap_map, List.zipIdx_map_fst]
      induction xs with
      | nil => rfl
      | cons a as ih =>
        by_cases h₀ : 0 < a.height <;> simp [h₀, ih]
    · simp only [selectorBlockFor, h, false_and, ite_false]
      exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simp only [part]

  conv_rhs => rw [← hs]
  generalize List.finRange 61 = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i ∈ stages <;> simp [h, ih]

def depthEntriesFor (stages : List (Fin 61)) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) (j : Fin m) : List (Entry m) :=
  (blocksFor stages hd width W).flatMap (Block.atDepth d W j)

theorem blocks_eqFor (stages : List (Fin 61)) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) {W : ℕ} (hW : 0 < W) :
    (blocksFor stages hd width W).map (Block.toSelectionBlock d W) = gridSelectionFor stages width W (activeDepths m d) := by
  simp only [blocksFor, gridSelectionFor, partitionStrips, chunkSelectionFor, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  apply List.flatMap_congr
  intro i _
  rw [← stripBlocks_rows hd hW]
  simp only [nonemptyBlocksFor, List.map_map, List.filter_map, Function.comp_def, interval_nonempty]
  apply List.map_congr_left
  intro b _
  have hcol : innerDepths (depthList (activeDepths m d \ stripRowsWithin (activeDepths m d) W k)) =
      BlockRecords.outside m d W k := by
    apply List.map_injective_iff.mpr (Fin.succ_injective m)
    rw [map_succ_innerDepths _ (depthList_nonzero _)]
    exact outside_depths m d W k
  simp only [Block.toSelectionBlock, hcol, SubstripInterval.rows, interval_set]

/-- The arithmetic scan returns the incidences in the exact order consumed by
the trial descriptors. -/
theorem depthEntries_eqFor (stages : List (Fin 61)) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) {W : ℕ} (hW : 0 < W) (j : Fin m) :
    depthEntriesFor stages hd width W j = adjacent (gridSelectionFor stages width W (activeDepths m d)) j := by
  rw [← scanDepth_eqFor stages width d W j]
  simp only [depthEntriesFor, blocksFor, scanDepthFor, List.flatMap_assoc]
  apply List.flatMap_congr
  intro k _
  apply List.flatMap_congr
  intro i _
  rw [← stripBlocks_rows hd hW]
  simp only [nonemptyBlocksFor, List.flatMap_map, List.filter_map, Function.comp_def]
  simp only [interval_nonempty]
  apply List.flatMap_congr
  intro b _
  exact Block.atDepth_eq d W j ⟨k, i, b⟩

private theorem stageJobs_length_leFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W k : ℕ) (i : Fin 61) :
    (GridJobs.stageJobsFor hd width W k i).length ≤ (stripBlocks hd W (width i) k).length + 3 := by
  simp only [GridJobs.stageJobsFor, List.length_append, List.length_map, List.length_zipIdx,
    List.length_replicate]
  have h := OneTurnStage.padding_lt (stripBlocks hd W (width i) k).length
  omega

/-- A strip contributes at most three padding descriptors per stage. The
non-padding descriptors partition the active rows, allowing one empty
descriptor at the end of each strip and stage. -/
theorem gridJobs_length_leFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) {W : ℕ} (hW : 0 < W) :
    (GridJobs.jobsFor hd width W).length ≤ 305 * (m + 1) := by
  unfold GridJobs.jobsFor
  simp only [List.length_flatMap]
  calc
    _ ≤ ((List.range (m / W + 1)).map fun k => ((List.finRange 61).map fun i =>
        (stripBlocks hd W (width i) k).length + 3).sum).sum := by
      apply List.sum_le_sum
      intro k _
      exact List.sum_le_sum fun i _ => stageJobs_length_leFor hd width W k i
    _ = ((List.finRange 61).map fun i => ((List.range (m / W + 1)).map fun k =>
        (stripBlocks hd W (width i) k).length + 3).sum).sum := by
      simp only [← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ (List.nodup_finRange 61)]
      rw [Finset.sum_comm]
    _ ≤ ((List.finRange 61).map fun _ => 5 * (m + 1)).sum := by
      apply List.sum_le_sum
      intro i _
      rw [List.sum_map_add]
      have ha := stripBlocks_total hd hW (width i)
      have hb : ((List.range (m / W + 1)).map fun _ => (3 : ℕ)).sum = 3 * (m / W + 1) := by
        simp [Nat.mul_comm]
      rw [hb]
      have hc := Nat.div_le_self m W
      omega
    _ = _ := by
      change ((List.finRange 61).map (Function.const _ (5 * (m + 1)))).sum = _
      simp only [List.map_const, List.sum_replicate, List.length_finRange, nsmul_eq_mul]
      ring

end Rubik.Cube.Slotnet61.GeometryEnumeration
