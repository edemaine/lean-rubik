module

public import Rubik.Slotnet61GridSelection
import Mathlib.Tactic

/-! Enumerate the even grid and the padded odd grid by scanning increasing
depth indices. The active depths are always an initial segment. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset Slotnet59

def activeDepths (m d : ℕ) : Finset (Fin m) :=
  univ.filter fun j => j.val < d

theorem activeDepths_even (m : ℕ) : activeDepths m m = univ := by
  ext j
  simp [activeDepths]

theorem activeDepths_padded (m : ℕ) : activeDepths (m + 1) m = univ.erase (Fin.last m) := by
  ext j
  simp only [activeDepths, mem_filter, mem_univ, true_and, mem_erase, and_true]
  constructor
  · intro h he
    subst j
    exact (Nat.lt_irrefl m) h
  · intro h
    have hn := j.isLt
    by_contra! he
    exact h (Fin.ext (show j.val = m by omega))

def enumerateDepths (m : ℕ) (keep : Fin m → Bool) : List (Fin (m + 1)) :=
  ((List.finRange m).filter keep).map Fin.succ

theorem enumerateDepths_eq {m : ℕ} (D : Finset (Fin m)) (keep : Fin m → Bool)
    (hkeep : ∀ i, keep i = true ↔ i ∈ D) :
    enumerateDepths m keep = depthList D := by
  have hperm : ((List.finRange m).filter keep).Perm D.sort := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (D.sort_nodup _)).mpr
    intro i
    simp [hkeep]
  exact congrArg (List.map Fin.succ) (hperm.eq_of_pairwise' ((List.pairwise_le_finRange m).filter _)
    (Finset.pairwise_sort ..))

def enumerateStrips (m d W : ℕ) : List (List (Fin (m + 1)) × List (Fin (m + 1))) :=
  (List.range (m / W + 1)).map fun k =>
    (enumerateDepths m (fun j => decide (j.val < d ∧ j.val / W = k)),
      enumerateDepths m (fun j => decide (j.val < d ∧ j.val / W ≠ k)))

theorem enumerateStrips_eq (m d W : ℕ) :
    enumerateStrips m d W = partitionStrips (activeDepths m d) W := by
  unfold enumerateStrips partitionStrips
  apply List.map_congr_left
  intro k _
  congr 1
  · apply enumerateDepths_eq
    intro j
    simp [activeDepths, stripRowsWithin, RectangleStage.stripRows, and_comm]
  · apply enumerateDepths_eq
    intro j
    simp [activeDepths, stripRowsWithin, RectangleStage.stripRows]

/-- Scan every depth twice per strip to enumerate its rows and columns. -/
theorem enumerateStrips_visits_le {m W : ℕ} (hm : 0 < m) :
    2 * (m / W + 1) * m ≤ 4 * m ^ 2 := by
  have hdiv := Nat.div_le_self m W
  have hcount : m / W + 1 ≤ 2 * m := by omega
  calc
    _ ≤ 2 * (2 * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
    _ = _ := by ring

/-- A row interval is indexed by adding the offset to its first row. -/
def rowInterval {m first height : ℕ} (h : first + height ≤ m) : Fin height ↪ Fin m :=
  ⟨fun i => ⟨first + i.val, by have := i.isLt; omega⟩,
    fun a b he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

def intervalRows {m first height : ℕ} (hs : first + height ≤ m) : List (Fin (m + 1)) :=
  List.ofFn fun p : Fin height => (rowInterval hs p).succ

theorem intervalRows_eq {m first height : ℕ} (hs : first + height ≤ m) :
    intervalRows hs = depthList (Finset.univ.map (rowInterval hs)) := by
  have hs' : ((List.finRange height).map (rowInterval hs)).Pairwise (· ≤ ·) :=
    (List.pairwise_le_finRange height).map _ (by
      intro a b hab
      exact Nat.add_le_add_left hab _)
  have hperm : ((List.finRange height).map (rowInterval hs)).Perm
      (Finset.univ.map (rowInterval hs)).sort := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange height).map (rowInterval hs).injective)
      (Finset.sort_nodup _ _)).mpr
    intro i
    simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_sort, Finset.mem_map, Finset.mem_univ]
  have he := hperm.eq_of_pairwise' hs' (Finset.pairwise_sort ..)
  simpa only [intervalRows, depthList, List.map_map, List.ofFn_eq_map, Function.comp_def] using
    congrArg (List.map Fin.succ) he

def stripStart (d W k : ℕ) : ℕ := min d (k * W)
def stripEnd (d W k : ℕ) : ℕ := min d ((k + 1) * W)
def stripHeight (d W k : ℕ) : ℕ := stripEnd d W k - stripStart d W k

theorem stripStart_le_end (d W k : ℕ) : stripStart d W k ≤ stripEnd d W k :=
  min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem stripHeight_fit {d m W k : ℕ} (hd : d ≤ m) :
    stripStart d W k + stripHeight d W k ≤ m := by
  rw [stripHeight, Nat.add_sub_of_le (stripStart_le_end ..)]
  exact (min_le_left ..).trans hd

theorem strip_interval {m d W : ℕ} (hd : d ≤ m) (hW : 0 < W) (k : ℕ) :
    depthList (stripRowsWithin (activeDepths m d) W k) =
      intervalRows (stripHeight_fit (W := W) (k := k) hd) := by
  rw [intervalRows_eq]
  congr 1
  ext i
  simp only [stripRowsWithin, RectangleStage.stripRows, mem_inter, activeDepths,
    mem_filter, mem_univ, true_and, mem_map]
  let lo := stripStart d W k
  let hi := stripEnd d W k
  have he : i.val / W = k ∧ i.val < d ↔ lo ≤ i.val ∧ i.val < hi := by
    have hlow := Nat.le_div_iff_mul_le (k := W) hW (x := k) (y := i.val)
    have hhigh := Nat.div_lt_iff_lt_mul (k := W) hW (x := i.val) (y := k + 1)
    change _ ↔ min d (k * W) ≤ i.val ∧ i.val < min d ((k + 1) * W)
    omega
  rw [he]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨i.val - lo, ?_⟩, Fin.ext ?_⟩
    · change i.val - lo < hi - lo
      omega
    · change lo + (i.val - lo) = i.val
      omega
  · rintro ⟨j, hj⟩
    have hval := congrArg Fin.val hj
    change lo + j.val = i.val at hval
    have hlt : j.val < hi - lo := j.isLt
    omega

/-- Every outside column is selected by the same arithmetic predicate used
when compacting sorted records. -/
theorem outside_depths (m d W k : ℕ) :
    depthList (activeDepths m d \ stripRowsWithin (activeDepths m d) W k) =
      (((List.finRange m).filter fun c => decide (c.val < d ∧ c.val / W ≠ k)).map Fin.succ) := by
  symm
  apply enumerateDepths_eq
  intro j
  simp [activeDepths, stripRowsWithin, RectangleStage.stripRows]

theorem intervalRows_length {m first height : ℕ} (hs : first + height ≤ m) :
    (intervalRows hs).length = height := List.length_ofFn

def substripStart (first width k : ℕ) : ℕ := first + k * width
def substripHeight (height width k : ℕ) : ℕ := min width (height - k * width)

theorem substrip_fit {m first height width k : ℕ} (hs : first + height ≤ m)
    (hk : k ≤ height / width) :
    substripStart first width k + substripHeight height width k ≤ m := by
  have hb : k * width ≤ height :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self ..)
  have hh : substripHeight height width k ≤ height - k * width := min_le_right ..
  unfold substripStart
  omega

theorem substrip_interval {m first height width : ℕ} (hs : first + height ≤ m) (k : ℕ)
    (hk : k < (RowChunks.chunks width (intervalRows hs)).length) :
    (RowChunks.chunks width (intervalRows hs))[k] =
      intervalRows (substrip_fit (width := width) (k := k) hs
        (by rw [RowChunks.chunks_length, intervalRows_length] at hk; omega)) := by
  rw [RowChunks.chunks_get]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, intervalRows_length, substripHeight]
  · intro i hi hi'
    have hd : k * width + i < height := by
      rw [intervalRows_length] at hi'
      have h : i < height - k * width := hi'.trans_le (min_le_right ..)
      omega
    simp only [List.getElem_take, List.getElem_drop, intervalRows, List.getElem_ofFn]
    apply Fin.ext
    change first + (k * width + i) + 1 = substripStart first width k + i + 1
    simp only [substripStart, Nat.add_assoc]

def rowBlockIndex (d W width r : ℕ) : ℕ :=
  (r - stripStart d W (r / W)) / width

def rowBlockStart (d W width r : ℕ) : ℕ :=
  substripStart (stripStart d W (r / W)) width (rowBlockIndex d W width r)

def rowBlockHeight (d W width r : ℕ) : ℕ :=
  substripHeight (stripHeight d W (r / W)) width (rowBlockIndex d W width r)

theorem strip_contains_row {d W r : ℕ} (hd : r < d) (hW : 0 < W) :
    stripStart d W (r / W) ≤ r ∧ r < stripEnd d W (r / W) := by
  have h₁ := Nat.div_mul_le_self r W
  have h₂ := (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self (r / W))
  change r < (r / W + 1) * W at h₂
  unfold stripStart stripEnd
  omega

theorem rowBlock_fit {m d W width r : ℕ} (hm : d ≤ m) (hd : r < d) (hW : 0 < W) :
    rowBlockStart d W width r + rowBlockHeight d W width r ≤ m := by
  have hh := strip_contains_row hd hW
  have ht : r - stripStart d W (r / W) ≤ stripHeight d W (r / W) := by
    unfold stripHeight
    omega
  exact substrip_fit (stripHeight_fit hm) (Nat.div_le_div_right (c := width) ht)

theorem rowBlock_contains_row {d W width r : ℕ} (hd : r < d) (hW : 0 < W) (hw : 0 < width) :
    rowBlockStart d W width r ≤ r ∧ r < rowBlockStart d W width r + rowBlockHeight d W width r := by
  let k := r / W
  let lo := stripStart d W k
  let z := r - lo
  let p := (z / width) * width
  have ⟨hl, hu⟩ := strip_contains_row hd hW
  have hp : p ≤ z := Nat.div_mul_le_self ..
  have hr : z < p + width := by
    have hh := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (z / width))
    rwa [Nat.succ_mul] at hh
  have hz : z < stripHeight d W k := by
    unfold stripHeight
    change lo ≤ r at hl
    change r < stripEnd d W k at hu
    dsimp [z, lo] at *
    omega
  change lo + p ≤ r ∧ r < lo + p + min width (stripHeight d W k - p)
  change lo ≤ r at hl
  dsimp only [z] at hp hr hz
  omega

theorem rowBlock_eq {m d W width : ℕ} (hm : d ≤ m) (hW : 0 < W)
    (r : Fin m) (hr : r.val < d) :
    let k := r.val / W
    let rows := depthList (stripRowsWithin (activeDepths m d) W k)
    let index := rowBlockIndex d W width r.val
    ∃ hk : index < (RowChunks.chunks width rows).length,
      (RowChunks.chunks width rows)[index] =
        intervalRows (rowBlock_fit (width := width) hm hr hW) := by
  dsimp only
  rw [strip_interval hm hW]
  have hh := strip_contains_row hr hW
  have ht : r.val - stripStart d W (r.val / W) ≤ stripHeight d W (r.val / W) := by
    unfold stripHeight
    omega
  have hlt : rowBlockIndex d W width r.val <
      (RowChunks.chunks width (intervalRows (stripHeight_fit (W := W) (k := r.val / W) hm))).length := by
    rw [RowChunks.chunks_length, intervalRows_length]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (c := width) ht)
  exact ⟨hlt, substrip_interval _ _ hlt⟩

structure SubstripInterval (m : ℕ) where
  first : ℕ
  height : ℕ
  fit : first + height ≤ m

def SubstripInterval.rows {m : ℕ} (b : SubstripInterval m) : List (Fin (m + 1)) :=
  intervalRows b.fit

/-- Arithmetic block descriptors in the order of the schedule, including
the last descriptor of height zero when a strip divides evenly. -/
def stripBlocks {m d : ℕ} (hm : d ≤ m) (W width k : ℕ) : List (SubstripInterval m) :=
  List.ofFn fun j : Fin (stripHeight d W k / width + 1) =>
    ⟨substripStart (stripStart d W k) width j.val,
      substripHeight (stripHeight d W k) width j.val,
      substrip_fit (stripHeight_fit hm) (Nat.le_of_lt_succ j.isLt)⟩

theorem stripBlocks_length {m d : ℕ} (hm : d ≤ m) (W width k : ℕ) :
    (stripBlocks hm W width k).length = stripHeight d W k / width + 1 := List.length_ofFn

theorem stripBlocks_rows {m d : ℕ} (hm : d ≤ m) {W : ℕ} (hW : 0 < W) (width k : ℕ) :
    (stripBlocks hm W width k).map SubstripInterval.rows =
      RowChunks.chunks width (depthList (stripRowsWithin (activeDepths m d) W k)) := by
  rw [strip_interval hm hW]
  apply List.ext_getElem
  · simp only [List.length_map, stripBlocks_length, RowChunks.chunks_length, intervalRows_length]
  · intro j hj hk
    rw [List.getElem_map, substrip_interval]
    simp only [stripBlocks, List.getElem_ofFn, SubstripInterval.rows]

theorem SubstripInterval.mem_rows {m : ℕ} (b : SubstripInterval m) (j : Fin m) :
    j.succ ∈ b.rows ↔ b.first ≤ j.val ∧ j.val < b.first + b.height := by
  rw [SubstripInterval.rows, intervalRows_eq, mem_depthList, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have h : b.first + i.val = j.val := congrArg Fin.val hi
    have := i.isLt
    omega
  · rintro ⟨hl, hr⟩
    exact ⟨⟨j.val - b.first, by omega⟩, Fin.ext (by change b.first + (j.val - b.first) = j.val; omega)⟩

theorem stripBlocks_total {m d : ℕ} (hm : d ≤ m) {W : ℕ} (hW : 0 < W) (width : ℕ) :
    ((List.range (m / W + 1)).map fun k => (stripBlocks hm W width k).length).sum ≤ 2 * m + 1 := by
  have hs : ((List.range (m / W + 1)).map fun k => stripHeight d W k).sum ≤ m := by
    have hp := partition_row_count (activeDepths m d) (W := W)
    simp only [partitionStrips, List.map_map, Function.comp_def, strip_interval hm hW, intervalRows_length] at hp
    exact hp.le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  calc
    _ ≤ ((List.range (m / W + 1)).map fun k => stripHeight d W k + 1).sum :=
      List.sum_le_sum (fun k _ => by rw [stripBlocks_length]; exact Nat.succ_le_succ (Nat.div_le_self ..))
    _ = ((List.range (m / W + 1)).map fun k => stripHeight d W k).sum + (m / W + 1) := by
      rw [List.sum_map_add]
      simp
    _ ≤ _ := by have h := Nat.div_le_self m W; omega

theorem stripBlocks_height_sum {m d : ℕ} (hm : d ≤ m) {W : ℕ} (hW : 0 < W)
    {b : ℕ} (hb : 0 < b) (k : ℕ) :
    ((stripBlocks hm W b k).map SubstripInterval.height).sum = stripHeight d W k := by
  have hrows := congrArg (fun xs : List (List (Fin (m + 1))) => xs.flatten.length)
    (stripBlocks_rows hm hW b k)
  rw [RowChunks.chunks_flatten _ hb, List.length_flatten, List.map_map] at hrows
  simpa only [Function.comp_def, SubstripInterval.rows, intervalRows_length, strip_interval hm hW] using hrows

theorem stripBlocks_member {m d : ℕ} (hm : d ≤ m) {W : ℕ} (hW : 0 < W)
    (width k : ℕ) (b : SubstripInterval m) (hb : b ∈ stripBlocks hm W width k)
    (r : Fin m) (hr : r.succ ∈ b.rows) : r.val < d ∧ r.val / W = k := by
  have hmem : b.rows ∈ RowChunks.chunks width (depthList (stripRowsWithin (activeDepths m d) W k)) := by
    rw [← stripBlocks_rows hm hW width k]
    exact List.mem_map_of_mem hb
  have hn := (RowChunks.mem_chunks _ _ _ hmem).1.subset hr
  have hs := (mem_depthList _ r).mp hn
  simpa [stripRowsWithin, RectangleStage.stripRows, activeDepths, and_comm] using hs

/-- Recover a block descriptor from its row list within a fixed strip and stage. -/
theorem stripBlocks_rows_injective {m d W width k : ℕ} (hm : d ≤ m) (hw : 0 < width)
    {a b : SubstripInterval m} (ha : a ∈ stripBlocks hm W width k) (hb : b ∈ stripBlocks hm W width k)
    (he : a.rows = b.rows) : a = b := by
  have hl : a.height = b.height := by
    simpa only [SubstripInterval.rows, intervalRows_length] using congrArg List.length he
  by_cases hz : a.height = 0
  · let n := stripHeight d W k
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hb
    have hi' : i.val ≤ n / width := Nat.le_of_lt_succ i.isLt
    have hj' : j.val ≤ n / width := Nat.le_of_lt_succ j.isLt
    have hiMul : i.val * width ≤ n := (Nat.mul_le_mul_right _ hi').trans (Nat.div_mul_le_self ..)
    have hjMul : j.val * width ≤ n := (Nat.mul_le_mul_right _ hj').trans (Nat.div_mul_le_self ..)
    have hiZero : min width (n - i.val * width) = 0 := (congrArg SubstripInterval.height hi).trans hz
    have hjZero : min width (n - j.val * width) = 0 := (congrArg SubstripInterval.height hj).trans (hl.symm.trans hz)
    have heq : i.val * width = j.val * width := by omega
    have hidx : i = j := Fin.ext (Nat.eq_of_mul_eq_mul_right hw heq)
    subst j
    exact hi.symm.trans hj
  · have haPos : 0 < a.height := Nat.pos_of_ne_zero hz
    have hbPos : 0 < b.height := hl ▸ haPos
    have h := congrArg (fun xs : List (Fin (m + 1)) => xs[0]?.map Fin.val) he
    simp only [SubstripInterval.rows, intervalRows, List.getElem?_ofFn, haPos, hbPos, dite_true,
      Option.map_some, Option.some.injEq] at h
    change a.first + 0 + 1 = b.first + 0 + 1 at h
    have hf : a.first = b.first := by omega
    cases a
    cases b
    congr

end Rubik.Cube.Slotnet61
