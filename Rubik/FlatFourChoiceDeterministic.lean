module

public import Rubik.FlatFourChoiceBlockTable
public import Rubik.FlatFourChoiceRowSelection
public import Rubik.FlatFourChoiceAsymptotics
import all Rubik.FlatFourChoiceBudget
import Mathlib.Tactic

/-! Deterministic row preparations and blockwise cover lookups give the four-choice
solver the same move budget as averaging over all row preparations. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.Deterministic

open Finset RectangleStage
open Conjugated (parity)
open Sparse (Word)
open Ternary (sample_valid)
open BlockTable

/-- Enumerate a strip's rows in increasing order. -/
def stripList (m w t : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun i => i.val / w == t

@[simp] theorem mem_stripList {m w t : ℕ} {i : Fin m} :
    i ∈ stripList m w t ↔ i ∈ stripRows m w t := by
  simp [stripList, stripRows]

private theorem stripList_nodup (m w t : ℕ) : (stripList m w t).Nodup :=
  (List.nodup_finRange m).filter _

private theorem stripList_length (m w t : ℕ) : (stripList m w t).length = (stripRows m w t).card := by
  rw [← List.toFinset_card_of_nodup (stripList_nodup m w t)]
  congr 1
  ext i
  simp

def stripSelection {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) :
    List (Fin 12) × (Fin m × Fin 3 → ℕ) :=
  RowSelection.select q u (stripList m (wide u) t)

def preparation {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i : Fin m) : Fin 12 :=
  let t := i.val / wide u
  let rows := stripList m (wide u) t
  ((stripSelection q u t).1[rows.idxOf i]?).getD 0

def prepared {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) : Board (Fin m) (Fin m) :=
  fun i j => Sparse.sample (preparation q u i) (q i j)

theorem prepared_valid {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (h : ∀ i j, valid (q i j) = true) : ∀ i j, valid (prepared q u i j) = true :=
  fun i j => sample_valid _ _ (h i j)

private theorem selected_count {m u : ℕ} (q : Board (Fin m) (Fin m))
    (hq : ∀ i j, valid (q i j) = true) (hu : 0 < u) (t : ℕ) (j : Fin m) (k : Fin 3) :
    (stripSelection q u t).2 (j, k) =
      count (request (prepared q u) u (stripRows m (wide u) t) j) (sizeAt k) := by
  let rows := stripList m (wide u) t
  let a := (stripSelection q u t).1
  have hrows : rows.length ≤ wide u := by
    rw [stripList_length]
    exact stripRows_card_le _ _ _ (by unfold wide; omega)
  have hspec := RowSelection.select_spec q rows hq hrows
  have hlen : a.length = rows.length := hspec.1
  have hzip : (rows.map (RowSelection.test q u)).zip a =
      rows.map (fun i => (RowSelection.test q u i, preparation q u i)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro n hl hr
      have hn : n < rows.length := by simpa using hr
      let i := rows[n]
      have hi : i ∈ rows := List.getElem_mem hn
      have ht : i.val / wide u = t := (mem_filter.mp (mem_stripList.mp hi)).2
      have hidx : rows.idxOf i = n := (stripList_nodup m (wide u) t).idxOf_getElem n hn
      have hna : n < a.length := by omega
      have hpick : preparation q u i = a.get ⟨n, hna⟩ := by
        unfold preparation
        dsimp only
        rw [ht]
        change (a[rows.idxOf i]?).getD 0 = _
        rw [hidx, List.getElem?_eq_getElem hna]
        rfl
      simp only [List.getElem_zip, List.getElem_map]
      change (RowSelection.test q u i, a.get ⟨n, hna⟩) =
        (RowSelection.test q u i, preparation q u i)
      rw [hpick]
  have hcnt : (stripSelection q u t).2 (j, k) =
      (((rows.map (RowSelection.test q u)).zip a).filter fun p => p.1 p.2 (j, k)).length :=
    hspec.2.1 _
  rw [hcnt, hzip]
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((stripList_nodup m (wide u) t).filter _)]
  rw [count_eq]
  congr 1
  ext i
  rw [Rubik.pattern, Finset.mem_filter]
  simp [mem_stripList, RowSelection.test, hasSize, prepared];
    exact fun _ => ⟨decide_eq_true, of_decide_eq_true⟩

/-- Columns exceeding a cap for any of the three exceptional request sizes. -/
def exceptionalCols {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) : Finset (Fin m) :=
  univ.filter fun j => ∃ k : Fin 3, cap k u < (stripSelection q u t).2 (j, k)

theorem exceptionalCols_le {m u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (hq : ∀ i j, valid (q i j) = true) (hu : 0 < u) :
    ((exceptionalCols q u t).card : ℝ) ≤ 3 * m * decay ^ u := by
  have hrows : (stripList m (wide u) t).length ≤ wide u := by
    rw [stripList_length]
    exact stripRows_card_le _ _ _ (by unfold wide; omega)
  have hspec := RowSelection.select_spec q (stripList m (wide u) t) hq hrows
  let events := (univ : Finset (Fin m × Fin 3)).filter
    fun e => cap e.2 u < (stripSelection q u t).2 e
  have hs : exceptionalCols q u t ⊆ events.image Prod.fst := by
    intro j hj
    obtain ⟨k, hk⟩ := (mem_filter.mp hj).2
    exact mem_image.mpr ⟨(j, k), mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans hspec.2.2

private theorem score_le_of_not_exceptional {m u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (hq : ∀ i j, valid (q i j) = true) (hu : 0 < u) (j : Fin m)
    (hj : j ∉ exceptionalCols q u t) :
    (∑ i, weight (request (prepared q u) u (stripRows m (wide u) t) j i)) ≤ 9996 * u * 10000 := by
  have h (k : Fin 3) : count (request (prepared q u) u (stripRows m (wide u) t) j) (sizeAt k) ≤ cap k u := by
    rw [← selected_count q hq hu]
    exact Nat.le_of_not_gt fun hk => hj (mem_filter.mpr ⟨mem_univ _, ⟨k, hk⟩⟩)
  have hrows : Fintype.card (stripRows m (wide u) t) ≤ wide u := by
    rw [Fintype.card_coe]
    exact stripRows_card_le _ _ _ (by unfold wide; omega)
  exact weight_sum_le _ (fun i => allowed_sizes _ _ _ (prepared_valid q u hq _ _)) hrows (h 0) (h 1)


abbrev BlockIndex (u : ℕ) := Fin (blocks u) × Fin blockSize

/-- The position of a row within its padded strip. -/
def rowIndex {m u : ℕ} (hu : 0 < u) (i : Fin m) : BlockIndex u :=
  finProdFinEquiv.symm ⟨i.val % wide u,
    (Nat.mod_lt _ (by unfold wide; omega)).trans_le (capacity u)⟩

/-- Rows past the end of the strip are filled with unrestricted requests. -/
def rowAt (m u t z : ℕ) : Option (Fin m) :=
  if h : t * wide u + z < m ∧ z < wide u then some ⟨t * wide u + z, h.1⟩ else none

private theorem rowAt_rowIndex {m u t : ℕ} (hu : 0 < u) (i : Fin m) (hi : i ∈ stripRows m (wide u) t) :
    rowAt m u t (finProdFinEquiv (rowIndex hu i)).val = some i := by
  have ht : i.val / wide u = t := (mem_filter.mp hi).2
  have hval := Nat.div_add_mod i.val (wide u)
  rw [ht, Nat.mul_comm (wide u) t] at hval
  simp only [rowIndex, Equiv.apply_symm_apply]
  change rowAt m u t (i.val % wide u) = some i
  unfold rowAt
  have hrow : t * wide u + i.val % wide u < m := by rw [hval]; exact i.isLt
  rw [dite_eq_left ⟨hrow, Nat.mod_lt _ (by unfold wide; omega)⟩]
  exact congrArg some (Fin.ext hval)

private theorem rowAt_spec {m u t z : ℕ} {i : Fin m} (h : rowAt m u t z = some i) :
    i ∈ stripRows m (wide u) t ∧ i.val % wide u = z := by
  unfold rowAt at h
  split at h
  · rename_i hrow
    have hi : i.val = t * wide u + z := congrArg Fin.val (Option.some.inj h).symm
    have hw : 0 < wide u := by omega
    simp [stripRows, hi, Nat.mul_comm t (wide u), Nat.mul_add_div hw, Nat.div_eq_of_lt hrow.2,
      Nat.mod_eq_of_lt hrow.2]
  · contradiction

/-- Pad the strip to a whole number of blocks and form a fixed-table query. -/
def blockRequest {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) (j : Fin m)
    (b : Fin (blocks u)) (z : Fin blockSize) : Finset (Fin 16) :=
  match rowAt m u t (finProdFinEquiv (b, z)).val with
  | none => univ
  | some i => allowed (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j)

private theorem blockRequest_supported {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (hq : ∀ i j, valid (q i j) = true) (j : Fin m) (b : Fin (blocks u)) :
    supported (blockRequest q u t j b) := by
  intro z
  unfold blockRequest
  split
  · simp
  · rename_i i hi
    have hh := allowed_sizes (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j) (hq i j)
    simp only [mem_insert, mem_singleton] at hh ⊢
    tauto

private theorem blockRequest_score {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) (t : ℕ) (j : Fin m) :
    (∑ b, score (blockRequest q u t j b)) =
      ∑ i, weight (request q u (stripRows m (wide u) t) j i) := by
  classical
  let rows := stripRows m (wide u) t
  let idx (i : rows) := rowIndex hu i.val
  let f (p : BlockIndex u) := weight (blockRequest q u t j p.1 p.2)
  have hf (i : rows) : f (idx i) = weight (request q u rows j i) := by
    unfold f blockRequest
    change weight (match rowAt m u t (finProdFinEquiv (rowIndex hu i.val)).val with
      | none => univ
      | some r => allowed (parity (r.val / wide u)) (parity (r.val / dense u)) (q r j)) = _
    rw [rowAt_rowIndex hu i.val i.property]
    rfl
  have hinj : Function.Injective idx := by
    intro i i' h
    have h₁ := rowAt_rowIndex hu i.val i.property
    have h₂ := rowAt_rowIndex hu i'.val i'.property
    change rowIndex hu i.val = rowIndex hu i'.val at h
    rw [h] at h₁
    exact Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
  have hz (p : BlockIndex u) (hp : p ∉ univ.image idx) : f p = 0 := by
    unfold f blockRequest
    split
    · simp [weight]
    · rename_i i h
      obtain ⟨hi, hz⟩ := rowAt_spec h
      have hp' : idx ⟨i, hi⟩ = p := by
        apply finProdFinEquiv.injective
        apply Fin.ext
        simpa only [idx, rowIndex, Equiv.apply_symm_apply, Fin.val_mk] using hz
      exact (hp (mem_image.mpr ⟨_, mem_univ _, hp'⟩)).elim
  calc
    _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ p ∈ univ.image idx, f p := (sum_subset (subset_univ _) fun p _ => hz p).symm
    _ = _ := by rw [sum_image (fun i _ i' _ he => hinj he)]; exact sum_congr rfl (fun i _ => hf i)

/-- The fixed query table is called once per column and block. -/
noncomputable def masks {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) (j : Fin m)
    (b : Fin (blocks u)) : Mask :=
  lookup (blockRequest q u t j b)

noncomputable def selectFirst {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (i j : Fin m) : Fin 16 :=
  let p := rowIndex hu i
  masks q u (i.val / wide u) j p.1 p.2

theorem selectFirst_mem {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (hq : ∀ i j, valid (q i j) = true) (i j : Fin m) :
    selectFirst q hu i j ∈ allowed (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j) := by
  let t := i.val / wide u
  let p := rowIndex hu i
  have hr := (lookup_spec _ (blockRequest_supported q u t hq j p.1)).2 p.2
  have hi : i ∈ stripRows m (wide u) t := by simp [stripRows, t]
  have he : rowAt m u t (finProdFinEquiv p).val = some i := rowAt_rowIndex hu i hi
  simp only [blockRequest, Prod.eta, he] at hr
  exact hr


noncomputable def first {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (i j : Fin m) : Fin 4 :=
  symbol (parity (i.val / wide u)) (parity (i.val / dense u)) (selectFirst q hu i j)

noncomputable def tail {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (k : ℕ) (i j : Fin m) : Bool :=
  ((tailFor (parity (i.val / wide u)) (parity (i.val / dense u)) (first q hu i j) (q i j)).getD 0).val.testBit k

noncomputable def route {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) : Word m :=
  phase (first q hu) (wide u) ++ Sparse.phase false (tail q hu 0) (dense u) ++
    rowWord false (oddRows m u) ++ Sparse.phase true (tail q hu 1) (dense u)

theorem execute_route {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (h : ∀ i j, valid (q i j) = true) : execute (route q hu) q = fun _ _ => solved := by
  funext i j
  simp only [route, execute_append, execute_phase, Sparse.execute_phase, execute_rowWord,
    oddRows, mem_filter, mem_univ, true_and]
  exact tailFor_solves (parity (i.val / wide u)) (parity (i.val / dense u)) (selectFirst q hu i j)
    (q i j) (selectFirst_mem q hu h i j)

private theorem regular_patterns_le {m u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (h : ∀ i j, valid (q i j) = true) (hu : 0 < u) (hu64 : 64 ≤ u) :
    (((univ : Finset (Fin m)).filter fun j => j ∉ exceptionalCols q u t).image
      (columnPattern (first (prepared q u) hu) (stripRows m (wide u) t))).card ≤ 2 ^ dense u := by
  let rows := stripRows m (wide u) t
  let base := prepared q u
  let cols := (univ : Finset (Fin m)).filter fun j => j ∉ exceptionalCols q u t
  let decode (a : Fin (blocks u) → Mask) : Pattern rows :=
    fun i =>
      let p := rowIndex hu i.val
      symbol (parity (i.val.val / wide u)) (parity (i.val.val / dense u)) (a p.1 p.2)
  have he (j : Fin m) : decode (masks base u t j) = columnPattern (first base hu) rows j := by
    funext i
    have ht : i.val.val / wide u = t := (mem_filter.mp i.property).2
    simp [decode, columnPattern, first, selectFirst, ht]
  change (cols.image (columnPattern (first base hu) rows)).card ≤ _
  rw [← funext he]
  change (cols.image (decode ∘ masks base u t)).card ≤ _
  rw [← image_image]
  exact card_image_le.trans (lookup_image_wide_le hu64 cols (blockRequest base u t)
    (fun j _ b => blockRequest_supported base u t (prepared_valid q u h) j b)
    (fun j hj => (blockRequest_score base hu t j).trans_le
      (score_le_of_not_exceptional q t h hu j (mem_filter.mp hj).2)))

theorem first_patterns_le {m u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (h : ∀ i j, valid (q i j) = true) (hu : 0 < u) (hu64 : 64 ≤ u) :
    ((univ : Finset (Fin m)).image
      (columnPattern (first (prepared q u) hu) (stripRows m (wide u) t))).card ≤
      2 ^ dense u + (exceptionalCols q u t).card := by
  let rows := stripRows m (wide u) t
  let hit := first (prepared q u) hu
  let pat := columnPattern hit rows
  let good := (univ : Finset (Fin m)).filter fun j => j ∉ exceptionalCols q u t
  let bad := exceptionalCols q u t
  have hpart : univ.image pat ⊆ good.image pat ∪ bad.image pat := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    by_cases hj : j ∈ bad
    · exact mem_union_right _ (mem_image_of_mem _ hj)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hj⟩))
  exact (card_le_card hpart).trans ((card_union_le _ _).trans
      (Nat.add_le_add (regular_patterns_le q t h hu hu64) card_image_le))

private theorem wide_pass_le {m u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (h : ∀ i j, valid (q i j) = true) (hu : 0 < u) (hu64 : 64 ≤ u) :
    ((presentPass (first (prepared q u) hu) (stripRows m (wide u) t)).length : ℝ) ≤
      m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u) := by
  let rows := stripRows m (wide u) t
  let hit := first (prepared q u) hu
  let pat := columnPattern hit rows
  let bad := exceptionalCols q u t
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide; omega)
  have hpat : (univ.image pat).card ≤ 2 ^ dense u + bad.card := first_patterns_le q t h hu hu64
  have hb := (pass_length hit rows).trans
    (by gcongr : m + 4 * rows.card * (univ.image pat).card ≤ m + 4 * wide u * (2 ^ dense u + bad.card))
  calc
    _ ≤ (m : ℝ) + 4 * wide u * ((2 : ℝ) ^ dense u + bad.card) := by exact_mod_cast hb
    _ ≤ _ := by
      gcongr
      exact exceptionalCols_le q t h hu

private theorem sum_strips_le {m w : ℕ} (word : ℕ → Word m) (cost : ℝ) (hc : 0 ≤ cost)
    (h : ∀ t, ((word t).length : ℝ) ≤ cost) :
    (((List.range (Sparse.oddStripCount m w)).flatMap word).length : ℝ) ≤
      (m / (w : ℝ) + 2) * cost := by
  let strips := List.range (Sparse.oddStripCount m w)
  have hb := List.sum_le_length_nsmul (strips.map fun t => ((word t).length : ℝ)) cost (by
    intro c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact h t)
  have hsize : (Sparse.oddStripCount m w : ℝ) ≤ (m : ℝ) / w + 2 :=
    (by exact_mod_cast (Sparse.oddStripCount_bounds m w).2 :
      _ ≤ ((m / w : ℕ) : ℝ) + 2).trans
      (add_le_add_left (Nat.cast_div_le : ((m / w : ℕ) : ℝ) ≤ (m : ℝ) / w) 2)
  have hsum : (((List.range (Sparse.oddStripCount m w)).flatMap word).length : ℝ) ≤
      (Sparse.oddStripCount m w : ℝ) * cost := by
    simpa only [strips, List.length_flatMap, Nat.cast_list_sum, List.map_map, Function.comp_def,
      List.length_map, List.length_range, nsmul_eq_mul] using hb
  exact hsum.trans (mul_le_mul_of_nonneg_right hsize hc)

noncomputable def solve {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) : Word m :=
  Sparse.prepare (preparation q u) ++ route (prepared q u) hu

theorem solve_spec {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) (hu64 : 64 ≤ u)
    (h : ∀ i j, valid (q i j) = true) :
    execute (solve q hu) q = (fun _ _ => solved) ∧ ((solve q hu).length : ℝ) ≤ budget m u := by
  have hp : execute (Sparse.prepare (preparation q u)) q = prepared q u :=
    funext fun i => funext fun j => Sparse.execute_prepare _ _ i j
  refine ⟨?_, ?_⟩
  · rw [solve, execute_append, hp]
    exact execute_route _ hu (prepared_valid q u h)
  · have hw : ((phase (first (prepared q u) hu) (wide u)).length : ℝ) ≤
        (m / (wide u : ℝ) + 2) * (m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u)) :=
      sum_strips_le _ _ (by unfold decay; positivity) (fun t => wide_pass_le q t h hu hu64)
    have hb (b : Bool) (k : ℕ) :
        ((Sparse.phase b (tail (prepared q u) hu k) (dense u)).length : ℝ) ≤
          (m / (dense u : ℝ) + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
      apply sum_strips_le _ _ (by positivity)
      intro t
      exact_mod_cast Sparse.densePass_length b _ _
        (stripRows_card_le m (dense u) t (by unfold dense; omega))
    have hprep : ((Sparse.prepare (preparation q u)).length : ℝ) ≤ 192 * (m : ℝ) := by
      exact_mod_cast Sparse.prepare_length (preparation q u)
    have hmid : ((rowWord (J := Fin m) false (oddRows m u)).length : ℝ) ≤ m := by
      exact_mod_cast mid_length_le m u
    simp only [solve, route, List.length_append, Nat.cast_add, budget]
    linarith only [hw, hb false 0, hb true 1, hprep, hmid]

end Rubik.Flat.FourChoice.Deterministic
