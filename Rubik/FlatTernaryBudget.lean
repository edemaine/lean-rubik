module

public import Rubik.FlatTernaryCover
public import Rubik.FlatSparseBudget
import all Rubik.FlatSparseBudget
import Mathlib.Tactic

/-! Move counts for the wider ternary pass and two dense binary passes. -/

@[expose] public section

namespace Rubik.Flat.Ternary

open Finset RectangleStage
open Conjugated (parity)
open Sparse (Word prepare)
local notation "mean" => Finset.expect Finset.univ

noncomputable def pickAt {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m) : Fin 11 :=
  let t := i.val / wide u
  answer q u (stripRows m (wide u) t) j ⟨i, by simp [stripRows, t]⟩

noncomputable def firstHit {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m) : Fin 3 :=
  symbol (parity (i.val / wide u)) (parity (i.val / dense u)) (pickAt q u i j)

noncomputable def tailHit {m : ℕ} (q : Board (Fin m) (Fin m)) (u k : ℕ) (i j : Fin m) : Bool :=
  ((tailFor (parity (i.val / wide u)) (parity (i.val / dense u)) (firstHit q u i j) (q i j)).getD 0).val.testBit k

noncomputable def route {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) : Word m :=
  phase (firstHit q u) (wide u) ++ Sparse.phase false (tailHit q u 0) (dense u) ++
    rowWord false (oddRows m u) ++ Sparse.phase true (tailHit q u 1) (dense u)

theorem execute_route {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (h : ∀ i j, valid (q i j) = true) :
    execute (route q u) q = fun _ _ => solved := by
  funext i j
  simp only [route, execute_append, execute_phase, Sparse.execute_phase, execute_rowWord,
    oddRows, mem_filter, mem_univ, true_and]
  exact tailFor_solves (parity (i.val / wide u)) (parity (i.val / dense u)) (pickAt q u i j) (q i j)
    (answer_mem_request q u (stripRows m (wide u) (i.val / wide u)) j ⟨i, by simp [stripRows]⟩ (h i j))

def badCols {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) : Finset (Fin m) :=
  univ.filter fun j => ¬enough u (request q u (stripRows m (wide u) t) j)

private theorem palette_overhead {u : ℕ} (hu : 6 ≤ u) : 11 * wide u + 1 ≤ 2 ^ (3 * u) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    calc
      _ ≤ 8 * (11 * wide u + 1) := by unfold wide; omega
      _ ≤ 8 * 2 ^ (3 * u) := Nat.mul_le_mul_left 8 ih
      _ = _ := by rw [Nat.mul_succ, pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_comm]

private theorem regular_patterns {m u : ℕ} (hu : 6 ≤ u) (q : Board (Fin m) (Fin m)) (t : ℕ) :
    ((univ.filter fun j => enough u (request q u (stripRows m (wide u) t) j)).image
      (columnPattern (firstHit q u) (stripRows m (wide u) t))).card ≤ 2 ^ dense u := by
  let rows := stripRows m (wide u) t
  let decode (a : rows → Fin 11) : Pattern rows :=
    fun i => symbol (parity (i.val.val / wide u)) (parity (i.val.val / dense u)) (a i)
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide; omega)
  calc
    _ ≤ ((palette rows u).image decode).card := by
      apply card_le_card
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      refine mem_image.mpr ⟨answer q u rows j, answer_mem_palette (mem_filter.mp hj).2, ?_⟩
      funext i
      rcases i with ⟨i, hi⟩
      have ht : i.val / wide u = t := (mem_filter.mp hi).2
      subst t
      rfl
    _ ≤ (palette rows u).card := card_image_le
    _ ≤ 2 ^ (997 * u) * (11 * rows.card + 1) := (palette_spec rows u).1
    _ ≤ 2 ^ (997 * u) * 2 ^ (3 * u) := by
      gcongr
      exact (by omega : 11 * rows.card + 1 ≤ 11 * wide u + 1).trans (palette_overhead hu)
    _ = _ := by rw [← pow_add]; congr 1; unfold dense; omega

private theorem pass_length {m : ℕ} (hit : Fin m → Fin m → Fin 3) (rows : Finset (Fin m)) :
    (presentPass hit rows).length ≤ m + 4 * rows.card * (univ.image (columnPattern hit rows)).card := by
  let pats := (univ : Finset (Fin m)).image (columnPattern hit rows)
  have hc : (∑ p ∈ pats, (colsOf hit p).card) = m := by
    simpa only [colsOf, card_univ, Fintype.card_fin] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
        (t := pats) (f := columnPattern hit rows) (fun j hj => mem_image_of_mem _ hj)).symm
  have hr (p : Pattern rows) (a : Fin 3) : (rowsOf p a).card ≤ rows.card :=
    card_le_card fun i hi => ((mem_rowsOf p a i).mp hi).1
  have hlen (p : Pattern rows) :
      (groupWord p (colsOf hit p)).length ≤ (colsOf hit p).card + 4 * rows.card := by
    have h₁ := hr p 1
    have h₂ := hr p 2
    simp only [groupWord, Conjugated.groupWord, rowWord, colWord, List.length_append, List.length_map, length_toList]
    omega
  rw [presentPass, List.length_flatMap, sum_map_toList]
  change (∑ p ∈ pats, (groupWord p (colsOf hit p)).length) ≤ _
  calc
    _ ≤ ∑ p ∈ pats, ((colsOf hit p).card + 4 * rows.card) := sum_le_sum fun p _ => hlen p
    _ = _ := by rw [sum_add_distrib, hc]; simp [pats, Nat.mul_comm]

private theorem widePass_length {m u : ℕ} (hu : 6 ≤ u) (q : Board (Fin m) (Fin m)) (t : ℕ) :
    (presentPass (firstHit q u) (stripRows m (wide u) t)).length ≤
      m + 4 * wide u * (2 ^ dense u + (badCols q u t).card) := by
  let rows := stripRows m (wide u) t
  let pat := columnPattern (firstHit q u) rows
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide; omega)
  refine (pass_length _ _).trans ?_
  gcongr
  have hsub : univ.image pat ⊆
      (univ.filter fun j => enough u (request q u rows j)).image pat ∪ (badCols q u t).image pat := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    by_cases h : enough u (request q u rows j)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (regular_patterns hu q t) card_image_le))

noncomputable def decay : ℝ := 999 / 1000

def sizeAt (k : Fin 3) : ℕ := if k = 0 then 5 else if k = 1 then 6 else 8
def cap (k : Fin 3) (u : ℕ) : ℕ := (if k = 0 then 262 else 523) * u
noncomputable def chance (k : Fin 3) : ℝ := if k = 0 then 1 / 6 else 1 / 3
noncomputable def tilt (k : Fin 3) : ℝ := if k = 0 then 1310 / 1303 else 523 / 521

private theorem tail_scaled {r u n d a b K : ℕ} (hr : r ≤ wide u)
    (hd : 0 < d) (hb : 0 < b) (han : 0 < a) (hnd : d ≤ n)
    (h : n ^ 1565 * b ^ K * 1000 ≤ 999 * (d ^ 1565 * a ^ K)) :
    ((n : ℝ) / d) ^ r / ((a : ℝ) / b) ^ (K * u) ≤ decay ^ u := by
  have hbnd : ((n : ℝ) / d) ^ 1565 / ((a : ℝ) / b) ^ K ≤ decay := by
    have hc : (n : ℝ) ^ 1565 * b ^ K * 1000 ≤ 999 * ((d : ℝ) ^ 1565 * a ^ K) := by exact_mod_cast h
    unfold decay
    rw [div_pow, div_pow, div_div_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0 < (1000 : ℝ))).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ) ^ 1565)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc
  calc
    _ ≤ ((n : ℝ) / d) ^ wide u / ((a : ℝ) / b) ^ (K * u) := by
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ ((le_div_iff₀ (by positivity)).mpr (by simpa using (show (d : ℝ) ≤ n by exact_mod_cast hnd))) hr) (by positivity)
    _ = (((n : ℝ) / d) ^ 1565 / ((a : ℝ) / b) ^ K) ^ u := by simp only [wide, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbnd u

private theorem tail_bound {r u : ℕ} (hr : r ≤ wide u) (k : Fin 3) :
    (1 + (tilt k - 1) * chance k) ^ r / tilt k ^ cap k u ≤ decay ^ u := by
  by_cases h : k = 0
  · simp only [tilt, chance, cap, h, ite_true]
    rw [show (1 + (1310 / 1303 - 1) * (1 / 6) : ℝ) = 7825 / 7818 by norm_num]
    exact tail_scaled (n := 7825) (d := 7818) (a := 1310) (b := 1303) (K := 262) hr (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · simp only [tilt, chance, cap, h, ite_false]
    rw [show (1 + (523 / 521 - 1) * (1 / 3) : ℝ) = 1565 / 1563 by norm_num]
    exact tail_scaled (n := 1565) (d := 1563) (a := 523) (b := 521) (K := 523) hr (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private def hasSize {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (k : Fin 3) (i j : Fin m) : Bool :=
  decide ((allowed (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j)).card = sizeAt k)

private theorem count_eq {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (rows : Finset (Fin m)) (j : Fin m) (k : Fin 3) :
    count (request q u rows j) (sizeAt k) = (pattern (hasSize q u k) rows j).card := by
  apply card_nbij Subtype.val
  · intro i hi
    exact mem_filter.mpr ⟨i.property, decide_eq_true ((mem_filter.mp hi).2)⟩
  · exact fun _ _ _ _ h => Subtype.val_injective h
  · intro i hi
    obtain ⟨hrow, hs⟩ := mem_filter.mp hi
    exact ⟨⟨i, hrow⟩, mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hs⟩, rfl⟩

private theorem mean_size_count {m u : ℕ} (_hu : 0 < u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (rows : Finset (Fin m)) (hr : rows.card ≤ wide u)
    (j : Fin m) (k : Fin 3) :
    mean (fun a : Sparse.Picks m => if cap k u <
      count (request (Sparse.sampled q a) u rows j) (sizeAt k) then (1 : ℝ) else 0) ≤ decay ^ u := by
  simp only [count_eq]
  refine (Sparse.mean_over_limit (fun i a =>
    decide ((allowed (parity (i.val / wide u)) (parity (i.val / dense u))
      (Sparse.sample a (q i j))).card = sizeAt k)) rows (cap k u) (chance k) (tilt k)
    (by unfold tilt; split <;> norm_num) ?_).trans (tail_bound hr k)
  intro i
  have hh := size_rates (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j) (h i j)
  fin_cases k <;> norm_num [sizeAt, chance, hh.1, hh.2.1, hh.2.2]

private theorem mean_badColumn {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (rows : Finset (Fin m)) (hr : rows.card ≤ wide u)
    (j : Fin m) :
    mean (fun a : Sparse.Picks m => if enough u (request (Sparse.sampled q a) u rows j)
      then (0 : ℝ) else 1) ≤ 3 * decay ^ u := by
  let charge (a : Sparse.Picks m) (k : Fin 3) :=
    if cap k u < count (request (Sparse.sampled q a) u rows j) (sizeAt k) then (1 : ℝ) else 0
  refine (Finset.expect_le_expect (g := fun a => ∑ k, charge a k) (fun a _ => ?_)).trans ?_
  · by_cases he : enough u (request (Sparse.sampled q a) u rows j)
    · simp only [he, ite_true]
      exact sum_nonneg fun _ _ => by unfold charge; split <;> norm_num
    · have hex : ∃ k : Fin 3, cap k u < count (request (Sparse.sampled q a) u rows j) (sizeAt k) := by
        by_contra! hn
        apply he
        refine enough_of_counts _ (fun i => allowed_sizes _ _ _ (sample_valid _ _ (h _ _))) ?_ ?_ ?_
        · exact hn 0
        · exact hn 1
        · exact hn 2
      obtain ⟨k, hk⟩ := hex
      rw [ite_eq_right he, ← show charge a k = 1 by simp [charge, hk]]
      exact single_le_sum (fun i _ => by unfold charge; split <;> norm_num) (mem_univ k)
  simp only [Fin.sum_univ_three, Finset.expect_add_distrib]
  linarith only [mean_size_count hu q h rows hr j 0, mean_size_count hu q h rows hr j 1,
    mean_size_count hu q h rows hr j 2]

private theorem mean_badCols {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (t : ℕ) :
    mean (fun a : Sparse.Picks m => ((badCols (Sparse.sampled q a) u t).card : ℝ)) ≤
      3 * m * decay ^ u := by
  let rows := stripRows m (wide u) t
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide; omega)
  have he (a : Sparse.Picks m) :
      ((List.finRange m).map (fun j => if enough u (request (Sparse.sampled q a) u rows j)
        then (0 : ℝ) else 1)).sum = ((badCols (Sparse.sampled q a) u t).card : ℝ) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, sum_ite]
    simp [badCols, rows]
  have hcalc := Sparse.mean_list_le (List.finRange m)
    (fun (a : Sparse.Picks m) j => if enough u (request (Sparse.sampled q a) u rows j) then (0 : ℝ) else 1)
    (fun _ => 3 * decay ^ u) (fun j _ => mean_badColumn hu q h rows hr j)
  simp only [he, List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul] at hcalc
  exact hcalc.trans_eq (by ring)

private theorem mean_widePhase_le {m u : ℕ} (hu : 6 ≤ u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) :
    mean (fun a : Sparse.Picks m => ((phase (firstHit (Sparse.sampled q a) u) (wide u)).length : ℝ)) ≤
      (m / (wide u : ℝ) + 2) * (m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u)) := by
  let cost := (m : ℝ) + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u)
  have hstrip (t : ℕ) : mean (fun a : Sparse.Picks m =>
      ((presentPass (firstHit (Sparse.sampled q a) u) (stripRows m (wide u) t)).length : ℝ)) ≤ cost := by
    refine (Finset.expect_le_expect (g := fun a => (m : ℝ) + 4 * wide u *
      ((2 : ℝ) ^ dense u + (badCols (Sparse.sampled q a) u t).card))
      (fun a _ => ?_)).trans ?_
    · exact_mod_cast widePass_length hu (Sparse.sampled q a) t
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Finset.expect_add_distrib, Fintype.expect_const]
    unfold cost
    gcongr
    exact mean_badCols (by omega) q h t
  have hmean := Sparse.mean_list_le (List.range (Sparse.oddStripCount m (wide u))) _ (fun _ => cost)
    (fun t _ => hstrip t)
  have hsize : (Sparse.oddStripCount m (wide u) : ℝ) ≤ (m : ℝ) / wide u + 2 :=
    (by exact_mod_cast (Sparse.oddStripCount_bounds m (wide u)).2 :
      _ ≤ ((m / wide u : ℕ) : ℝ) + 2).trans
      (add_le_add_left (Nat.cast_div_le : ((m / wide u : ℕ) : ℝ) ≤ (m : ℝ) / wide u) 2)
  have hb : 0 ≤ cost := by unfold cost decay; positivity
  exact (by simpa only [phase, passPrefix, List.length_flatMap, Nat.cast_list_sum,
    List.map_map, Function.comp_def, List.map_const', List.sum_replicate, List.length_range,
    nsmul_eq_mul] using hmean : _ ≤ (Sparse.oddStripCount m (wide u) : ℝ) * cost).trans
      (mul_le_mul_of_nonneg_right hsize hb)

private theorem mean_densePhase_le {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (b : Bool) (k : ℕ) :
    mean (fun a : Sparse.Picks m => ((Sparse.phase b (tailHit (Sparse.sampled q a) u k) (dense u)).length : ℝ)) ≤
      (m / (dense u : ℝ) + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
  apply Sparse.mean_phase_le _ _ _ _ (by positivity)
  intro t
  refine (Finset.expect_le_expect (g := fun _ : Sparse.Picks m => (m : ℝ) +
    2 * dense u * (2 : ℝ) ^ dense u) ?_).trans_eq (Fintype.expect_const _)
  intro a _
  exact_mod_cast Sparse.densePass_length b _ _
    (stripRows_card_le m (dense u) t (by unfold dense; positivity))

noncomputable def budget (m u : ℕ) : ℝ :=
  193 * m + (m / (wide u : ℝ) + 2) * (m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u)) +
    2 * (m / (dense u : ℝ) + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u)

theorem mid_length_le (m u : ℕ) : (rowWord (J := Fin m) false (oddRows m u)).length ≤ m := by
  simp only [rowWord, List.length_map, length_toList]
  simpa only [card_univ, Fintype.card_fin] using card_le_univ (oddRows m u)

theorem solve_with_preparation {m u : ℕ} (hu : 6 ≤ u) (q : Board (Fin m) (Fin m))
    (validQ : ∀ i j, valid (q i j) = true) :
    ∃ a : Fin m → Fin 12,
      let word := prepare a ++ route (execute (prepare a) q) u
      execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m u := by
  let cost (a : Sparse.Picks m) := ((route (Sparse.sampled q a) u).length : ℝ)
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_expect_le (f := cost) univ_nonempty le_rfl
  refine ⟨a, ?_, ?_⟩
  · rw [execute_append]
    exact execute_route _ _ (execute_valid _ _ validQ)
  · have he : execute (prepare a) q = Sparse.sampled q a := by
      funext i j
      exact Sparse.execute_prepare _ _ _ _
    have hmid : ((rowWord (J := Fin m) false (oddRows m u)).length : ℝ) ≤ m := by
      exact_mod_cast mid_length_le m u
    have hw := mean_widePhase_le hu q validQ
    have h₀ := mean_densePhase_le (by omega : 0 < u) q false 0
    have h₁ := mean_densePhase_le (by omega : 0 < u) q true 1
    have hcost : mean cost ≤ budget m u - 192 * m := by
      unfold cost route budget
      simp only [List.length_append, Nat.cast_add, Finset.expect_add_distrib, Fintype.expect_const]
      linarith only [hw, h₀, h₁, hmid]
    simp only [he, List.length_append, Nat.cast_add]
    have hp : ((prepare a).length : ℝ) ≤ 192 * (m : ℝ) := by exact_mod_cast Sparse.prepare_length a
    linarith only [hp, ha.trans hcost]

end Rubik.Flat.Ternary
