module

public import Rubik.FlatSparseRouting
import Rubik.SparseRowPatterns
import Rubik.SparseRowConcentration
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-! The first two flat-board passes only use one third of the rows in
expectation. Sparse patterns have a small binomial count, and each
remaining column can pay for its own row pattern. -/

@[expose] public section

namespace Rubik.Flat.Sparse

open Finset RectangleStage SparseRowPatterns
local notation "mean" => Finset.expect Finset.univ

private theorem mean_list_le {A T : Type*} [Fintype A] (xs : List T)
    (cost : A → T → ℝ) (bound : T → ℝ) (h : ∀ t ∈ xs, mean (fun a => cost a t) ≤ bound t) :
    mean (fun a => (xs.map (cost a)).sum) ≤ (xs.map bound).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.expect_add_distrib]
    exact add_le_add (h t List.mem_cons_self) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

def wide (u : ℕ) : ℕ := 1087 * u
def dense (u : ℕ) : ℕ := 1000 * u
def limit (u : ℕ) : ℕ := 364 * u

private theorem patterns_bound {m u : ℕ} (rows : Finset (Fin m)) (h : rows.card ≤ wide u) :
    (patternsOn rows (limit u)).card ≤ 2 ^ dense u := by
  calc
    _ ≤ (patterns (wide u) (limit u)).card := by
      rw [patternsOn_card, patterns_card]
      exact sum_le_sum fun i _ => Nat.choose_le_choose i h
    _ ≤ _ := card_le_of_ratio_block_bound 1087 364 1000 723 364 u
      (by decide) (by decide) (by decide) (by decide +kernel)

noncomputable def decay : ℝ := 199 / 200

private theorem tail_bound {r u : ℕ} (hr : r ≤ wide u) :
    (1 + (728 / 723 - 1) * (1 / 3)) ^ r / (728 / 723 : ℝ) ^ limit u ≤ decay ^ u := by
  have hb : (2174 / 2169 : ℝ) ^ 1087 / (728 / 723 : ℝ) ^ 364 ≤ decay := by
    have hc : 2174 ^ 1087 * 723 ^ 364 * 200 ≤ 199 * (2169 ^ 1087 * 728 ^ 364) := by
      decide +kernel
    have hc' : (2174 : ℝ) ^ 1087 * 723 ^ 364 * 200 ≤ 199 * (2169 ^ 1087 * 728 ^ 364) := by
      exact_mod_cast hc
    unfold decay
    rw [div_pow, div_pow, div_div_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0 < (200 : ℝ))).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (2169 : ℝ)^1087)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc'
  calc
    _ ≤ (2174 / 2169 : ℝ) ^ wide u / (728 / 723 : ℝ) ^ limit u := by
      rw [show (1 + (728 / 723 - 1) * (1 / 3) : ℝ) = 2174 / 2169 by norm_num]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ = ((2174 / 2169 : ℝ) ^ 1087 / (728 / 723 : ℝ) ^ 364) ^ u := by
      simp only [wide, limit, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb u

def heavyCols {m : ℕ} (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (k : ℕ) :
    Finset (Fin m) :=
  univ.filter fun j => k < (pattern hit rows j).card

private theorem presentPass_length {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) :
    (presentPass b hit rows).length ≤ m + 2 * rows.card * (univ.image (pattern hit rows)).card := by
  let pats := (univ : Finset (Fin m)).image (pattern hit rows)
  have hc : (∑ r ∈ pats, (columns hit rows univ r).card) = m := by
    simpa [columns] using (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
      (t := pats) (f := pattern hit rows) (fun j hj => mem_image_of_mem _ hj)).symm
  have hr : (∑ r ∈ pats, r.card) ≤ pats.card * rows.card := by
    calc
      _ ≤ ∑ _r ∈ pats, rows.card := sum_le_sum (by
        intro r hr
        obtain ⟨j, _, rfl⟩ := mem_image.mp hr
        exact card_filter_le _ _)
      _ = _ := by simp
  simp only [presentPass, Conjugated.passUsing, List.length_flatMap, sum_map_toList,
    Conjugated.groupWord, List.length_append, rowWord, colWord, List.length_map, length_toList]
  change (∑ r ∈ pats, (r.card + (columns hit rows univ r).card + r.card)) ≤ _
  rw [sum_add_distrib, sum_add_distrib, hc]
  change _ ≤ m + 2 * rows.card * pats.card
  rw [Nat.mul_right_comm, two_mul, Nat.add_mul]
  omega

private theorem present_card_le {m : ℕ} (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (k : ℕ) :
    (univ.image (pattern hit rows)).card ≤
      (patternsOn rows k).card + (heavyCols hit rows k).card := by
  have hsub : univ.image (pattern hit rows) ⊆
      patternsOn rows k ∪ (heavyCols hit rows k).image (pattern hit rows) := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    by_cases h : k < (pattern hit rows j).card
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨pattern_mem_powerset _ _ _, Nat.le_of_not_gt h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

private theorem sparsePass_length {m u : ℕ} (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (h : rows.card ≤ wide u) :
    (presentPass false hit rows).length ≤
      m + 2 * wide u * (2 ^ dense u + (heavyCols hit rows (limit u)).card) := by
  refine (presentPass_length _ _ _).trans ?_
  gcongr
  exact (present_card_le _ _ _).trans (Nat.add_le_add_right (patterns_bound rows h) _)

private theorem densePass_length {m d : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (h : rows.card ≤ d) :
    (presentPass b hit rows).length ≤ m + 2 * d * 2 ^ d := by
  refine (presentPass_length _ _ _).trans ?_
  gcongr
  calc
    _ ≤ rows.powerset.card := card_le_card (by
      intro r hr
      obtain ⟨j, _, rfl⟩ := mem_image.mp hr
      exact pattern_mem_powerset _ _ _)
    _ = 2 ^ rows.card := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

private abbrev Picks (m : ℕ) := Fin m → Fin 12

private def sampled {m : ℕ} (q : Board (Fin m) (Fin m)) (pick : Picks m) :
    Board (Fin m) (Fin m) := fun i j => sample (pick i) (q i j)

theorem mean_over_limit {m : ℕ} (choice : Fin m → Fin 12 → Bool)
    (rows : Finset (Fin m)) (k : ℕ) (p θ : ℝ) (hθ : 1 ≤ θ)
    (hr : ∀ i, ((univ.filter fun a => choice i a).card : ℝ) ≤ p * 12) :
    mean (fun a : Fin m → Fin 12 => if k < (rows.filter fun i => choice i (a i)).card
      then (1 : ℝ) else 0) ≤ (1 + (θ - 1) * p) ^ rows.card / θ ^ k := by
  classical
  let e : Fin rows.card ≃ rows :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm
  let emb : Fin rows.card ↪ Fin m :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let test (i : Fin rows.card) (a : Fin 12) := choice (emb i) a
  have hc (a : Picks m) :
      (rows.filter fun i => choice i (a i)).card =
        rowWeight test (a ∘ emb) := by
    symm
    apply card_nbij emb
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨(e i).property, h⟩
    · exact fun _ _ _ _ he => emb.injective he
    · intro i hi
      have hm := mem_filter.mp hi
      refine ⟨e.symm ⟨i, hm.1⟩, ?_, ?_⟩
      · have he : emb (e.symm ⟨i, hm.1⟩) = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, hm.1⟩)
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        simpa only [test, Function.comp_apply, he] using hm.2
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hm.1⟩)
  simp only [hc, Fintype.expect_eq_sum_div_card, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  apply proportion_heavy_restrict_le emb test k p θ hθ
  intro i
  simpa only [test, Fintype.card_fin, Nat.cast_ofNat] using hr (emb i)

private theorem mean_heavyCol {m u : ℕ} (q : Board (Fin m) (Fin m))
    (validQ : ∀ i j, valid (q i j) = true) (s : Fin 2) (rows : Finset (Fin m))
    (hr : rows.card ≤ wide u) (j : Fin m) :
    mean (fun a : Picks m => if limit u <
      (pattern (hit (sampled q a) (wide u) (dense u) s.castSucc) rows j).card
      then (1 : ℝ) else 0) ≤ decay ^ u := by
  refine (mean_over_limit (fun i a => routeBit s.castSucc
    (label (Conjugated.parity (i.val / wide u))
      (Conjugated.parity (i.val / dense u)) (sample a (q i j)))) rows (limit u) (1 / 3) (728 / 723)
    (by norm_num) ?_).trans (tail_bound hr)
  intro i
  rw [sparse_rate _ _ _ _ (validQ _ _)]
  norm_num

private theorem mean_heavyCols {m u : ℕ} (q : Board (Fin m) (Fin m))
    (validQ : ∀ i j, valid (q i j) = true) (s : Fin 2) (rows : Finset (Fin m))
    (hr : rows.card ≤ wide u) :
    mean (fun a : Picks m => ((heavyCols
      (hit (sampled q a) (wide u) (dense u) s.castSucc) rows (limit u)).card : ℝ)) ≤
      m * decay ^ u := by
  have h := mean_list_le (List.finRange m)
    (fun (a : Picks m) j => if limit u <
      (pattern (hit (sampled q a) (wide u) (dense u) s.castSucc) rows j).card
      then (1 : ℝ) else 0) (fun _ => decay ^ u) (fun j _ => mean_heavyCol q validQ s rows hr j)
  have he (a : Picks m) :
      ((List.finRange m).map (fun j => if limit u <
        (pattern (hit (sampled q a) (wide u) (dense u) s.castSucc) rows j).card
        then (1 : ℝ) else 0)).sum =
        ((heavyCols (hit (sampled q a) (wide u) (dense u) s.castSucc) rows (limit u)).card : ℝ) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, sum_ite]
    simp [heavyCols]
  simpa only [he, List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul] using h

private theorem mean_phase_le {m : ℕ} (b : Bool) (w : ℕ)
    (mask : Picks m → Fin m → Fin m → Bool) (cost : ℝ) (hc : 0 ≤ cost)
    (h : ∀ t, mean (fun a => ((presentPass b (mask a) (stripRows m w t)).length : ℝ)) ≤ cost) :
    mean (fun a => ((phase b (mask a) w).length : ℝ)) ≤ ((m : ℝ) / w + 2) * cost := by
  have hm := mean_list_le (List.range (oddStripCount m w)) _ (fun _ => cost) (fun t _ => h t)
  simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at hm
  have hn : (oddStripCount m w : ℝ) ≤ (m : ℝ) / w + 2 :=
    (by exact_mod_cast (oddStripCount_bounds m w).2 : _ ≤ ((m / w : ℕ) : ℝ) + 2).trans
      (add_le_add_left (Nat.cast_div_le : ((m / w : ℕ) : ℝ) ≤ (m : ℝ) / w) 2)
  exact (by simpa only [phase, passPrefix, List.length_flatMap, Nat.cast_list_sum,
    List.map_map, Function.comp_def] using hm : _ ≤ (oddStripCount m w : ℝ) * cost).trans
      (mul_le_mul_of_nonneg_right hn hc)

private theorem mean_sparsePhase_le {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (validQ : ∀ i j, valid (q i j) = true) (s : Fin 2) :
    mean (fun a : Picks m => ((phase false
      (hit (sampled q a) (wide u) (dense u) s.castSucc) (wide u)).length : ℝ)) ≤
      ((m : ℝ) / wide u + 2) * (m + 2 * wide u * ((2 : ℝ) ^ dense u + m * decay ^ u)) := by
  apply mean_phase_le _ _ _ _ (by unfold decay; positivity)
  intro t
  let rows := stripRows m (wide u) t
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide; positivity)
  refine (Finset.expect_le_expect (g := fun a => (m : ℝ) + 2 * wide u * ((2 : ℝ) ^ dense u +
    (heavyCols (hit (sampled q a) (wide u) (dense u) s.castSucc) rows (limit u)).card)) ?_).trans ?_
  · intro a _
    exact_mod_cast sparsePass_length _ rows hr
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_add_distrib, Fintype.expect_const]
  gcongr
  exact mean_heavyCols q validQ s rows hr

private theorem mean_densePhase_le {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m)) :
    mean (fun a : Picks m => ((phase true
      (hit (sampled q a) (wide u) (dense u) 2) (dense u)).length : ℝ)) ≤
      ((m : ℝ) / dense u + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
  apply mean_phase_le _ _ _ _ (by positivity)
  intro t
  refine (Finset.expect_le_expect (g := fun _ : Picks m => (m : ℝ) +
    2 * dense u * (2 : ℝ) ^ dense u) ?_).trans_eq (Fintype.expect_const _)
  intro a _
  exact_mod_cast densePass_length true _ _ (stripRows_card_le m (dense u) t (by unfold dense; positivity))

/-- An upper bound from the widths of the three passes and the expected
number of exceptional columns per wide strip. -/
noncomputable def passBudget (m w d : ℕ) (overweight : ℝ) : ℝ :=
  192 * m + 2 * ((m : ℝ) / w + 2) * (m + 2 * w * ((2 : ℝ) ^ d + overweight)) +
    ((m : ℝ) / d + 2) * (m + 2 * d * (2 : ℝ) ^ d)

noncomputable def budget (m u : ℕ) : ℝ :=
  passBudget m (wide u) (dense u) (m * decay ^ u)

/-- A finite bound on any board made up of valid four-cell orbits. The
same word construction will be lifted to the odd board. -/
theorem solve_with_preparation {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (validQ : ∀ i j, valid (q i j) = true) :
    ∃ a : Fin m → Fin 12,
      let word := prepare a ++ route (execute (prepare a) q) (wide u) (dense u)
      execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m u := by
  let cost (a : Picks m) := ((route (sampled q a) (wide u) (dense u)).length : ℝ)
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_expect_le (f := cost) univ_nonempty le_rfl
  refine ⟨a, ?_, ?_⟩
  · rw [execute_append]
    exact execute_route _ _ _ (execute_valid _ _ validQ)
  · have he : execute (prepare a) q = sampled q a := by
      funext i j
      exact execute_prepare _ _ _ _
    have havg := add_le_add (add_le_add (mean_sparsePhase_le hu q validQ 0)
      (mean_sparsePhase_le hu q validQ 1)) (mean_densePhase_le hu q)
    have hcost : mean cost ≤ 2 * ((m : ℝ) / wide u + 2) *
        (m + 2 * wide u * ((2 : ℝ) ^ dense u + m * decay ^ u)) +
        ((m : ℝ) / dense u + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
      unfold cost route
      simp only [List.length_append, Nat.cast_add, Finset.expect_add_distrib]
      rw [show (0 : Fin 2).castSucc = (0 : Fin 3) by decide,
        show (1 : Fin 2).castSucc = (1 : Fin 3) by decide] at havg
      linear_combination havg
    simp only [he, List.length_append, Nat.cast_add]
    have hp : ((prepare a).length : ℝ) ≤ 192 * (m : ℝ) := by
      exact_mod_cast prepare_length a
    unfold budget passBudget
    linarith only [hp, ha.trans hcost]

end Rubik.Flat.Sparse
