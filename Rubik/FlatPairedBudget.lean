module

public import Rubik.FlatPairedRouting
public import Rubik.FlatSparseBudget
import all Rubik.FlatSparseBudget
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-! Count the patterns emitted by the paired passes. Columns with
too many specified rows on either half are charged individually. -/

@[expose] public section

namespace Rubik.Flat.Paired

open Finset RectangleStage
open Sparse (phase presentPass prepare prepare_length)
local notation "mean" => Finset.expect Finset.univ

private theorem half_card {m u t : ℕ} (hu : 0 < u) (b : Bool) :
    (halfRows m u t b).card ≤ halfWidth u :=
  stripRows_card_le _ _ _ (by unfold halfWidth; positivity)

private theorem palette_overhead {u : ℕ} (hu : 15 ≤ u) : 2 * halfWidth u + 1 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    calc
      _ ≤ 2 * (2 * halfWidth u + 1) := by unfold halfWidth; omega
      _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

private theorem regular_patterns {m u : ℕ} (hu : 15 ≤ u) (q : Board (Fin m) (Fin m))
    (s : Bool) (t : ℕ) :
    ((univ.filter (goodCol q u t)).image (pattern (mask q u s) (stripRows m (wide u) t))).card ≤
      2 ^ dense u := by
  let a := halfRows m u t (!s)
  let b := halfRows m u t s
  let P : Finset (Finset (Fin m)) := palette u t (!s)
  let allowed := (P ×ˢ b.powerset).image fun x => x.1 ∪ x.2
  have hab : a ∪ b = stripRows m (wide u) t := by
    cases s
    · exact (union_comm _ _).trans (halves_union m u t)
    · exact halves_union m u t
  have ha : a.card ≤ halfWidth u := half_card (by omega) _
  have hb : b.card ≤ halfWidth u := half_card (by omega) _
  calc
    _ ≤ allowed.card := by
      apply card_le_card
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      have hg := (mem_filter.mp hj).2
      let p := pattern (mask q u s) (stripRows m (wide u) t) j
      have hm : p ∩ a = answer q u t (!s) j := by
        ext i
        have hs : answer q u t (!s) j ⊆ a :=
          mem_powerset.mp ((palette_spec u t (!s)).1 (answer_mem q u t (!s) j hg))
        by_cases hi : i ∈ a
        · have hr : i ∈ stripRows m (wide u) t := hab ▸ mem_union_left b hi
          simp [p, pattern, hi, hr, mask_on_half q u t s i j hg hi]
        · have hn : i ∉ answer q u t (!s) j := fun hm => hi (hs hm)
          simp [hi, hn]
      have hp : (p ∩ a) ∪ (p ∩ b) = p := by
        rw [← inter_union_distrib_left, hab]
        exact inter_eq_left.mpr (filter_subset _ _)
      exact mem_image.mpr ⟨(p ∩ a, p ∩ b),
        mem_product.mpr ⟨hm ▸ answer_mem q u t (!s) j hg, mem_powerset.mpr inter_subset_right⟩, hp⟩
    _ ≤ (P ×ˢ b.powerset).card := card_image_le
    _ = P.card * 2 ^ b.card := by rw [card_product, card_powerset]
    _ ≤ (2 ^ limit u * (2 * halfWidth u + 1)) * 2 ^ halfWidth u := by
      refine Nat.mul_le_mul ((palette_spec u t (!s)).2.1.trans ?_)
        (Nat.pow_le_pow_right (by decide) hb)
      gcongr
    _ ≤ (2 ^ limit u * 2 ^ u) * 2 ^ halfWidth u := by gcongr; exact palette_overhead hu
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; unfold limit halfWidth dense; omega

def badCols {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) : Finset (Fin m) :=
  univ.filter fun j => ¬goodCol q u t j

private theorem pairedPass_length {m u : ℕ} (hu : 15 ≤ u) (q : Board (Fin m) (Fin m))
    (s : Bool) (t : ℕ) :
    (presentPass false (mask q u s) (stripRows m (wide u) t)).length ≤
      m + 2 * wide u * (2 ^ dense u + (badCols q u t).card) := by
  let rows := stripRows m (wide u) t
  let pat := pattern (mask q u s) rows
  have hr : rows.card ≤ wide u := stripRows_card_le _ _ _ (by unfold wide halfWidth; positivity)
  refine (Sparse.presentPass_length _ _ _).trans ?_
  gcongr
  have hsub : univ.image pat ⊆
      (univ.filter (goodCol q u t)).image pat ∪ (badCols q u t).image pat := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    by_cases hg : goodCol q u t j
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hg⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hg⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (regular_patterns hu q s t) card_image_le))

noncomputable def decay : ℝ := 1999 / 2000

private theorem tail_bound {r u : ℕ} (hr : r ≤ halfWidth u) :
    (1 + (200 / 199 - 1) * (2 / 3)) ^ r / (200 / 199 : ℝ) ^ limit u ≤ decay ^ u := by
  have hb : (599 / 597 : ℝ) ^ 599 / (200 / 199 : ℝ) ^ 400 ≤ decay := by
    have h : 599 ^ 599 * 199 ^ 400 * 2000 ≤ 1999 * (597 ^ 599 * 200 ^ 400) := by decide +kernel
    have hc : (599 : ℝ) ^ 599 * 199 ^ 400 * 2000 ≤ 1999 * (597 ^ 599 * 200 ^ 400) := by
      exact_mod_cast h
    unfold decay
    rw [div_pow, div_pow, div_div_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0 < (2000 : ℝ))).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (597 : ℝ) ^ 599)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc
  calc
    _ ≤ (599 / 597 : ℝ) ^ halfWidth u / (200 / 199 : ℝ) ^ limit u := by
      rw [show (1 + (200 / 199 - 1) * (2 / 3) : ℝ) = 599 / 597 by norm_num]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ = ((599 / 597 : ℝ) ^ 599 / (200 / 199 : ℝ) ^ 400) ^ u := by
      simp only [halfWidth, limit, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb u

private theorem mean_overweight {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (t : ℕ) (b : Bool) :
    mean (fun a : Sparse.Picks m => ((Sparse.heavyCols (forced (Sparse.sampled q a) u)
      (halfRows m u t b) (limit u)).card : ℝ)) ≤ m * decay ^ u := by
  let rows := halfRows m u t b
  have hone (j : Fin m) : mean (fun a : Sparse.Picks m => if limit u <
      (pattern (forced (Sparse.sampled q a) u) rows j).card then (1 : ℝ) else 0) ≤ decay ^ u := by
    refine (Sparse.mean_over_limit (fun i a =>
      let k := Sparse.label (Conjugated.parity (i.val / wide u))
        (Conjugated.parity (i.val / dense u)) (Sparse.sample a (q i j))
      Sparse.routeBit 0 k || Sparse.routeBit 1 k) rows (limit u) (2 / 3) (200 / 199)
      (by norm_num) ?_).trans (tail_bound (half_card hu b))
    intro i
    dsimp only
    rw [forced_rate _ _ _ (h i j)]
    norm_num
  have havg := Sparse.mean_list_le (List.finRange m)
    (fun (a : Sparse.Picks m) j => if limit u <
      (pattern (forced (Sparse.sampled q a) u) rows j).card then (1 : ℝ) else 0)
    (fun _ => decay ^ u) (fun j _ => hone j)
  have he (a : Sparse.Picks m) :
      ((List.finRange m).map (fun j => if limit u <
        (pattern (forced (Sparse.sampled q a) u) rows j).card then (1 : ℝ) else 0)).sum =
        ((Sparse.heavyCols (forced (Sparse.sampled q a) u) rows (limit u)).card : ℝ) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, sum_ite]
    simp [Sparse.heavyCols]
  simpa only [he, List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul] using havg

private theorem mean_badCols {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (t : ℕ) :
    mean (fun a : Sparse.Picks m => ((badCols (Sparse.sampled q a) u t).card : ℝ)) ≤
      2 * m * decay ^ u := by
  let cols (a : Sparse.Picks m) (b : Bool) :=
    Sparse.heavyCols (forced (Sparse.sampled q a) u) (halfRows m u t b) (limit u)
  have he (a : Sparse.Picks m) : badCols (Sparse.sampled q a) u t = cols a false ∪ cols a true := by
    ext j
    simp only [badCols, goodCol, cols, Sparse.heavyCols, mem_filter, mem_univ, true_and,
      mem_union, not_and_or, not_le]
  refine (Finset.expect_le_expect (g := fun a => (cols a false).card + ((cols a true).card : ℝ))
    (fun a _ => ?_)).trans ?_
  · rw [he]
    exact_mod_cast card_union_le _ _
  rw [Finset.expect_add_distrib]
  linarith only [mean_overweight hu q h t false, mean_overweight hu q h t true]

private theorem mean_pairedPhase_le {m u : ℕ} (hu : 15 ≤ u) (q : Board (Fin m) (Fin m))
    (h : ∀ i j, valid (q i j) = true) (s : Bool) :
    mean (fun a : Sparse.Picks m => ((phase false (mask (Sparse.sampled q a) u s) (wide u)).length : ℝ)) ≤
      (m / (wide u : ℝ) + 2) * (m + 2 * wide u * ((2 : ℝ) ^ dense u + 2 * m * decay ^ u)) := by
  apply Sparse.mean_phase_le _ _ _ _ (by unfold decay; positivity)
  intro t
  refine (Finset.expect_le_expect (g := fun a => (m : ℝ) + 2 * wide u *
    ((2 : ℝ) ^ dense u + (badCols (Sparse.sampled q a) u t).card))
    (fun a _ => ?_)).trans ?_
  · exact_mod_cast pairedPass_length hu (Sparse.sampled q a) s t
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_add_distrib, Fintype.expect_const]
  gcongr
  exact mean_badCols (by omega) q h t

private theorem mean_densePhase_le {m u : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m)) :
    mean (fun a : Sparse.Picks m => ((phase true
      (Sparse.hit (Sparse.sampled q a) (wide u) (dense u) 2) (dense u)).length : ℝ)) ≤
      (m / (dense u : ℝ) + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
  apply Sparse.mean_phase_le _ _ _ _ (by positivity)
  intro t
  refine (Finset.expect_le_expect (g := fun _ : Sparse.Picks m => (m : ℝ) +
    2 * dense u * (2 : ℝ) ^ dense u) ?_).trans_eq (Fintype.expect_const _)
  intro a _
  exact_mod_cast Sparse.densePass_length true _ _
    (stripRows_card_le m (dense u) t (by unfold dense; positivity))

noncomputable def budget (m u : ℕ) : ℝ :=
  Sparse.passBudget m (wide u) (dense u) (2 * m * decay ^ u)

/-- A finite move bound on boards consisting of valid four-cell orbits. -/
theorem solve_with_preparation {m u : ℕ} (hu : 15 ≤ u) (q : Board (Fin m) (Fin m))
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
    have havg := add_le_add (add_le_add (mean_pairedPhase_le hu q validQ false)
      (mean_pairedPhase_le hu q validQ true)) (mean_densePhase_le (by omega : 0 < u) q)
    have hcost : mean cost ≤ 2 * (m / (wide u : ℝ) + 2) *
        (m + 2 * wide u * ((2 : ℝ) ^ dense u + 2 * m * decay ^ u)) +
        (m / (dense u : ℝ) + 2) * (m + 2 * dense u * (2 : ℝ) ^ dense u) := by
      unfold cost route
      simp only [List.length_append, Nat.cast_add, Finset.expect_add_distrib]
      linear_combination havg
    simp only [he, List.length_append, Nat.cast_add]
    have hp : ((prepare a).length : ℝ) ≤ 192 * (m : ℝ) := by exact_mod_cast prepare_length a
    unfold budget Sparse.passBudget
    linarith only [hp, ha.trans hcost]

end Rubik.Flat.Paired
