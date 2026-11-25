module

public import Rubik.OddWholeCube
public import Rubik.Approximation
import Mathlib.Tactic

/-! Almost every odd-cube state has the same asymptotic counting lower bound.
The even cube obtained by deleting the middle planes supplies the independent
center arrangements used in the count. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Filter
open scoped Topology

/-- The side length including the central slice. -/
def side (m : ℝ) : ℝ := Cube.side m + 1

def Within {m : ℕ} (radius : ℕ) (q : State m) : Prop :=
  ∃ w : List (Move m), w.length ≤ radius ∧ execute w solved = q

abbrev ReachableState (m : ℕ) := {q : State m // ∃ w, execute w solved = q}

noncomputable def shortFraction (m radius : ℕ) : ℝ :=
  (Nat.card {q : State m // Within radius q} : ℝ) / Nat.card (ReachableState m)

private theorem card_move_alphabet (m : ℕ) :
    Fintype.card (Move m) = 9 * (2 * (m + 1) + 1) := by
  have ha : Fintype.card Axis = 3 := by decide
  have hb : Fintype.card Angle = 3 := by decide
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool, ha, hb]
  omega

theorem ball_card_le (m radius : ℕ) :
    Nat.card {q : State m // Within radius q} ≤ (9 * (2 * (m + 1) + 1) + 1) ^ radius := by
  classical
  let := Fintype.ofFinite {q : State m // Within radius q}
  let word (q : {q : State m // Within radius q}) := q.property.choose
  have hlen (q : {q : State m // Within radius q}) : (word q).length ≤ radius := q.property.choose_spec.1
  have hinj : Function.Injective word := by
    intro q r h
    apply Subtype.ext
    exact q.property.choose_spec.2.symm.trans
      ((congrArg (fun w => execute w solved) h).trans r.property.choose_spec.2)
  rw [Nat.card_eq_fintype_card, ← card_move_alphabet m]
  exact card_le_of_short_words radius word hinj hlen

/-- Deleting the middle planes maps reachable odd states onto reachable even states. -/
theorem card_reachable_ge (m : ℕ) :
    orbitColorCount ^ (m ^ 2 - m) ≤ Nat.card (ReachableState m) := by
  let f (q : ReachableState m) : Cube.ReachableState m :=
    ⟨restrict q.val, by
      obtain ⟨w, hw⟩ := q.property
      exact ⟨w.flatMap projectMove, by rw [← hw, restrict_execute]; rfl⟩⟩
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨w, hw⟩ := q.property
    refine ⟨⟨execute (w.map includeMove) solved, w.map includeMove, rfl⟩, Subtype.ext ?_⟩
    change restrict (execute (w.map includeMove) solved) = q.val
    rw [restrict_execute, show restrict solved = Cube.solved from rfl]
    simpa [List.flatMap_map, includeMove, projectMove, Function.comp_def] using hw
  exact (Cube.card_reachable_ge m).trans (Nat.card_le_card_of_surjective f hsurj)

theorem lower_bound_almost_all (ε : ℝ) (hε : 0 < ε) (radius : ℕ → ℕ)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * side m ^ 2 / lg (side m)) :
    Tendsto (fun m => shortFraction m (radius m)) atTop (𝓝 0) := by
  unfold shortFraction
  refine Cube.lower_bound_of_counts (Cube.side_add_atTop 1) (Cube.orbit_count_rate 1 (by norm_num))
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_) ε hε hRadius
  · simpa [side, Cube.side, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le.mpr (ball_card_le m (radius m)) : (Nat.card {q : State m // Within (radius m) q} : ℝ) ≤
        (((9 * (2 * (m + 1) + 1) + 1) ^ radius m : ℕ) : ℝ))
  · exact_mod_cast card_reachable_ge m

private theorem scramble_of_solution {m : ℕ} {q : State m} {word : List (Move m)}
    (h : execute word q = solved) : execute (undo inverse word) solved = q := by
  rw [← h]
  funext s
  simp only [execute, Function.comp_apply, eval_undo _ _ inverse_perm]
  exact congrArg q ((eval permutation word).symm_apply_apply s)

theorem approximation_almost_all_of_ratio (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), execute word q.val = solved ∧
          ∀ other : List (Move m), execute other q.val = solved →
            (word.length : ℝ) ≤ ratio * other.length := by
  obtain ⟨ε, hε, hratio, hc, hcompare⟩ := Cube.approximation_slack_of_ratio ratio hRatio
  let cutoff (m : ℕ) : ℕ := ⌊(cubeCountingConstant - ε) * side m ^ 2 / lg (side m)⌋₊
  have hlog (m : ℕ) : 0 < lg (side m) := by
    apply Real.logb_pos (by norm_num)
    unfold side Cube.side
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfloor (m : ℕ) : (cutoff m : ℝ) ≤ (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) :=
    Nat.floor_le (div_nonneg (mul_nonneg hc (sq_nonneg _)) (hlog m).le)
  refine ⟨cutoff, lower_bound_almost_all ε hε cutoff (Eventually.of_forall hfloor), ?_⟩
  filter_upwards [odd_cube_upper ε hε] with m hm
  intro q hq
  obtain ⟨scramble, hs⟩ := q.property
  obtain ⟨word, hsolve, hlen⟩ := hm scramble
  refine ⟨word, hs ▸ hsolve, ?_⟩
  intro other hother
  have hb : (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) < (other.length : ℝ) := by
    by_contra! hle
    exact hq ⟨undo inverse other, by rw [undo_length]; exact Nat.le_floor hle, scramble_of_solution hother⟩
  calc
    (word.length : ℝ) ≤ (61 / 2 + ε) * side m ^ 2 / lg (side m) := hlen
    _ ≤ (ratio * (cubeCountingConstant - ε)) * side m ^ 2 / lg (side m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcompare (sq_nonneg _)) (hlog m).le
    _ ≤ ratio * other.length := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb.le hratio.le

/-- The factor 2.37 holds outside a vanishing fraction of reachable odd-cube states. -/
theorem approximation_almost_all :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), execute word q.val = solved ∧
          ∀ other : List (Move m), execute other q.val = solved →
            (word.length : ℝ) ≤ (237 / 100 : ℝ) * other.length :=
  approximation_almost_all_of_ratio _ coefficient_ratio_lt

end Rubik.Cube.Odd
