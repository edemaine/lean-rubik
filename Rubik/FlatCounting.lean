module

public import Rubik.FlatBound
public import Rubik.Counting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Count the independent six-state orbits of an even flat cube. -/

@[expose] public section

namespace Rubik.Flat

abbrev ValidOrbit := {q : Orbit // valid q = true}

abbrev ValidBoard (m : ℕ) := Fin m → Fin m → ValidOrbit

theorem validOrbit_card : Fintype.card ValidOrbit = 6 := by decide

theorem validBoard_card (m : ℕ) : Fintype.card (ValidBoard m) = 6 ^ (m ^ 2) := by
  simp [Fintype.card_pi, Finset.prod_const, validOrbit_card, ← pow_mul, pow_two]

def flatMoveEquiv (I J : Type*) : Move I J ≃ ((I × Bool) ⊕ (J × Bool)) ⊕ Unit where
  toFun
    | .row i b => .inl (.inl (i, b))
    | .col j b => .inl (.inr (j, b))
    | .face => .inr ()
  invFun
    | .inl (.inl (i, b)) => .row i b
    | .inl (.inr (j, b)) => .col j b
    | .inr _ => .face
  left_inv t := by cases t <;> rfl
  right_inv t := by
    rcases t with ⟨⟨i, b⟩ | ⟨j, b⟩⟩ | ⟨⟩ <;> rfl

instance flatMoveFintype (I J : Type*) [Fintype I] [Fintype J] : Fintype (Move I J) :=
  Fintype.ofEquiv _ (flatMoveEquiv I J).symm

theorem flatMove_card (m : ℕ) : Fintype.card (Move (Fin m) (Fin m)) = 4 * m + 1 := by
  rw [Fintype.card_congr (flatMoveEquiv (Fin m) (Fin m))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  omega

private theorem face_face (v : Orbit) : face (face v) = v := by
  suffices h : ∀ v : Orbit, face (face v) = v by exact h v
  decide

theorem applyMove_involutive {I J : Type*} [DecidableEq I] [DecidableEq J] (t : Move I J)
    (q : Board I J) : applyMove t (applyMove t q) = q := by
  funext i j
  cases t with
  | row r b => by_cases h : i = r <;> simp [applyMove, h]
  | col c b => by_cases h : j = c <;> simp [applyMove, h]
  | face => exact face_face _

theorem execute_reverse {I J : Type*} [DecidableEq I] [DecidableEq J]
    (w : List (Move I J)) (q : Board I J) : execute w.reverse (execute w q) = q := by
  induction w generalizing q with
  | nil => rfl
  | cons t w ih =>
    rw [List.reverse_cons, execute_append]
    change applyMove t (execute w.reverse (execute w (applyMove t q))) = q
    rw [ih, applyMove_involutive]

theorem validBoard_reachable {m : ℕ} (q : ValidBoard m) :
    ∃ w : List (Move (Fin m) (Fin m)), execute w (fun _ _ => solved) = fun i j => (q i j).val := by
  obtain ⟨w, hw, _⟩ := flat_solve (fun i j => (q i j).val) 1 Nat.one_pos (fun i j => (q i j).property)
  refine ⟨w.reverse, ?_⟩
  rw [← hw, execute_reverse]

/-- Every uniform distance bound on the even flat board obeys the counting
lower bound, with one padding symbol for words shorter than the bound. -/
theorem flat_distance_counting (m L : ℕ)
    (hsolve : ∀ scramble : List (Move (Fin m) (Fin m)), ∃ w : List (Move (Fin m) (Fin m)),
      w.length ≤ L ∧ execute w (execute scramble (fun _ _ => solved)) = (fun _ _ => solved)) :
    6 ^ (m ^ 2) ≤ (4 * m + 2) ^ L := by
  classical
  have hshort (q : ValidBoard m) :
      ∃ w : List (Move (Fin m) (Fin m)), w.length ≤ L ∧
        execute w (fun _ _ => solved) = fun i j => (q i j).val := by
    obtain ⟨s, hs⟩ := validBoard_reachable q
    obtain ⟨w, hw, he⟩ := hsolve s
    rw [hs] at he
    exact ⟨w.reverse, by simpa, by rw [← he, execute_reverse]⟩
  let word (q : ValidBoard m) := (hshort q).choose
  have hinj : Function.Injective word := by
    intro a b hab
    have h := (hshort a).choose_spec.2.symm.trans
      ((congrArg (fun w => execute w (fun _ _ => solved)) hab).trans (hshort b).choose_spec.2)
    funext i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  have h := card_le_of_short_words L word hinj (fun q => (hshort q).choose_spec.1)
  rw [validBoard_card, flatMove_card] at h
  exact h

noncomputable def flatCountingConstant : ℝ := lg 6 / 4

theorem flat_coefficient_ratio_lt : (3 / 2 : ℝ) / flatCountingConstant < 2322 / 1000 := by
  have hp : (2 : ℝ) ^ (1000 : ℕ) < (6 : ℝ) ^ (387 : ℕ) := by
    rw [show (1000 : ℕ) = 10 * 100 by decide, pow_mul,
      show (387 : ℕ) = 9 * 43 by decide, pow_mul]
    norm_num
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  norm_num at hlog
  have hlow : (1000 / 1548 : ℝ) < flatCountingConstant := by
    unfold flatCountingConstant lg
    linarith
  apply (div_lt_iff₀ (show 0 < flatCountingConstant by linarith)).mpr
  linarith


open Filter
open scoped Topology

private theorem flat_log_ratio :
    Tendsto (fun x : ℝ => lg (4 * x + 2) / lg (2 * x)) atTop (𝓝 1) := by
  have hscale : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).mpr tendsto_id
  have hlog : Tendsto (fun x : ℝ => lg (2 * x)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp hscale
  have hi : Tendsto (fun x : ℝ => (lg (2 * x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hup : Tendsto (fun x : ℝ => 1 + lg 3 * (lg (2 * x))⁻¹) atTop (𝓝 1) := by
    simpa using (hi.const_mul (lg 3)).const_add (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpos : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
    apply (le_div_iff₀ hpos).mpr
    rw [one_mul]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpos : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ lg (3 * (2 * x)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = lg 3 + lg (2 * x) := Real.logb_mul (by norm_num) (by linarith)
      _ = _ := by field_simp; ring

/-- Any eventual uniform move bound on the even flat cube has leading
coefficient at least lg(6)/4. -/
theorem flat_asymptotic_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ,
      (∀ scramble : List (Move (Fin m) (Fin m)), ∃ w : List (Move (Fin m) (Fin m)),
        w.length ≤ L ∧ execute w (execute scramble (fun _ _ => solved)) = (fun _ _ => solved)) →
      flatCountingConstant - ε ≤ (L : ℝ) * lg (2 * (m : ℝ)) / (2 * (m : ℝ)) ^ 2 := by
  have hlim : Tendsto (fun x : ℝ => flatCountingConstant / (lg (4 * x + 2) / lg (2 * x)))
      atTop (𝓝 flatCountingConstant) := by
    change Tendsto ((fun _ : ℝ => flatCountingConstant) / (fun x => lg (4 * x + 2) / lg (2 * x)))
      atTop (𝓝 flatCountingConstant)
    simpa only [div_one] using tendsto_const_nhds.div flat_log_ratio (by norm_num : (1 : ℝ) ≠ 0)
  have ht := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_order.mp hlim).1 (flatCountingConstant - ε) (by linarith))
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with m hm hsmall
  intro L hL
  have hpow : (6 : ℝ) ^ (m ^ 2 : ℕ) ≤ (4 * (m : ℝ) + 2) ^ L := by
    exact_mod_cast flat_distance_counting m L hL
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow] at hle
  push_cast at hle
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hsmall
  have hpos : 0 < lg (2 * (m : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  have htop : 0 < lg (4 * (m : ℝ) + 2) := Real.logb_pos (by norm_num) (by linarith)
  have hs : 0 < (2 * (m : ℝ)) ^ 2 := by positivity
  refine hm.le.trans ?_
  calc
    _ = (((m : ℝ) ^ 2 * lg 6) / lg (4 * (m : ℝ) + 2)) * lg (2 * (m : ℝ)) /
        (2 * (m : ℝ)) ^ 2 := by unfold flatCountingConstant; field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs.le
      apply mul_le_mul_of_nonneg_right _ hpos.le
      exact (div_le_iff₀ htop).mpr hle

end Rubik.Flat
