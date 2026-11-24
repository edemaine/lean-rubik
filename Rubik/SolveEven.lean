module

public import Rubik.SortedCenterPlan
import Mathlib.Tactic

/-! An executable solver from a scramble word, with the 30.5 move bound. -/

@[expose] public section

namespace Rubik.Cube

open Filter

def widthBudget (m w : ℕ) : ℕ :=
  (m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)

def chooseWidth (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | w :: rest =>
    let next := chooseWidth m rest
    if 0 < w ∧ widthBudget m w ≤ widthBudget m next then w else next

theorem chooseWidth_spec (m : ℕ) (widths : List ℕ) :
    0 < chooseWidth m widths ∧
      ∀ w ∈ widths, 0 < w → widthBudget m (chooseWidth m widths) ≤ widthBudget m w := by
  induction widths with
  | nil => simp [chooseWidth]
  | cons a rest ih =>
    by_cases h : 0 < a ∧ widthBudget m a ≤ widthBudget m (chooseWidth m rest)
    · simp only [chooseWidth, ite_eq_left h, List.mem_cons]
      refine ⟨h.1, ?_⟩
      rintro w (rfl | hw) hpos
      · rfl
      · exact h.2.trans (ih.2 w hw hpos)
    · simp only [chooseWidth, ite_eq_right h, List.mem_cons]
      refine ⟨ih.1, ?_⟩
      rintro w (rfl | hw) hpos
      · exact Nat.le_of_lt (Nat.lt_of_not_ge fun ht => h ⟨hpos, ht⟩)
      · exact ih.2 w hw hpos

def solverWidth (m : ℕ) : ℕ :=
  chooseWidth m (List.range (Nat.log2 (m + 1) + 2))

theorem solverWidth_pos (m : ℕ) : 0 < solverWidth m :=
  (chooseWidth_spec m _).1

/-- Given a word describing the scramble, emit a solution in the slice-turn metric. -/
def solveEven {m : ℕ} (scramble : List (Move m)) : List (Move m) :=
  if m = 0 then undo inverse scramble
  else
    let pre := exceptionalPrep scramble
    pre ++ permnet61SortedPlan (solverWidth m) (execute (scramble ++ pre) solved)

theorem solveEven_correct {m : ℕ} (scramble : List (Move m)) :
    Solves (solveEven scramble) (execute scramble solved) := by
  change execute (solveEven scramble) (execute scramble solved) = solved
  have hcat (u v : List (Move m)) (q : State m) :
      execute (u ++ v) q = execute v (execute u q) :=
    (centerGrid m faceIndex).execute_append u v q
  by_cases hm : m = 0
  · rw [solveEven, ite_eq_left hm, ← hcat]
    rw [execute, eval_append, eval_undo _ _ inverse_perm, inv_mul_cancel]
    rfl
  · rw [solveEven, ite_eq_right hm]
    let pre := exceptionalPrep scramble
    let q := execute (scramble ++ pre) solved
    let main := permnet61SortedPlan (solverWidth m) q
    change execute (pre ++ main) (execute scramble solved) = solved
    rw [hcat, ← hcat scramble pre]
    funext p
    have h := permnet61SortedPlan_correct (solverWidth_pos m) (scramble ++ pre) p
    rcases sticker_covered (Nat.pos_of_ne_zero hm) p with hdepth | horbit
    · rw [h.1 hdepth, hcat]
      obtain ⟨i, hi⟩ := hdepth
      exact (exceptionalPrep_spec scramble).2 i p hi
    · exact h.2 horbit

private theorem solverWidth_budget (m : ℕ) (w : ℕ) (hw : 0 < w)
    (hcap : w ≤ Nat.log2 (m + 1) + 1) :
    widthBudget m (solverWidth m) ≤ widthBudget (m + 1) w := by
  have hmem : w ∈ List.range (Nat.log2 (m + 1) + 2) := List.mem_range.mpr (by omega)
  refine ((chooseWidth_spec m _).2 w hmem hw).trans ?_
  unfold widthBudget
  gcongr <;> omega

/-- The executable solver has the leading constant 30.5 for even sides. -/
theorem solveEven_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ((solveEven scramble).length : ℝ) ≤ (61 / 2 + ε) *
        (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (stageBudget_eventually 61 30 48 2 (ε / 2) (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (linear_negligible exceptionalConstant (ε / 2) (by linarith))
  obtain ⟨D, hD⟩ := eventually_atTop.mp stripWidth_le_lg
  refine eventually_atTop.mpr ⟨max (max 1 (max N K)) ⌈D⌉₊, ?_⟩
  intro m hm scramble
  have hpos : m ≠ 0 := by omega
  have hd : D ≤ (m : ℝ) + 1 := by
    have hle : (⌈D⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈D⌉₊ ≤ m by omega)
    linarith [Nat.le_ceil D]
  let w := stripWidth ((m + 1 : ℕ) : ℝ)
  obtain ⟨hw, hbound⟩ := hN (m + 1) (by omega)
  have hcap : w ≤ Nat.log2 (m + 1) + 1 := by
    have he : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    have ht : (w : ℝ) ≤ lg ((m + 1 : ℕ) : ℝ) := by simpa only [w, he] using hD _ hd
    have hn := Nat.le_floor ht
    have hf : ⌊lg ((m + 1 : ℕ) : ℝ)⌋₊ = Nat.log2 (m + 1) :=
      (Real.natFloor_logb_natCast 2 (m + 1)).trans Nat.log2_eq_log_two.symm
    rw [hf] at hn
    omega
  let pre := exceptionalPrep scramble
  let q := execute (scramble ++ pre) solved
  let main := permnet61SortedPlan (solverWidth m) q
  have hb : main.length ≤ 61 * widthBudget (m + 1) w :=
    (permnet61SortedPlan_length q).trans
      (Nat.mul_le_mul_left 61 (solverWidth_budget m w hw hcap))
  have hmain : (main.length : ℝ) ≤ (61 / 2 + ε / 2) *
      (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
    refine (Nat.cast_le.mpr hb).trans ?_
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hbound
    have he : w = stripWidth ((m : ℝ) + 1) := by simp [w]
    rw [he]
    convert hbound using 1
    unfold widthBudget
    ring
  have hp : (pre.length : ℝ) ≤ (ε / 2) *
      (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
    (Nat.cast_le.mpr (exceptionalPrep_spec scramble).1).trans (by simpa using hK (m + 1) (by omega))
  rw [solveEven, ite_eq_right hpos, List.length_append, Nat.cast_add]
  exact (add_le_add hp hmain).trans_eq (by ring)

end Rubik.Cube
