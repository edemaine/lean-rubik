module

public import Rubik.EvenFinite
public import Rubik.CompactCenter
public meta import Rubik.CompactCenter
public meta import Rubik.WingBudget
import Mathlib.Tactic

/-! Table C.1 of arXiv:2611.11018. The center column is taken from the
brobdicube planner. The wing and total columns are checked here. -/

@[expose] public section

namespace Rubik.Cube

structure FiniteBoundRow where
  side : ℕ
  centers : ℕ
  wings : ℕ
  total : ℕ

def discreteBounds : List FiniteBoundRow := [
  ⟨4, 552, 157, 729⟩,
  ⟨6, 1356, 314, 1690⟩,
  ⟨8, 2428, 471, 2919⟩,
  ⟨10, 3768, 628, 4416⟩,
  ⟨12, 5108, 785, 5913⟩,
  ⟨14, 6448, 942, 7410⟩,
  ⟨16, 8175, 1099, 9294⟩,
  ⟨18, 9638, 1256, 10914⟩,
  ⟨20, 11733, 1413, 13166⟩,
  ⟨22, 13326, 1570, 14916⟩,
  ⟨24, 15811, 1727, 17558⟩,
  ⟨26, 17534, 1884, 19438⟩,
  ⟨28, 20409, 2041, 22470⟩,
  ⟨30, 22262, 2198, 24480⟩,
  ⟨32, 25279, 2355, 27654⟩,
  ⟨34, 27510, 2512, 30042⟩,
  ⟨36, 30669, 2657, 33346⟩,
  ⟨38, 33278, 2802, 36100⟩,
  ⟨40, 36579, 2947, 39546⟩,
  ⟨42, 39566, 3092, 42678⟩,
  ⟨44, 43009, 3237, 46266⟩,
  ⟨46, 46374, 3382, 49776⟩,
  ⟨48, 49584, 3527, 53131⟩,
  ⟨50, 52710, 3672, 56402⟩,
  ⟨52, 56298, 3817, 60135⟩,
  ⟨54, 59566, 3962, 63548⟩,
  ⟨56, 62912, 4107, 67039⟩,
  ⟨58, 66942, 4252, 71214⟩,
  ⟨60, 70418, 4397, 74835⟩,
  ⟨62, 73846, 4542, 78408⟩,
  ⟨64, 78444, 4687, 83151⟩,
  ⟨66, 82014, 4832, 86866⟩,
  ⟨68, 85626, 4977, 90623⟩,
  ⟨70, 90702, 5122, 95844⟩,
  ⟨72, 94444, 5267, 99731⟩,
  ⟨74, 98174, 5412, 103606⟩,
  ⟨76, 103782, 5557, 109359⟩,
  ⟨78, 107654, 5702, 113376⟩,
  ⟨80, 111496, 5847, 117363⟩,
  ⟨82, 117582, 5992, 123594⟩,
  ⟨84, 121554, 6137, 127711⟩,
  ⟨86, 125526, 6282, 131828⟩,
  ⟨88, 132008, 6427, 138455⟩,
  ⟨90, 136234, 6572, 142826⟩,
  ⟨92, 140336, 6717, 147073⟩,
  ⟨94, 146966, 6862, 153848⟩,
  ⟨96, 151694, 7007, 158721⟩,
  ⟨98, 155926, 7152, 163098⟩,
  ⟨100, 162704, 7273, 169997⟩
]

def FiniteBoundRow.interior (r : FiniteBoundRow) : ℕ := r.side / 2 - 1

private def FiniteBoundRow.check (r : FiniteBoundRow) : Bool :=
  (r.wings == r.interior + wingCycleBudget r.interior) &&
    (r.total == r.centers + r.wings + 20)

private theorem discreteBounds_check : discreteBounds.all FiniteBoundRow.check = true := by
  decide +kernel

theorem discreteBounds_columns (r : FiniteBoundRow) (hr : r ∈ discreteBounds) :
    r.wings = r.interior + wingCycleBudget r.interior ∧ r.total = r.centers + r.wings + 20 := by
  have h := List.all_eq_true.mp discreteBounds_check r hr
  simp only [FiniteBoundRow.check, Bool.and_eq_true_iff, beq_iff_eq] at h
  exact h

private theorem small_center_bounds :
    discreteBounds.all (fun r => if r.side ≤ 20 then
      decide (0 < r.interior ∧ 144 * r.interior ^ 2 ≤ r.centers) else true) = true := by
  decide +kernel

/-- Table C.1's whole-cube upper bound through side length 20. The physical
center proof uses single-orbit turns, which fit in this budget. -/
theorem discreteBounds_small (r : FiniteBoundRow) (hr : r ∈ discreteBounds) (hs : r.side ≤ 20)
    (scramble : List (Move r.interior)) :
    ∃ word : List (Move r.interior), Solves word (execute scramble solved) ∧
      word.length ≤ r.total := by
  have h := List.all_eq_true.mp small_center_bounds r hr
  simp only [ite_eq_left hs, decide_eq_true_eq] at h
  obtain ⟨word, hsol, hlen⟩ := even_cube_quadratic_finite h.1 scramble
  obtain ⟨hwing, htotal⟩ := discreteBounds_columns r hr
  exact ⟨word, hsol, hlen.trans (by omega)⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem larger_center_budgets :
    discreteBounds.all (fun r => if 20 < r.side then
      decide (0 < r.interior ∧ CompactCenter.centerCost r.interior = r.centers) else true) = true := by
  decide +kernel

/-- The discrete center calculation for the larger rows agrees with the
supplementary planner's center column. -/
theorem discreteBounds_centerBudget (r : FiniteBoundRow) (hr : r ∈ discreteBounds) (hs : 20 < r.side) :
    0 < r.interior ∧ CompactCenter.centerCost r.interior = r.centers := by
  have h := List.all_eq_true.mp larger_center_budgets r hr
  simpa only [ite_eq_left hs, decide_eq_true_eq] using h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
/-- Every row of Table C.1 is a physical whole-cube upper bound. -/
theorem discreteBounds_solve (r : FiniteBoundRow) (hr : r ∈ discreteBounds)
    (scramble : List (Move r.interior)) :
    ∃ word : List (Move r.interior), Solves word (execute scramble solved) ∧
      word.length ≤ r.total := by
  by_cases hsmall : r.side ≤ 20
  · exact discreteBounds_small r hr hsmall scramble
  · obtain ⟨hm, hcost⟩ := discreteBounds_centerBudget r hr (by omega)
    obtain ⟨pre, hlen, hwing, hcorner⟩ := solve_wings_and_corners scramble
    obtain ⟨center, hcLen, hcSolve, hcFix⟩ := CompactCenter.solve_centers (scramble ++ pre)
    obtain ⟨hw, ht⟩ := discreteBounds_columns r hr
    change center.length ≤ CompactCenter.centerCost r.interior at hcLen
    rw [hcost] at hcLen
    refine ⟨pre ++ center, ?_, by simp only [List.length_append]; omega⟩
    let m := r.interior
    have hcat (a b : List (Move m)) (q : State m) :
        execute (a ++ b) q = execute b (execute a q) := (fullCenterGrid m).execute_append a b q
    change execute (pre ++ center) (execute scramble solved) = solved
    rw [hcat, ← hcat scramble pre]
    funext s
    rcases sticker_covered hm s with ⟨i, hi⟩ | ⟨i, j, k, _, rfl⟩
    · rcases even_exceptional_classes i s hi with hz | ⟨k,b,rfl⟩ | ⟨k,rfl⟩
      · have hzero := corner_interiorCount s hz
        rw [execute_of_fixed _ _ _ (hcFix i s hi (by
          intro k hk
          rw [← hk, diagonal_interiorCount] at hzero
          exact (by decide : 2 ≠ 0) hzero)), hcat]
        exact hcorner s hz
      · rw [execute_of_fixed _ _ _ (hcFix i _ hi (by
          intro l h
          have he := congrArg interiorCount h
          rw [diagonal_interiorCount, wing_interiorCount] at he
          exact (by decide : 2 ≠ 1) he)), hcat]
        exact hwing i k b
      · exact hcSolve i i k
    · exact hcSolve i j k


theorem discreteBounds_sides :
    discreteBounds.map FiniteBoundRow.side = (List.range 49).map (fun i => 2 * i + 4) := by
  decide

/-- The proved rows include every even side from 4 through 100. -/
theorem discreteBounds_complete {n : ℕ} (heven : n % 2 = 0) (hmin : 4 ≤ n) (hmax : n ≤ 100) :
    ∃ r ∈ discreteBounds, r.side = n := by
  have h : n ∈ (List.range 49).map (fun i => 2 * i + 4) := by
    refine List.mem_map.mpr ⟨n / 2 - 2, List.mem_range.mpr (by omega), ?_⟩
    omega
  rw [← discreteBounds_sides] at h
  exact List.mem_map.mp h

end Rubik.Cube
