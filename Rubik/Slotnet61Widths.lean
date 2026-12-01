module

public import Rubik.Slotnet61RareRates
public import Rubik.SparseRowPatterns
import Mathlib.Tactic

/-! Widths and weight limits for the 50 dense stages and eleven sparse ones.
The widths are multiples of a common unit so the binomial estimates
require no rounding. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def sparseStageList : List (Fin 61) := [0, 1, 2, 3, 4, 24, 31, 32, 33, 47, 54]

theorem mem_sparseStageList (i : Fin 61) :
    i ∈ sparseStageList ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 24 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 47 ∨ i = 54 := by
  simp [sparseStageList]

structure BlockParameters where
  width : ℕ
  limit : ℕ
  tilt : ℕ

def parameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨1601, 23, 68⟩
  | 1 => ⟨11264, 11, 1023⟩
  | 2 => ⟨390, 36, 9⟩
  | 3 => ⟨228, 51, 3⟩
  | 4 => ⟨189, 65, 2⟩
  | 24 => ⟨340, 39, 7⟩
  | 31 => ⟨550, 31, 16⟩
  | 32 => ⟨251, 47, 4⟩
  | 33 => ⟨186, 67, 2⟩
  | 47 => ⟨340, 39, 7⟩
  | 54 => ⟨410, 36, 10⟩
  | _ => ⟨176, 176, 1⟩

def substripWidth (stage : Fin 61) (unit : ℕ) : ℕ :=
  (parameters stage).width * unit

def substripLimit (stage : Fin 61) (unit : ℕ) : ℕ :=
  (parameters stage).limit * unit

theorem substripWidth_scale (stage : Fin 61) (unit : ℕ) :
    substripWidth stage unit = substripWidth stage 1 * unit := by
  simp [substripWidth]

theorem substripLimit_scale (stage : Fin 61) (unit : ℕ) :
    substripLimit stage unit = substripLimit stage 1 * unit := by
  simp [substripLimit]

theorem substripWidth_bounds (i : Fin 61) (u : ℕ) :
    176 * u ≤ substripWidth i u ∧ substripWidth i u ≤ 11264 * u := by
  have h : ∀ s : Fin 61, 176 ≤ (parameters s).width ∧ (parameters s).width ≤ 11264 := by decide
  exact ⟨Nat.mul_le_mul_right u (h i).1, Nat.mul_le_mul_right u (h i).2⟩

theorem substripWidth_add_limit (i : Fin 61) (u : ℕ) :
    substripWidth i u + substripLimit i u ≤ 11440 * u := by
  have h : ∀ s : Fin 61, (parameters s).width + (parameters s).limit ≤ 11440 := by decide
  simpa only [substripWidth, substripLimit, Nat.add_mul] using Nat.mul_le_mul_right u (h i)

theorem dense_width_eq_limit (i : Fin 61) (u : ℕ) (hi : i ∉ sparseStageList) :
    substripWidth i u = substripLimit i u := by
  have h : ∀ s : Fin 61, s ∉ sparseStageList → (parameters s).width = (parameters s).limit := by decide
  simp only [substripWidth, substripLimit, h i hi]

private theorem patterns_mono_width (small large limit : ℕ) (h : small ≤ large) :
    (SparseRowPatterns.patterns small limit).card ≤ (SparseRowPatterns.patterns large limit).card := by
  simp only [SparseRowPatterns.patterns_card]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.choose_le_choose i h

theorem block_patterns_le (stage : Fin 61) (unit rows : ℕ)
    (h : rows ≤ substripWidth stage unit) :
    (SparseRowPatterns.patterns rows (substripLimit stage unit)).card ≤ 2 ^ (176 * unit) := by
  have hp : ∀ s : Fin 61, (parameters s).limit ≤ (parameters s).width ∧
      1 ≤ (parameters s).tilt ∧
      ((parameters s).tilt + 1) ^ (parameters s).width ≤
        2 ^ 176 * (parameters s).tilt ^ ((parameters s).width - (parameters s).limit) := by
    set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in
    decide +kernel
  let p := parameters stage
  have hfull := SparseRowPatterns.card_le_of_block_bound p.width p.limit 176 p.tilt unit
    (hp stage).1 (hp stage).2.1 (hp stage).2.2
  exact (patterns_mono_width rows _ _ h).trans hfull

/-- The sum of the dense width divided by each stage's width. -/
theorem stage_width_cost :
    (∑ i : Fin 61, 176 / (substripWidth i 1 : ℚ)) = 36131571691517771927 / 648542237287089600 := by
  decide +kernel

end Rubik.Cube.Slotnet61
