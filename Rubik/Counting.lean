module

public import Rubik.Asymptotics
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Counting bounded-length move words and comparing the constants in §4.9–§4.10. -/

@[expose] public section

namespace Rubik

/-- Padding a move word with an extra symbol records words of every length up to L. -/
def padWord {M : Type*} (L : ℕ) (word : {l : List M // l.length ≤ L}) :
    Fin L → Option M :=
  fun i => word.val[i.val]?

theorem padWord_injective {M : Type*} (L : ℕ) :
    Function.Injective (padWord (M := M) L) := by
  intro a b hab
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · exact congrFun hab ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega : a.val.length ≤ i),
      List.getElem?_eq_none (by omega : b.val.length ≤ i)]

/-- A set of states with distinct move words of length at most L has at most
`(alphabet size + 1)^L` elements. This count includes the empty word. -/
theorem card_le_of_short_words {M S : Type*} [Fintype M] [Fintype S] (L : ℕ)
    (encode : S → List M) (hinj : Function.Injective encode) (hlen : ∀ s, (encode s).length ≤ L) :
    Fintype.card S ≤ (Fintype.card M + 1) ^ L := by
  let code : S → Fin L → Option M := fun s => padWord L ⟨encode s, hlen s⟩
  have hcode : Function.Injective code := by
    intro s t h
    exact hinj (congrArg Subtype.val (padWord_injective L h))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hcode

/-- The state count used for a center orbit with six colors, four pieces each. -/
def orbitColorCount : ℕ := Nat.factorial 24 / (Nat.factorial 4 ^ 6)

noncomputable def cubeCountingConstant : ℝ := lg orbitColorCount / 4

/-- A rational enclosure for the leading constant of the counting lower bound. -/
theorem cubeCountingConstant_bounds :
    (1288 / 100 : ℝ) < cubeCountingConstant ∧ cubeCountingConstant < 1289 / 100 := by
  have hcount : orbitColorCount = 3246670537110000 := by decide
  have hlow : (2 : ℝ) ^ (1288 : ℕ) < (orbitColorCount : ℝ) ^ (25 : ℕ) := by
    rw [hcount, show (1288 : ℕ) = 8 * 161 by decide, pow_mul]
    norm_num
  have hhigh : (orbitColorCount : ℝ) ^ (25 : ℕ) < (2 : ℝ) ^ (1289 : ℕ) := by
    rw [hcount, pow_succ (2 : ℝ) 1288,
      show (1288 : ℕ) = 8 * 161 by decide, pow_mul]
    norm_num
  have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlow
  have hr := Real.logb_lt_logb (b := 2) (by norm_num)
    (by rw [hcount]; positivity) hhigh
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl hr
  norm_num at hl hr
  unfold cubeCountingConstant lg
  constructor <;> linarith

/-- The two asymptotic coefficients in the paper give a ratio strictly below 2.37. -/
theorem coefficient_ratio_lt : (61 / 2 : ℝ) / cubeCountingConstant < 237 / 100 := by
  have hl := cubeCountingConstant_bounds.1
  have hc : 0 < cubeCountingConstant := by linarith
  apply (div_lt_iff₀ hc).mpr
  linarith

/-- The three-decimal approximation factor from Section 4.10. -/
theorem coefficient_ratio_lt_2368 : (61 / 2 : ℝ) / cubeCountingConstant < 2368 / 1000 := by
  have hcount : orbitColorCount = 3246670537110000 := by decide
  have hpow : (2 : ℝ) ^ (979 : ℕ) < (orbitColorCount : ℝ) ^ (19 : ℕ) := by
    rw [hcount, show (979 : ℕ) = 11 * 89 by decide, pow_mul]
    norm_num
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  norm_num at hlog
  have hlow : (979 / 76 : ℝ) < cubeCountingConstant := by
    unfold cubeCountingConstant lg
    linarith
  apply (div_lt_iff₀ (show 0 < cubeCountingConstant by linarith)).mpr
  linarith

end Rubik
