module

public import Rubik.Slotnet61SplitMasks
public import Rubik.Slotnet61Widths
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order

/-! The three nondefault choices have the certified proportions when
the input coloring is uniform. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

noncomputable def rareBit (stage : Fin 61) (q : BalancedColoring) : Bool :=
  if stage = 0 then split24FirstOn.testBit (firstInput q).val.toNat else
  if stage = 1 then split24SecondOn.testBit (firstInput q).val.toNat else
  if stage = 31 then split16FirstOn.testBit (secondInput q).val.toNat else false

noncomputable def rareRate (stage : Fin 61) : ℝ :=
  if stage = 0 then 10511 / 735471 else
  if stage = 1 then 483 / 735471 else
  if stage = 31 then 722 / 12870 else 0

private theorem transfer_rate {a b A B : ℕ} {p : ℝ}
    (heq : a * B = b * A) (hsmall : (b : ℝ) ≤ p * B) (hpos : 0 < B) :
    (a : ℝ) ≤ p * A := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast hpos
  apply le_of_mul_le_mul_right _ hB
  calc
    (a : ℝ) * B = (b : ℝ) * A := by exact_mod_cast heq
    _ ≤ (p * B) * A := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (p * A) * B := by ring

private theorem first_mask_rate (test : EightMask 24 → Bool) (p : ℝ)
    (h : ((Finset.univ.filter fun a => test a).card : ℝ) ≤ p * Fintype.card (EightMask 24)) :
    ((Finset.univ.filter fun q : BalancedColoring => test (firstInput q)).card : ℝ) ≤
      p * Fintype.card BalancedColoring := by
  have h24 : 0 < Fintype.card (EightMask 24) := by rw [eightMask_card]; decide
  exact transfer_rate (firstInput_filter_card test) h h24

private theorem second_mask_rate (test : EightMask 16 → Bool) (p : ℝ)
    (h : ((Finset.univ.filter fun a => test a).card : ℝ) ≤ p * Fintype.card (EightMask 16)) :
    ((Finset.univ.filter fun q : BalancedColoring => test (secondInput q)).card : ℝ) ≤
      p * Fintype.card BalancedColoring := by
  have h16 : 0 < Fintype.card (EightMask 16) := by rw [eightMask_card]; decide
  exact transfer_rate (secondInput_filter_card test) h h16

theorem rareBit_rate (stage : Fin 61) :
    ((Finset.univ.filter fun q => rareBit stage q).card : ℝ) ≤
      rareRate stage * Fintype.card BalancedColoring := by
  by_cases h₀ : stage = 0
  · have hbit : rareBit stage = fun q => split24FirstOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_left h₀]
    rw [hbit, rareRate, ite_eq_left h₀]
    exact first_mask_rate (fun b => split24FirstOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks] using split24_first_rate)
  by_cases h₁ : stage = 1
  · have hbit : rareBit stage = fun q => split24SecondOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h₀, ite_eq_left h₁]
    rw [hbit, rareRate, ite_eq_right h₀, ite_eq_left h₁]
    exact first_mask_rate (fun b => split24SecondOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks] using split24_second_rate)
  by_cases h₃₁ : stage = 31
  · have hbit : rareBit stage = fun q => split16FirstOn.testBit (secondInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h₀, ite_eq_right h₁, ite_eq_left h₃₁]
    rw [hbit, rareRate, ite_eq_right h₀, ite_eq_right h₁, ite_eq_left h₃₁]
    exact second_mask_rate (fun b => split16FirstOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks] using split16_first_rate)
  have hbit : rareBit stage = fun _ => false := by
    funext q
    simp only [rareBit, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₃₁]
  rw [hbit]
  simp only [rareRate, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₃₁,
    Bool.false_eq_true, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl]

/-- A change of coordinates in a finite sample space preserves event counts. -/
theorem filter_card_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (test : B → Bool) :
    (Finset.univ.filter fun a : A => test (e a)).card =
      (Finset.univ.filter fun b : B => test b).card := by
  let _ : Fintype {a : A // test (e a) = true} := Fintype.ofFinite _
  let _ : Fintype {b : B // test b = true} := Fintype.ofFinite _
  have h := Fintype.card_congr
    (Equiv.subtypeEquiv (p := fun a => test (e a) = true) (q := fun b => test b = true)
      e (fun _ => Iff.rfl))
  simpa only [Fintype.card_subtype] using h

/-- Inverting the sampled even permutation or following it with a fixed
permutation of the balanced colorings preserves the same rarity bound. -/
theorem sampled_rareBit_rate (stage : Fin 61) (q : BalancedColoring)
    (after : Equiv.Perm BalancedColoring) :
    ((Finset.univ.filter fun p : EvenWires => rareBit stage (after (recolor q p⁻¹))).card : ℝ) ≤
      rareRate stage * Fintype.card EvenWires := by
  let invert : Equiv.Perm EvenWires := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  let test := fun r : BalancedColoring => rareBit stage (after r)
  have h := recolor_filter_card q test
  have hinv := filter_card_equiv invert (fun p => test (recolor q p))
  have hafter := filter_card_equiv after (rareBit stage)
  have hb : 0 < Fintype.card BalancedColoring := Fintype.card_pos_iff.mpr ⟨q⟩
  rw [show (Finset.univ.filter fun p : EvenWires => rareBit stage (after (recolor q p⁻¹))).card =
    (Finset.univ.filter fun p : EvenWires => test (recolor q p)).card from hinv]
  rw [show (Finset.univ.filter fun q : BalancedColoring => test q).card = _ from hafter] at h
  exact transfer_rate h (rareBit_rate stage) hb

private theorem pow_geometric (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg x)]

private theorem grouped_decay (x b : ℝ) (n g k : ℕ) (hx : 0 ≤ x)
    (hpos : 0 < 1 - n * x)
    (hgroup : (1 / (1 - n * x)) ^ g / (17 / 16 : ℝ) ≤ b)
    (hfinal : b ^ k ≤ 15 / 16) :
    (1 + x) ^ (n * g * k) / (17 / 16 : ℝ) ^ k ≤ 15 / 16 := by
  have hn := (le_div_iff₀ hpos).mpr (pow_geometric x hx n)
  rw [pow_mul, pow_mul, ← div_pow]
  apply le_trans _ hfinal
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn g) (by norm_num)).trans hgroup

private theorem one_block_decay_of_counts (a b w k : ℕ) (hb : 0 < b)
    (h : 16 * ((16 * b + a) ^ w * 16 ^ k) ≤ 15 * ((16 * b) ^ w * 17 ^ k)) :
    (1 + ((a : ℝ) / b) / 16) ^ w / (17 / 16 : ℝ) ^ k ≤ 15 / 16 := by
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : (1 : ℝ) + ((a : ℝ) / b) / 16 = (16 * (b : ℝ) + a) / (16 * b) := by
    field_simp
  rw [he, div_pow, div_pow, div_div_div_eq]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  have h' : (16 : ℝ) * ((16 * (b : ℝ) + a) ^ w * 16 ^ k) ≤ 15 * ((16 * (b : ℝ)) ^ w * 17 ^ k) := by
    exact_mod_cast h
  simpa only [mul_comm (15 : ℝ), mul_comm (16 : ℝ)] using h'

private theorem one_block_decay (stage : Fin 61) :
    (1 + rareRate stage / 16) ^ substripWidth stage 1 /
      (17 / 16 : ℝ) ^ substripLimit stage 1 ≤ 15 / 16 := by
  unfold rareRate substripWidth substripLimit
  by_cases h₀ : stage = 0
  · simp only [ite_eq_left h₀, mul_one]
    exact one_block_decay_of_counts 10511 735471 1489 23 (by decide) (by decide +kernel)
  simp only [ite_eq_right h₀]
  by_cases h₁ : stage = 1
  · simp only [ite_eq_left h₁, mul_one]
    exact grouped_decay _ (127 / 128) 1024 1 11 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  simp only [ite_eq_right h₁]
  by_cases h₃₁ : stage = 31
  · simp only [ite_eq_left h₃₁, mul_one]
    exact one_block_decay_of_counts 722 12870 535 32 (by decide) (by decide +kernel)
  simp only [ite_eq_right h₃₁, mul_one, zero_div, add_zero, one_pow]
  calc
    _ ≤ 1 / (17 / 16 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
    _ ≤ _ := by norm_num

theorem rarity_decay (stage : Fin 61) (u rows : ℕ) (h : rows ≤ substripWidth stage u) :
    (1 + ((17 / 16 : ℝ) - 1) * rareRate stage) ^ rows /
      (17 / 16 : ℝ) ^ substripLimit stage u ≤ (15 / 16 : ℝ) ^ u := by
  have hp : 0 ≤ rareRate stage := by
    unfold rareRate
    split
    · norm_num
    split
    · norm_num
    split <;> norm_num
  have hw : substripWidth stage u = substripWidth stage 1 * u := by
    unfold substripWidth
    split <;> simp_all
  have hk : substripLimit stage u = substripLimit stage 1 * u := by
    unfold substripLimit
    split <;> simp_all
  have hbase : 1 + ((17 / 16 : ℝ) - 1) * rareRate stage = 1 + rareRate stage / 16 := by ring
  rw [hbase]
  calc
    _ ≤ (1 + rareRate stage / 16) ^ substripWidth stage u /
        (17 / 16 : ℝ) ^ substripLimit stage u := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by linarith) h
    _ = ((1 + rareRate stage / 16) ^ substripWidth stage 1 /
        (17 / 16 : ℝ) ^ substripLimit stage 1) ^ u := by
      rw [hw, hk, pow_mul, pow_mul, ← div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_block_decay stage) _

end Rubik.Cube.Slotnet61
