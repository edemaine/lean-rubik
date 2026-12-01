module

public import Rubik.Slotnet61SparseChoices
public import Rubik.Slotnet61ExtraRareRates
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order

/-! The nondefault choices have the certified proportions when
the input coloring is uniform. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def rareNumerator (stage : Fin 61) : ℕ :=
  if stage = 0 then 10511 else
  if stage = 1 then 483 else
  if stage = 2 then 67571 else
  if stage = 3 then 163950 else
  if stage = 4 then 248636 else
  if stage = 31 then 722 else
  if stage = 32 then 2396 else
  if stage = 33 then 4592 else
  if stage = 24 then 6 else
  if stage = 47 then 6 else
  if stage = 54 then 6 else
  0

def rareDenominator (stage : Fin 61) : ℕ :=
  if stage.val < 5 then 735471 else
  if stage = 24 ∨ stage = 47 ∨ stage = 54 then 70 else 12870

noncomputable def rareRate (stage : Fin 61) : ℝ :=
  (rareNumerator stage : ℝ) / rareDenominator stage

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

private theorem finisher_mask_rate (g : Fin 3) (n : ℕ)
    (h : (Finset.univ.filter fun x : FourMask => (finisherOn g).testBit x.val.toNat).card = n) :
    ((Finset.univ.filter fun q : BalancedColoring =>
      (finisherOn g).testBit (finisherInput g q).val.toNat).card : ℝ) ≤
      ((n : ℝ) / 70) * Fintype.card BalancedColoring := by
  let test (x : FourMask) := (finisherOn g).testBit x.val.toNat
  have hcard : Fintype.card FourMask = 70 := weightMask_card 8 4
  have hpos : 0 < Fintype.card FourMask := by rw [hcard]; decide
  refine transfer_rate (finisherInput_filter_card g test) ?_ hpos
  have hcount : (Finset.univ.filter fun x => test x).card = n := h
  rw [hcount, hcard]
  exact le_of_eq (by norm_num)

theorem rareBit_rate (stage : Fin 61) :
    ((Finset.univ.filter fun q => rareBit stage q).card : ℝ) ≤
      rareRate stage * Fintype.card BalancedColoring := by
  by_cases h0 : stage = 0
  · have hbit : rareBit stage = fun q => split24FirstOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_left h0]
    have hrate : rareRate stage = 10511 / 735471 := by subst stage; rfl
    rw [hbit, hrate]
    exact first_mask_rate (fun b => split24FirstOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (24 : ℕ).choose 8 = 735471 by decide] using
        rate_of_bitmap_card 24 _ 10511 split24_first_on_card (by decide))
  by_cases h1 : stage = 1
  · have hbit : rareBit stage = fun q => split24SecondOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_left h1]
    have hrate : rareRate stage = 483 / 735471 := by subst stage; rfl
    rw [hbit, hrate]
    exact first_mask_rate (fun b => split24SecondOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (24 : ℕ).choose 8 = 735471 by decide] using
        rate_of_bitmap_card 24 _ 483 split24_second_on_card (by decide))
  by_cases h2 : stage = 2
  · have hbit : rareBit stage = fun q => split24ThirdOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have hrate : rareRate stage = 67571 / 735471 := by subst stage; rfl
    rw [hbit, hrate]
    exact first_mask_rate (fun b => split24ThirdOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (24 : ℕ).choose 8 = 735471 by decide] using
        rate_of_bitmap_card 24 _ 67571 split24_third_on_card (by decide))
  by_cases h3 : stage = 3
  · have hbit : rareBit stage = fun q => split24FourthOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    have hrate : rareRate stage = 163950 / 735471 := by subst stage; rfl
    rw [hbit, hrate]
    exact first_mask_rate (fun b => split24FourthOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (24 : ℕ).choose 8 = 735471 by decide] using
        rate_of_bitmap_card 24 _ 163950 split24_fourth_on_card (by decide))
  by_cases h4 : stage = 4
  · have hbit : rareBit stage = fun q => split24FifthOn.testBit (firstInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    have hrate : rareRate stage = 248636 / 735471 := by subst stage; rfl
    rw [hbit, hrate]
    exact first_mask_rate (fun b => split24FifthOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (24 : ℕ).choose 8 = 735471 by decide] using
        rate_of_bitmap_card 24 _ 248636 split24_fifth_on_card (by decide))
  by_cases h31 : stage = 31
  · have hbit : rareBit stage = fun q => split16FirstOn.testBit (secondInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h31]
    have hrate : rareRate stage = 722 / 12870 := by subst stage; rfl
    rw [hbit, hrate]
    exact second_mask_rate (fun b => split16FirstOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (16 : ℕ).choose 8 = 12870 by decide] using
        rate_of_bitmap_card 16 _ 722 split16_first_on_card (by decide))
  by_cases h32 : stage = 32
  · have hbit : rareBit stage = fun q => split16SecondOn.testBit (secondInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_left h32]
    have hrate : rareRate stage = 2396 / 12870 := by subst stage; rfl
    rw [hbit, hrate]
    exact second_mask_rate (fun b => split16SecondOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (16 : ℕ).choose 8 = 12870 by decide] using
        rate_of_bitmap_card 16 _ 2396 split16_second_on_card (by decide))
  by_cases h33 : stage = 33
  · have hbit : rareBit stage = fun q => split16ThirdOn.testBit (secondInput q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_left h33]
    have hrate : rareRate stage = 4592 / 12870 := by subst stage; rfl
    rw [hbit, hrate]
    exact second_mask_rate (fun b => split16ThirdOn.testBit b.val.toNat) _ (by
      simpa only [markedMasks, Nat.cast_ofNat, show (16 : ℕ).choose 8 = 12870 by decide] using
        rate_of_bitmap_card 16 _ 4592 split16_third_on_card (by decide))
  by_cases h24 : stage = 24
  · have hbit : rareBit stage = fun q => (finisherOn 0).testBit (finisherInput 0 q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_right h33, ite_eq_left h24]
    have hrate : rareRate stage = 6 / 70 := by subst stage; rfl
    rw [hbit, hrate]
    exact finisher_mask_rate 0 6 (by decide +kernel)
  by_cases h47 : stage = 47
  · have hbit : rareBit stage = fun q => (finisherOn 1).testBit (finisherInput 1 q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_right h33, ite_eq_right h24, ite_eq_left h47]
    have hrate : rareRate stage = 6 / 70 := by subst stage; rfl
    rw [hbit, hrate]
    exact finisher_mask_rate 1 6 (by decide +kernel)
  by_cases h54 : stage = 54
  · have hbit : rareBit stage = fun q => (finisherOn 2).testBit (finisherInput 2 q).val.toNat := by
      funext q
      simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_right h33, ite_eq_right h24, ite_eq_right h47, ite_eq_left h54]
    have hrate : rareRate stage = 6 / 70 := by subst stage; rfl
    rw [hbit, hrate]
    exact finisher_mask_rate 2 6 (by decide +kernel)
  have hbit : rareBit stage = fun _ => false := by
    funext q
    simp only [rareBit, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_right h33, ite_eq_right h24, ite_eq_right h47, ite_eq_right h54]
  rw [hbit]
  simp only [rareRate, rareNumerator, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h31, ite_eq_right h32, ite_eq_right h33, ite_eq_right h24, ite_eq_right h47, ite_eq_right h54,
    Nat.cast_zero, zero_div, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_mul, le_refl]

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
    (hgroup : (1 / (1 - n * x)) ^ g / (257 / 256 : ℝ) ≤ b)
    (hfinal : b ^ k ≤ 4095 / 4096) :
    (1 + x) ^ (n * g * k) / (257 / 256 : ℝ) ^ k ≤ 4095 / 4096 := by
  have hn := (le_div_iff₀ hpos).mpr (pow_geometric x hx n)
  rw [pow_mul, pow_mul, ← div_pow]
  apply le_trans _ hfinal
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn g) (by norm_num)).trans hgroup

private theorem one_block_decay_of_counts (a b w k : ℕ) (hb : 0 < b)
    (h : 4096 * ((256 * b + a) ^ w * 256 ^ k) ≤ 4095 * ((256 * b) ^ w * 257 ^ k)) :
    (1 + ((a : ℝ) / b) / 256) ^ w / (257 / 256 : ℝ) ^ k ≤ 4095 / 4096 := by
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : (1 : ℝ) + ((a : ℝ) / b) / 256 = (256 * (b : ℝ) + a) / (256 * b) := by
    field_simp
  rw [he, div_pow, div_pow, div_div_div_eq]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  have h' : (4096 : ℝ) * ((256 * (b : ℝ) + a) ^ w * 256 ^ k) ≤ 4095 * ((256 * (b : ℝ)) ^ w * 257 ^ k) := by
    exact_mod_cast h
  simpa only [mul_comm (4095 : ℝ), mul_comm (4096 : ℝ)] using h'

private theorem one_block_decay (stage : Fin 61) :
    (1 + rareRate stage / 256) ^ substripWidth stage 1 /
      (257 / 256 : ℝ) ^ substripLimit stage 1 ≤ 4095 / 4096 := by
  by_cases h1 : stage = 1
  · subst stage
    rw [show rareRate 1 = (483 : ℝ) / 735471 from rfl]
    exact grouped_decay _ (1023 / 1024) 1024 1 11 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h : ∀ i : Fin 61, i ≠ 1 →
      4096 * ((256 * rareDenominator i + rareNumerator i) ^ substripWidth i 1 *
          256 ^ substripLimit i 1) ≤
      4095 * ((256 * rareDenominator i) ^ substripWidth i 1 * 257 ^ substripLimit i 1) := by
    set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in
    decide +kernel
  have hpos : ∀ i : Fin 61, 0 < rareDenominator i := by decide
  exact one_block_decay_of_counts _ _ _ _ (hpos stage) (h stage h1)

theorem rarity_decay (stage : Fin 61) (u rows : ℕ) (h : rows ≤ substripWidth stage u) :
    (1 + ((257 / 256 : ℝ) - 1) * rareRate stage) ^ rows /
      (257 / 256 : ℝ) ^ substripLimit stage u ≤ (4095 / 4096 : ℝ) ^ u := by
  have hp : 0 ≤ rareRate stage := by unfold rareRate; positivity
  have hw := substripWidth_scale stage u
  have hk := substripLimit_scale stage u
  have hbase : 1 + ((257 / 256 : ℝ) - 1) * rareRate stage = 1 + rareRate stage / 256 := by ring
  rw [hbase]
  calc
    _ ≤ (1 + rareRate stage / 256) ^ substripWidth stage u /
        (257 / 256 : ℝ) ^ substripLimit stage u := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by linarith) h
    _ = ((1 + rareRate stage / 256) ^ substripWidth stage 1 /
        (257 / 256 : ℝ) ^ substripLimit stage 1) ^ u := by
      rw [hw, hk, pow_mul, pow_mul, ← div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_block_decay stage) _

end Rubik.Cube.Slotnet61
