module

public import Rubik.Slotnet61LookaheadBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Convert an aggregate cross-entropy budget into admissible block widths.
The probability and the encoding weights may be chosen independently. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Filter Finset
open scoped Topology

noncomputable def crossEntropy (p : BlockParameters) (frequency : ℝ) : ℝ :=
  ((1 - frequency) * (Real.log ((p.offWeight : ℝ) + p.onWeight) - Real.log p.offWeight) +
    frequency * (Real.log ((p.offWeight : ℝ) + p.onWeight) - Real.log p.onWeight)) / Real.log 2

private def scaleBlock (p : BlockParameters) (n : ℕ) : BlockParameters :=
  { p with width := p.width * n, limit := p.limit * n }

private theorem crossEntropy_nonneg (p : BlockParameters) (hp : 0 < p.onWeight)
    (ha : p.onWeight ≤ p.offWeight) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ crossEntropy p q := by
  have hb : 0 < (p.onWeight : ℝ) := by exact_mod_cast hp
  have ha' : 0 < (p.offWeight : ℝ) := by exact_mod_cast hp.trans_le ha
  unfold crossEntropy
  exact div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr (Real.log_le_log ha' (by linarith))))
    (mul_nonneg hq0 (sub_nonneg.mpr (Real.log_le_log hb (by linarith)))))
    (Real.log_nonneg (by norm_num))

private theorem encoding_of_crossEntropy (p : BlockParameters) (bits : ℕ)
    (hw : 0 < p.width) (hk : p.limit ≤ p.width)
    (hb : 0 < p.onWeight) (ha : p.onWeight ≤ p.offWeight)
    (h : crossEntropy p ((p.limit : ℝ) / p.width) * p.width ≤ bits) :
    EncodingCheck bits p := by
  have hw' : 0 < (p.width : ℝ) := by exact_mod_cast hw
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  let a : ℝ := p.offWeight
  let b : ℝ := p.onWeight
  have ha' : 0 < a := by dsimp only [a]; exact_mod_cast hb.trans_le ha
  have hb' : 0 < b := by dsimp only [b]; exact_mod_cast hb
  refine ⟨hk, ha, hb, ?_⟩
  have he : (a + b) ^ p.width ≤ 2 ^ bits * (a ^ (p.width - p.limit) * b ^ p.limit) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_sub hk]
    unfold crossEntropy at h
    change ((_ * (Real.log (a + b) - Real.log a) +
      _ * (Real.log (a + b) - Real.log b)) / Real.log 2) * (p.width : ℝ) ≤ _ at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog] at h
    field_simp [ne_of_gt hw'] at h
    apply le_of_mul_le_mul_right _ hw'
    nlinarith only [h]
  dsimp only [a, b] at he
  exact_mod_cast he

private theorem scaleBlock_ratio (p : BlockParameters) {n : ℕ}
    (hn : 0 < n) :
    ((scaleBlock p n).limit : ℝ) / (scaleBlock p n).width = (p.limit : ℝ) / p.width := by
  simp only [scaleBlock, Nat.cast_mul]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem scaleBlock_tail (p : BlockParameters) {n : ℕ}
    (h : (1 / 72057594037927935 : ℚ) ≤ n *
      (p.limit * (2 / 33554433) - p.width * (p.numerator / (16777216 * (p.denominator : ℚ))))) :
    TailCheck (scaleBlock p n) := by
  unfold TailCheck scaleBlock
  push_cast
  linarith only [h]

private theorem exists_local_budget (p : BlockParameters) (hw : 0 < p.width)
    (hk : p.limit ≤ p.width) (hb : 0 < p.onWeight) (ha : p.onWeight ≤ p.offWeight)
    (margin : p.width * (p.numerator / (16777216 * (p.denominator : ℚ))) <
      p.limit * (2 / 33554433))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n bits : ℕ), 0 < n ∧ 0 < bits ∧ EncodingCheck bits (scaleBlock p n) ∧
      TailCheck (scaleBlock p n) ∧
      (bits : ℝ) / (scaleBlock p n).width < crossEntropy p ((p.limit : ℝ) / p.width) + ε := by
  let gap : ℚ := p.limit * (2 / 33554433) -
    p.width * (p.numerator / (16777216 * (p.denominator : ℚ)))
  have hg : 0 < gap := sub_pos.mpr margin
  have hg' : 0 < (gap : ℝ) := by exact_mod_cast hg
  have hw' : 0 < (p.width : ℝ) := by exact_mod_cast hw
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / (p.width * ε)) ((1 / 72057594037927935 : ℝ) / gap))
  have hn0 : 0 < (n : ℝ) := (by positivity : 0 < 2 / ((p.width : ℝ) * ε)).trans
    ((le_max_left _ _).trans_lt hn)
  have hn' : 0 < n := by exact_mod_cast hn0
  let c := crossEntropy p ((p.limit : ℝ) / p.width)
  have hc : 0 ≤ c := crossEntropy_nonneg p hb ha (by positivity)
    ((div_le_one hw').mpr (by exact_mod_cast hk))
  let w := (scaleBlock p n).width
  have hwPos : 0 < w := Nat.mul_pos hw hn'
  have hwReal : 0 < (w : ℝ) := by exact_mod_cast hwPos
  let bits := ⌈c * w⌉₊ + 1
  have enc : c * w ≤ bits := by
    exact (Nat.le_ceil _).trans (by
      dsimp [bits]
      push_cast
      linarith)
  refine ⟨n, bits, hn', Nat.succ_pos _, ?_, ?_, ?_⟩
  · apply encoding_of_crossEntropy _ _ hwPos (Nat.mul_le_mul_right _ hk) hb ha
    rw [scaleBlock_ratio p hn']
    exact enc
  · apply scaleBlock_tail p
    change (1 / 72057594037927935 : ℚ) ≤ n * gap
    have hgBound := (div_lt_iff₀ hg').mp ((le_max_right _ _).trans_lt hn)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith
  · apply (div_lt_iff₀ hwReal).mpr
    change (bits : ℝ) < (c + ε) * w
    have hbig := (div_lt_iff₀ (mul_pos hw' hε)).mp ((le_max_left _ _).trans_lt hn)
    have hbig' : (2 : ℝ) < ε * w := by
      dsimp [w, scaleBlock]
      push_cast
      nlinarith only [hbig]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ c * w by positivity)
    dsimp [bits]
    push_cast
    linarith

private theorem scaleBlock_encoding (p : BlockParameters) {bits n : ℕ}
    (h : EncodingCheck bits p) : EncodingCheck (bits * n) (scaleBlock p n) := by
  obtain ⟨hk, ha, hb, h⟩ := h
  unfold EncodingCheck scaleBlock
  refine ⟨Nat.mul_le_mul_right _ hk, ha, hb, ?_⟩
  rw [← Nat.sub_mul, pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem scaleBlock_tail_of_tail (p : BlockParameters) {n : ℕ}
    (hn : 0 < n) (h : TailCheck p) : TailCheck (scaleBlock p n) := by
  apply scaleBlock_tail p
  have hg : (0 : ℚ) ≤ p.limit * (2 / 33554433) -
      p.width * (p.numerator / (16777216 * (p.denominator : ℚ))) := by
    unfold TailCheck at h
    linarith
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hc := mul_le_mul_of_nonneg_right hn' hg
  unfold TailCheck at h
  linarith

/-- Strict tail margins suffice to realize the cross-entropy cost of the
stages with one common block bit budget. The realized budget preserves the
requested probabilities and branch polarities. -/
theorem exists_budget_of_crossEntropy (p : Fin 61 → BlockParameters)
    (hw : ∀ i, 0 < (p i).width) (hk : ∀ i, (p i).limit ≤ (p i).width)
    (hb : ∀ i, 0 < (p i).onWeight) (ha : ∀ i, (p i).onWeight ≤ (p i).offWeight)
    (hd : ∀ i, 0 < (p i).denominator)
    (margin : ∀ i, (p i).width * ((p i).numerator / (16777216 * ((p i).denominator : ℚ))) <
      (p i).limit * (2 / 33554433))
    {target : ℝ}
    (ht : (∑ i : Fin 61, crossEntropy (p i) ((p i).limit / ((p i).width : ℝ))) / 4 < target) :
    ∃ b : BlockBudget, (∀ i, (b.stages i).numerator = (p i).numerator) ∧
      (∀ i, (b.stages i).denominator = (p i).denominator) ∧
      (∀ i, (b.stages i).complement = (p i).complement) ∧
      (∀ i, (p i).limit = (p i).width → (b.stages i).limit = (b.stages i).width) ∧
      ((@widthScore b : ℚ) : ℝ) / 4 < target := by
  classical
  let total : ℝ := ∑ i : Fin 61, crossEntropy (p i) ((p i).limit / ((p i).width : ℝ))
  let ε := (4 * target - total) / 122
  have hε : 0 < ε := by
    have : total / 4 < target := ht
    dsimp [ε]
    linarith
  choose n bits hn hbits henc htail hcost using fun i =>
    exists_local_budget (p i) (hw i) (hk i) (hb i) (ha i) (margin i) hε
  let common := ∏ i : Fin 61, bits i
  have hcommon : 0 < common := Finset.prod_pos fun i _ => hbits i
  let factor i := common / bits i
  have hf i : factor i * bits i = common :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem bits (Finset.mem_univ i))
  have hf' i : 0 < factor i := by
    have he := hf i
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at he
    omega
  let b : BlockBudget :=
    { bits := common
      bits_pos := hcommon
      stages := fun i => scaleBlock (scaleBlock (p i) (n i)) (factor i)
      width_pos := fun i => Nat.mul_pos (Nat.mul_pos (hw i) (hn i)) (hf' i)
      denominator_pos := hd
      encodes := fun i => by
        rw [← hf i, Nat.mul_comm]
        exact scaleBlock_encoding _ (henc i)
      tail := fun i => scaleBlock_tail_of_tail _ (hf' i) (htail i) }
  refine ⟨b, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i he
    change (p i).limit * n i * factor i = (p i).width * n i * factor i
    rw [he]
  have hsum : (∑ i : Fin 61, (b.bits : ℝ) / (b.stages i).width) <
      ∑ i : Fin 61, (crossEntropy (p i) ((p i).limit / ((p i).width : ℝ)) + ε) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    change (common : ℝ) / ((scaleBlock (p i) (n i)).width * factor i : ℕ) < _
    rw [← hf i, Nat.mul_comm (factor i) (bits i), Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (by have := hf' i; positivity : (factor i : ℝ) ≠ 0)]
    exact hcost i
  have heq : ∑ i : Fin 61, (crossEntropy (p i) ((p i).limit / ((p i).width : ℝ)) + ε) =
      total + 61 * ε := by rw [sum_add_distrib]; simp [total]
  rw [heq] at hsum
  have hbScore := @stage_width_cost_real b
  simp only [blockWidth, parameters, Nat.mul_one] at hbScore
  rw [← hbScore]
  have : total / 4 < target := ht
  dsimp [ε] at hsum
  linarith

/-- The affine form of the cost separates a constant from the weighted
branch frequency. -/
theorem crossEntropy_affine (p : BlockParameters) (q : ℝ) :
    crossEntropy p q =
      (Real.log ((p.offWeight : ℝ) + p.onWeight) - Real.log p.offWeight +
        (Real.log p.offWeight - Real.log p.onWeight) * q) / Real.log 2 := by
  unfold crossEntropy
  congr 1
  ring

/-- A routing policy and an aggregate cross-entropy certificate supply
the block budget required by both whole-cube move-bound theorems. -/
theorem exists_certified_budget_of_crossEntropy (policy : RoutingPolicy)
    (p : Fin 61 → BlockParameters)
    (hw : ∀ i, 0 < (p i).width) (hk : ∀ i, (p i).limit ≤ (p i).width)
    (hb : ∀ i, 0 < (p i).onWeight) (ha : ∀ i, (p i).onWeight ≤ (p i).offWeight)
    (hd : ∀ i, 0 < (p i).denominator)
    (margin : ∀ i, (p i).width * ((p i).numerator / (16777216 * ((p i).denominator : ℚ))) <
      (p i).limit * (2 / 33554433))
    (rates : ∀ i, (p i).limit < (p i).width →
      ((univ.filter fun q : BalancedColoring =>
        bitAt policy q (refinedStageAt i) ^^ (p i).complement).card : ℝ) ≤
          ((p i).numerator / ((p i).denominator : ℝ)) * Fintype.card BalancedColoring)
    {target : ℝ}
    (ht : (∑ i : Fin 61, crossEntropy (p i) ((p i).limit / ((p i).width : ℝ))) / 4 < target) :
    ∃ b : BlockBudget, @CertifiedRates b _ policy ∧ ((@widthScore b : ℚ) : ℝ) / 4 < target := by
  obtain ⟨b, hn, hden, hc, hfull, hwidth⟩ :=
    exists_budget_of_crossEntropy p hw hk hb ha hd margin ht
  refine ⟨b, ?_, hwidth⟩
  intro i hi
  have hp : (p i).limit < (p i).width := by
    by_contra! hnot
    have he := hfull i (Nat.le_antisymm (hk i) hnot)
    change (b.stages i).limit < (b.stages i).width at hi
    omega
  change ((univ.filter fun q : BalancedColoring =>
    bitAt policy q (refinedStageAt i) ^^ (b.stages i).complement).card : ℝ) ≤
      ((b.stages i).numerator / ((b.stages i).denominator : ℝ)) * Fintype.card BalancedColoring
  rw [hn, hden, hc]
  exact rates i hp

/-- One aggregate bound on the attained cross-entropy suffices. The
affine frequency inflation accounts for the fixed tail-estimate tilt.
A stage whose inflated cutoff reaches the whole block uses a full block. -/
theorem exists_certified_budget_of_weighted_branches (policy : RoutingPolicy)
    (template : Fin 61 → BlockParameters)
    (hb : ∀ i, 0 < (template i).onWeight)
    (ha : ∀ i, (template i).onWeight ≤ (template i).offWeight)
    (hpop : 0 < Fintype.card BalancedColoring) {target : ℝ}
    (bound :
      let size := Fintype.card BalancedColoring
      let count (i : Fin 61) := (univ.filter fun q : BalancedColoring =>
        bitAt policy q (refinedStageAt i) ^^ (template i).complement).card
      (∑ i : Fin 61, crossEntropy (template i)
        (((33554433 : ℝ) * count i + 1) / (33554432 * size))) / 4 < target) :
    ∃ b : BlockBudget, @CertifiedRates b _ policy ∧ ((@widthScore b : ℚ) : ℝ) / 4 < target := by
  classical
  let size := Fintype.card BalancedColoring
  let count (i : Fin 61) := (univ.filter fun q : BalancedColoring =>
    bitAt policy q (refinedStageAt i) ^^ (template i).complement).card
  let w := 33554432 * size
  let cutoff (i : Fin 61) := 33554433 * count i + 1
  let p (i : Fin 61) : BlockParameters :=
    { template i with
      width := w
      limit := min (cutoff i) w
      numerator := if cutoff i < w then count i else 0
      denominator := size }
  have hw : 0 < w := Nat.mul_pos (by decide) hpop
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have margin (i : Fin 61) :
      (p i).width * ((p i).numerator / (16777216 * ((p i).denominator : ℚ))) <
        (p i).limit * (2 / 33554433) := by
    have hs : (size : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpop.ne'
    by_cases h : cutoff i < w
    · simp only [p, ite_eq_left h, min_eq_left h.le, w, cutoff]
      push_cast
      have hleft : (33554432 * (size : ℚ)) * ((count i : ℚ) / (16777216 * size)) =
          2 * (count i : ℚ) := by field_simp; ring
      rw [hleft]
      linarith
    · simp only [p, ite_eq_right h, min_eq_right (le_of_not_gt h), Nat.cast_zero, zero_div, mul_zero]
      positivity
  refine exists_certified_budget_of_crossEntropy policy p (fun _ => hw) (fun _ => min_le_right _ _)
    hb ha (fun _ => hpop) margin ?_ ?_
  · intro i hi
    have h : cutoff i < w := lt_of_not_ge fun hn => by
      change min (cutoff i) w < w at hi
      rw [min_eq_right hn] at hi
      exact (lt_irrefl w) hi
    simp only [p, ite_eq_left h]
    change (count i : ℝ) ≤ (count i : ℝ) / (size : ℝ) * (size : ℝ)
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hpop.ne')]
  · apply lt_of_le_of_lt _ bound
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    have hq : ((min (cutoff i) w : ℕ) : ℝ) / w ≤ (cutoff i : ℝ) / w :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_left (cutoff i) w) hw'.le
    have ha' : 0 < ((template i).onWeight : ℝ) := by exact_mod_cast hb i
    have hwgt : ((template i).onWeight : ℝ) ≤ (template i).offWeight := by exact_mod_cast ha i
    simp only [crossEntropy_affine, p]
    push_cast [w, cutoff] at hq
    push_cast [w, cutoff]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq
      (sub_nonneg.mpr (Real.log_le_log ha' hwgt)))

end Rubik.Cube.Slotnet61.Lookahead
