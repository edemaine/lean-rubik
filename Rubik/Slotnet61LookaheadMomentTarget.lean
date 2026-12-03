module

public import Rubik.Slotnet61LookaheadCrossEntropy
public import Rubik.Slotnet61LookaheadJointBudget
import Mathlib.Tactic

/-! A weighted branch-count target for the moment census. The logarithmic
estimates are certified using integer powers. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Filter
open scoped Topology

structure MomentEncoding where
  off : Nat
  on : Nat
  slope : Nat
  base : Nat
  complement : Bool

@[expose] def momentEncoding (i : Fin 61) : MomentEncoding :=
  match i.val with
  | 0 => ⟨207069592, 100000, 110159, 7, false⟩
  | 1 => ⟨6811497, 100000, 60899, 211, true⟩
  | 2 => ⟨107855, 100000, 1091, 9465, false⟩
  | 24 => ⟨18101933, 100000, 75000, 80, true⟩
  | 31 => ⟨6027550, 100000, 59135, 238, false⟩
  | 32 => ⟨2009270, 100000, 43286, 701, false⟩
  | 33 => ⟨489327, 100000, 22908, 2683, false⟩
  | 34 => ⟨773660, 100000, 29517, 1754, true⟩
  | 35 => ⟨143276, 100000, 5188, 7638, false⟩
  | 36 => ⟨238832, 100000, 12560, 5046, true⟩
  | 47 => ⟨3316293, 100000, 50515, 429, false⟩
  | 54 => ⟨3750991, 100000, 52292, 380, false⟩
  | _ => ⟨1, 1, 0, 10000, false⟩

def MomentEncoding.block (e : MomentEncoding) : BlockParameters :=
  ⟨1, 1, e.off, e.on, 0, 1, e.complement⟩

@[expose] noncomputable def momentBranchCount (policy : RoutingPolicy) (i : Fin 61) : Nat :=
  (univ.filter fun q : BalancedColoring =>
    bitAt policy q (refinedStageAt i) ^^ (momentEncoding i).complement).card

@[expose] noncomputable def momentWeightedCount (policy : RoutingPolicy) : Nat :=
  ∑ i : Fin 61, (momentEncoding i).slope * momentBranchCount policy i

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem momentEncoding_checked : ∀ i : Fin 61,
    let c := momentEncoding i
    0 < c.on ∧ c.on ≤ c.off ∧
      c.off ^ 10000 ≤ 2 ^ c.slope * c.on ^ 10000 ∧
      (c.off + c.on) ^ 10000 ≤ 2 ^ c.base * c.off ^ 10000 := by
  decide +kernel

private theorem logDiff_le_weight {a b v : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 10000 ≤ 2 ^ v * b ^ 10000) :
    Real.log a - Real.log b ≤ ((v : ℝ) / 10000) * Real.log 2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : (a : ℝ) ^ 10000 ≤ 2 ^ v * (b : ℝ) ^ 10000 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private theorem momentEncoding_bound (i : Fin 61) (q : ℝ) (hq : 0 ≤ q) :
    crossEntropy (momentEncoding i).block q ≤
      ((momentEncoding i).base + (momentEncoding i).slope * q) / 10000 := by
  obtain ⟨hb, ha, hs, hc⟩ := momentEncoding_checked i
  have hoff := hb.trans_le ha
  have hs' := logDiff_le_weight hoff hb hs
  have hc' := logDiff_le_weight (Nat.add_pos_left hoff _) hoff hc
  push_cast at hc'
  rw [crossEntropy_affine]
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  change Real.log (((momentEncoding i).off : ℝ) + (momentEncoding i).on) -
      Real.log (momentEncoding i).off +
        (Real.log (momentEncoding i).off - Real.log (momentEncoding i).on) * q ≤ _
  nlinarith only [hc', mul_le_mul_of_nonneg_right hs' hq]

/-- One bound on the weighted count suffices for the asymptotic target.
The threshold includes the tail-estimate inflation in the block budget. -/
theorem moment_budget_of_count (policy : RoutingPolicy)
    (hcount : momentWeightedCount policy ≤ 67767617115433279486) :
    ∃ b : BlockBudget, @CertifiedRates b _ policy ∧
      ((@widthScore b : ℚ) : ℝ) / 4 < 1349024 / 100000 := by
  have hp := jointColoring_card
  refine exists_certified_budget_of_weighted_branches policy
    (fun i => (momentEncoding i).block) (fun i => (momentEncoding_checked i).1)
    (fun i => (momentEncoding_checked i).2.1) (by rw [hp]; decide) ?_
  let count := momentBranchCount policy
  let q (i : Fin 61) : ℝ := ((33554433 : ℝ) * count i + 1) / (33554432 * 3246670537110000)
  dsimp only
  rw [hp]
  change (∑ i : Fin 61, crossEntropy (momentEncoding i).block (q i)) / 4 < _
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => momentEncoding_bound i (q i) (by dsimp [q]; positivity))
    (by norm_num))
  have hbase : (∑ i : Fin 61, (momentEncoding i).base) = 518632 := by decide +kernel
  have hslope : (∑ i : Fin 61, (momentEncoding i).slope) = 522550 := by decide +kernel
  have hsum : (∑ i : Fin 61, ((momentEncoding i).base +
        (momentEncoding i).slope * q i) / 10000) =
      (518632 + ((33554433 : ℝ) * momentWeightedCount policy + 522550) /
        (33554432 * 3246670537110000)) / 10000 := by
    rw [← sum_div, sum_add_distrib]
    congr 2
    · exact_mod_cast hbase
    · have hs : (∑ i : Fin 61, ((momentEncoding i).slope : ℝ)) = 522550 := by exact_mod_cast hslope
      have hm : (∑ i : Fin 61, ((momentEncoding i).slope : ℝ) * count i) =
          (momentWeightedCount policy : ℝ) := by
        unfold momentWeightedCount
        push_cast
        rfl
      have he (i : Fin 61) : ((momentEncoding i).slope : ℝ) * q i =
          (33554433 * (((momentEncoding i).slope : ℝ) * count i) + (momentEncoding i).slope) /
            (33554432 * 3246670537110000) := by
        dsimp only [q]
        ring
      simp_rw [he]
      rw [← sum_div, sum_add_distrib, ← mul_sum, hm, hs]
  rw [hsum]
  have h := (show (momentWeightedCount policy : ℝ) ≤ 67767617115433279486 by exact_mod_cast hcount)
  linarith

theorem even_cube_upper_of_moment_count (policy : RoutingPolicy)
    (hcount : momentWeightedCount policy ≤ 67767617115433279486) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (1349024 / 100000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨b, h, ht⟩ := moment_budget_of_count policy hcount
  let _ : BlockBudget := b
  exact even_cube_upper_of_rates_for ht h ε hε

theorem odd_cube_upper_of_moment_count (policy : RoutingPolicy)
    (hcount : momentWeightedCount policy ≤ 67767617115433279486) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m),
        Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (1349024 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  obtain ⟨b, h, ht⟩ := moment_budget_of_count policy hcount
  let _ : BlockBudget := b
  exact odd_cube_upper_of_rates_for ht h ε hε

end Rubik.Cube.Slotnet61.Lookahead
