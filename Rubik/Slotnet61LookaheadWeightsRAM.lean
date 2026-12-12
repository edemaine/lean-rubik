module

public import Rubik.Slotnet61LookaheadScores
public import Rubik.Slotnet61WeightTable
import Mathlib.Tactic

/-! Generate the per-height score weights and initial products. The same
RAM loops used by the basic solver accept the lookahead factors. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Scores

open Cslib.WordRAM

def wordWidth (m u : ℕ) : ℕ := 128 * (exponent u + 1) + 8 * ((m + 1).log2 + 1) + 128

theorem width_le {m u : ℕ} (hu : defaultBits * u ≤ (m + 1).log2) :
    wordWidth m u ≤ 1920264 * ((m + 1).log2 + 1) := by
  have he := exponent_bound hu
  unfold wordWidth
  change exponent u ≤ 15000 * (m + 1).log2 at he
  omega

def height (m u : ℕ) (i : Fin 61) : ℕ := min m (blockWidth i u)

def seed (u : ℕ) (i : Fin 61) : ℕ :=
  inverse ^ blockLimit i u * den ^ (exponent u - blockLimit i u)

private theorem power_bound (j k : ℕ) (hk : k ≤ j) :
    inverse ^ k * den ^ (j - k) ≤ 2 ^ (128 * j) := by
  calc
    _ ≤ (2 ^ 128) ^ k * (2 ^ 128) ^ (j - k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk, ← pow_mul]

theorem seed_le (u : ℕ) (i : Fin 61) : seed u i ≤ 2 ^ (128 * exponent u) := by
  have hc : blockLimit i u ≤ exponent u := by
    simpa only [Nat.zero_add] using (exponent_le (i := i) (u := u) (h := 0) (Nat.zero_le _))
  exact power_bound _ _ hc

theorem seed_exec {m u W : ℕ} (i : Fin 61) (x : Data 7)
    (hr : IntegerScores.WeightSeedRAM.RegistersFor x (exponent u) (blockLimit i u) inverse den)
    (hc : x.regs IntegerScores.WeightSeedRAM.cursor = 0) (hs : x.regs IntegerScores.WeightSeedRAM.scale = 1)
    (hw : wordWidth m u ≤ W) :
    ∃ y, ExecWithin W IntegerScores.WeightSeedRAM.code x y (6 * exponent u + 2) ∧
      y.mem = x.mem ∧ y.regs IntegerScores.WeightSeedRAM.scale = seed u i := by
  have hcut : blockLimit i u ≤ exponent u := by
    simpa only [Nat.zero_add] using (exponent_le (i := i) (u := u) (h := 0) (Nat.zero_le _))
  have hw' : 128 * exponent u < W := by unfold wordWidth at hw; omega
  have hfit (j : ℕ) (hj : j ≤ exponent u) : Fits W (IntegerScores.WeightSeedRAM.partialSeedFor inverse den (blockLimit i u) j) := by
    unfold IntegerScores.WeightSeedRAM.partialSeedFor
    have he : j - blockLimit i u = j - min j (blockLimit i u) := by omega
    rw [he]
    exact (power_bound _ _ (min_le_left ..)).trans_lt
      (Nat.pow_lt_pow_right (by decide) ((Nat.mul_le_mul_left _ hj).trans_lt hw'))
  exact IntegerScores.WeightSeedRAM.execFor x hr hc hs hcut
    (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (by omega))) hfit

theorem table_exec {m u W out : ℕ} (i : Fin 61) (x : Data 12)
    (hr : ColumnWeightTableRAM.Registers x (height m u i + 1) out (unset i) den)
    (hc : x.regs ColumnWeightTableRAM.cursor = 0) (hp : x.regs ColumnWeightTableRAM.product = 1)
    (hs : x.regs ColumnWeightTableRAM.scale = seed u i) (hw : wordWidth m u ≤ W)
    (haddr : Fits W (out + 2 * (height m u i + 1) + 2)) :
    ∃ y, ExecWithin W ColumnWeightTableRAM.code x y (11 * (height m u i + 1) + 2) ∧
      (∀ h ≤ height m u i, y.mem (out + 2 * h) = unset i ^ h ∧
        y.mem (out + 2 * h + 1) = weight u h (blockLimit i u)) ∧
      ∀ a, a < out ∨ out + 2 * (height m u i + 1) ≤ a → y.mem a = x.mem a := by
  let h := height m u i
  let c := blockLimit i u
  have hmax : h + c ≤ exponent u := exponent_le (min_le_right ..)
  have hcard : h ≤ m := min_le_left ..
  have hprod : Fits W (unset i ^ (h + 1)) := by
    apply (Nat.pow_le_pow_left ((unset_le i).trans (by decide : 2 * den ≤ 2 ^ 128)) _).trans_lt
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold wordWidth at hw
    omega
  let q := (m + 1).log2 + 1
  have hm : m + 1 < 2 ^ q := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hm' : h + 2 ≤ 2 ^ q := by omega
  have hscale : Fits W ((h + 2) * seed u i) := by
    apply (Nat.mul_le_mul hm' (seed_le u i)).trans_lt
    rw [← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    unfold wordWidth at hw
    dsimp [q]
    omega
  obtain ⟨y, hy, hvals, hf⟩ := ColumnWeightTableRAM.exec x hr hc hp
    (by simpa only [ColumnWeightTableRAM.scaleAt, Nat.sub_zero, seed] using hs)
    (unset_pos i) den_pos (show h + 1 ≤ exponent u - c + 1 by omega) haddr hprod
    (by simpa only [ColumnWeightTableRAM.scaleAt, Nat.sub_zero, seed] using hscale)
  refine ⟨y, hy, ?_, hf⟩
  intro j hj
  obtain ⟨ha, hb⟩ := hvals j (Nat.lt_succ_of_le hj)
  refine ⟨ha, hb.trans ?_⟩
  unfold ColumnWeightTableRAM.scaleAt weight
  rw [Nat.sub_sub, Nat.add_comm c j, Nat.mul_assoc]

end Rubik.Cube.Slotnet61.Lookahead.Scores
