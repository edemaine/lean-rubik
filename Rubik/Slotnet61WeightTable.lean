module

public import Rubik.ColumnWeightTableRAM
public import Rubik.Slotnet61IntegerSelection
import Mathlib.Tactic

/-! The weight table supplies the initial cache value and the common trial
weight for every possible height of a sub-strip. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Cslib.WordRAM

theorem product_unset {m : ℕ} (i : Fin 61) (scramble : List (Move m)) (rows : Finset (Fin m))
    (c : Fin m) (a : EvenWires) :
    product i scramble rows c (fun _ => none) a = unset i ^ rows.card := by
  simp only [product, factor, Option.elim_none, Finset.prod_const]

def tableHeight (m u : ℕ) (i : Fin 61) : ℕ := min m (substripWidth i u)

def weightSeed (i : Fin 61) (u : ℕ) : ℕ :=
  inverse ^ substripLimit i u * den ^ (11440 * u - substripLimit i u)

private theorem weight_table_formula (u : ℕ) (i : Fin 61) (h : ℕ) :
    h * ColumnWeightTableRAM.scaleAt (inverse ^ substripLimit i u) den
      (11440 * u - substripLimit i u) h =
      weight (11440 * u) h (substripLimit i u) := by
  unfold ColumnWeightTableRAM.scaleAt weight
  rw [Nat.sub_sub, Nat.add_comm (substripLimit i u) h, Nat.mul_assoc]

/-- Build a table for one stage in linear time in the width. Each event can
then obtain its initial product and score weight with two reads. -/
theorem exec_weight_table {m u W out : ℕ} (i : Fin 61) (x : Data 12)
    (hr : ColumnWeightTableRAM.Registers x (tableHeight m u i + 1) out (unset i) den)
    (hc : x.regs ColumnWeightTableRAM.cursor = 0)
    (hp : x.regs ColumnWeightTableRAM.product = 1)
    (hs : x.regs ColumnWeightTableRAM.scale = weightSeed i u)
    (hwidth : scoreWordWidth m u ≤ W)
    (hspace : Fits W (out + 2 * (tableHeight m u i + 1) + 2)) :
    ∃ y, ExecWithin W ColumnWeightTableRAM.code x y (11 * (tableHeight m u i + 1) + 2) ∧
      (∀ h ≤ tableHeight m u i, y.mem (out + 2 * h) = unset i ^ h ∧
        y.mem (out + 2 * h + 1) = weight (11440 * u) h (substripLimit i u)) ∧
      ∀ a, a < out ∨ out + 2 * (tableHeight m u i + 1) ≤ a → y.mem a = x.mem a := by
  let h := tableHeight m u i
  let B := 11440 * u
  let cutoff := substripLimit i u
  have hcard : h ≤ m := min_le_left ..
  have hmax : h + cutoff ≤ B := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      block_exponent_le i u (Finset.univ : Finset (Fin h))
        (by rw [Finset.card_univ, Fintype.card_fin]
            exact min_le_right m (substripWidth i u))
  have hu : unset i ≤ 2 * den := by
    unfold unset
    split_ifs <;> norm_num [den]
  have hd : 2 * den ≤ 2 ^ 44 := by norm_num [den]
  have hprod : Fits W (unset i ^ (h + 1)) := by
    apply (Nat.pow_le_pow_left (hu.trans hd) _).trans_lt
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have hw : 44 * (B + 1) < scoreWordWidth m u := by unfold scoreWordWidth; dsimp [B]; omega
    exact (Nat.mul_le_mul_left _ (by omega : h + 1 ≤ B + 1)).trans_lt (hw.trans_le hwidth)
  have hi : inverse ≤ 2 * den := by decide
  have hseed : weightSeed i u ≤ (2 ^ 44) ^ B := by
    change inverse ^ cutoff * den ^ (B - cutoff) ≤ _
    calc
      _ ≤ (2 ^ 44) ^ cutoff * (2 ^ 44) ^ (B - cutoff) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hi.trans hd) _) (Nat.pow_le_pow_left (by omega : den ≤ 2 ^ 44) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (show cutoff ≤ B by omega)]
  let l := (m + 1).log2 + 1
  have hm : m + 1 < 2 ^ l := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hm' : h + 2 ≤ 2 ^ (l + 1) := by
    rw [pow_succ]
    omega
  have hweight : Fits W ((h + 1 + 1) * weightSeed i u) := by
    apply (Nat.mul_le_mul hm' hseed).trans_lt
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have hlo : l + 1 + 44 * B < scoreWordWidth m u := by unfold scoreWordWidth; dsimp [l, B]; omega
    exact hlo.trans_le hwidth
  obtain ⟨y, hy, hvals, hframe⟩ := ColumnWeightTableRAM.exec x hr hc hp
    (by simpa only [ColumnWeightTableRAM.scaleAt, Nat.sub_zero, weightSeed] using hs)
    (unset_pos i) den_pos (by omega : h + 1 ≤ B - cutoff + 1) hspace hprod
    (by simpa only [ColumnWeightTableRAM.scaleAt, Nat.sub_zero, weightSeed] using hweight)
  refine ⟨y, hy, ?_, hframe⟩
  intro a ha
  obtain ⟨hinit, hval⟩ := hvals a (Nat.lt_succ_of_le ha)
  exact ⟨hinit, hval.trans (weight_table_formula u i a)⟩

end Rubik.Cube.Slotnet61.IntegerScores
