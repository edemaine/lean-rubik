module

public import Rubik.ColumnWeightTableRAM
public import Rubik.Slotnet61IntegerSelection
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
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

theorem weightSeed_le (i : Fin 61) (u : ℕ) : weightSeed i u ≤ (2 ^ 56) ^ (11440 * u) := by
  have hcut : substripLimit i u ≤ 11440 * u := by
    simpa using block_exponent_le i u (∅ : Finset (Fin 0)) (by simp)
  have hi : inverse ≤ 2 ^ 56 := by decide
  have hd : den ≤ 2 ^ 56 := by decide
  unfold weightSeed
  calc
    _ ≤ (2 ^ 56) ^ substripLimit i u * (2 ^ 56) ^ (11440 * u - substripLimit i u) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hcut]

namespace WeightSeedRAM

abbrev cursor : Fin 7 := 0
abbrev limit : Fin 7 := 1
abbrev cutoff : Fin 7 := 2
abbrev scale : Fin 7 := 3
abbrev inverseReg : Fin 7 := 4
abbrev denReg : Fin 7 := 5
abbrev one : Fin 7 := 6

def chooseFactor : Code .standard 7 :=
  .branch (.lt cursor cutoff) (ram[ scale ← scale * inverseReg ]) (ram[ scale ← scale * denReg ])

def step : Code .standard 7 := .seq chooseFactor (ram[ cursor ← cursor + one ])

def code : Code .standard 7 := .loop (.lt cursor limit) step

def partialSeedFor (large small c j : ℕ) : ℕ := large ^ min j c * small ^ (j - c)

private theorem partialSeedFor_succ (large small c j : ℕ) :
    partialSeedFor large small c (j + 1) = partialSeedFor large small c j * (if j < c then large else small) := by
  unfold partialSeedFor
  split
  · have h₁ : min (j + 1) c = j + 1 := min_eq_left (by omega)
    have h₂ : min j c = j := min_eq_left (by omega)
    have h₃ : j + 1 - c = 0 := by omega
    have h₄ : j - c = 0 := by omega
    rw [h₁, h₂, h₃, h₄, pow_zero, Nat.mul_one, Nat.mul_one, pow_succ]
  · have h₁ : min (j + 1) c = c := min_eq_right (by omega)
    have h₂ : min j c = c := min_eq_right (by omega)
    have h₃ : j + 1 - c = (j - c) + 1 := by omega
    rw [h₁, h₂, h₃, pow_succ, Nat.mul_assoc]

def partialSeed (c j : ℕ) : ℕ := partialSeedFor inverse den c j

structure RegistersFor (x : Data 7) (B c largeValue smallValue : ℕ) : Prop where
  total : x.regs limit = B
  splitAt : x.regs cutoff = c
  large : x.regs inverseReg = largeValue
  small : x.regs denReg = smallValue
  constOne : x.regs one = 1

/-- Run the seed loop with the two integer factors supplied in registers. -/
theorem execFor {w B c large small : ℕ} (x : Data 7)
    (hr : RegistersFor x B c large small)
    (hc : x.regs cursor = 0) (hs : x.regs scale = 1)
    (hcut : c ≤ B) (hmem : Fits w B)
    (hfit : ∀ j ≤ B, Fits w (partialSeedFor large small c j)) :
    ∃ y, ExecWithin w code x y (6 * B + 2) ∧
      y.mem = x.mem ∧ y.regs scale = large ^ c * small ^ (B - c) := by
  let P (j : ℕ) (y : Data 7) :=
    RegistersFor y B c large small ∧ y.regs scale = partialSeedFor large small c j ∧ y.mem = x.mem
  have hstep (y : Data 7) (hy : P (y.regs cursor) y) (hj : y.regs cursor < B) :
      ∃ z, ExecWithin w step y z 4 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨⟨hn, hcut', hinv, hden, h1⟩, hscale, hmy⟩ := hy
    let j := y.regs cursor
    change y.regs scale = partialSeedFor large small c j at hscale
    let a := y.set scale (partialSeedFor large small c (j + 1))
    have he : ExecWithin w chooseFactor y a 3 := by
      have hf := hfit (j + 1) (by omega)
      by_cases h : j < c
      · have hmul : partialSeedFor large small c j * large = partialSeedFor large small c (j + 1) := by
          rw [partialSeedFor_succ, ite_eq_left h]
        have hbody : ExecWithin w (ram[ scale ← scale * inverseReg ]) y a 1 := by
          ram_eval [a, hscale, hinv, hmul, hf]
        exact (ExecWithin.branch_pos (cond := .lt cursor cutoff)
          (by simpa only [Cond.Holds, hcut'] using h) hbody).mono (by decide)
      · have hmul : partialSeedFor large small c j * small = partialSeedFor large small c (j + 1) := by
          rw [partialSeedFor_succ, ite_eq_right h]
        have hbody : ExecWithin w (ram[ scale ← scale * denReg ]) y a 1 := by
          ram_eval [a, hscale, hden, hmul, hf]
        exact (ExecWithin.branch_neg (cond := .lt cursor cutoff)
          (by simpa only [Cond.Holds, hcut'] using h) hbody).mono (by decide)
    let z := a.set cursor (j + 1)
    have hz : ExecWithin w (ram[ cursor ← cursor + one ]) a z 1 := by
      have hj' : a.regs cursor = j := by simp +decide [a, j]
      have h1' : a.regs one = 1 := by simpa +decide [a] using h1
      have hf := hmem.of_le (show j + 1 ≤ B by omega)
      ram_eval [z, hj', h1', hf]
    refine ⟨z, he.seq hz, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hmy⟩, by simp [z, j]⟩
    · simpa +decide [z, a] using hn
    · simpa +decide [z, a] using hcut'
    · simpa +decide [z, a] using hinv
    · simpa +decide [z, a] using hden
    · simpa +decide [z, a] using h1
    · simp +decide [z, a, j]
  have hstart : P (x.regs cursor) x := ⟨hr, by simp [hc, hs, partialSeedFor], rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.total) hstep (by omega) hstart
  refine ⟨y, ?_, hy.2.2, hy.2.1.trans ?_⟩
  · simpa [code, hc, Nat.mul_comm] using he
  · exact congrArg (fun k => large ^ k * small ^ (B - c)) (min_eq_right hcut)

abbrev Registers (x : Data 7) (B c : ℕ) : Prop := RegistersFor x B c inverse den

/-- Compute the common seed for one stage using one multiplication per exponent unit. -/
theorem exec {m u w : ℕ} (i : Fin 61) (x : Data 7)
    (hr : Registers x (11440 * u) (substripLimit i u))
    (hc : x.regs cursor = 0) (hs : x.regs scale = 1) (hw : scoreWordWidth m u ≤ w) :
    ∃ y, ExecWithin w code x y (6 * (11440 * u) + 2) ∧
      y.mem = x.mem ∧ y.regs scale = weightSeed i u := by
  let B := 11440 * u
  let c := substripLimit i u
  have hcut : c ≤ B := by
    simpa using block_exponent_le i u (∅ : Finset (Fin 0)) (by simp)
  have hsize : 56 * B < w := lt_of_lt_of_le (by unfold scoreWordWidth; dsimp [B]; omega) hw
  have hmem : Fits w B := lt_trans (by
    have hpow : 56 * B < 2 ^ (56 * B) := Nat.lt_two_pow_self
    exact lt_of_le_of_lt (by omega) hpow) (Nat.pow_lt_pow_right (by decide) hsize)
  have hfit (j : ℕ) (hj : j ≤ B) : Fits w (partialSeed c j) := by
    have hi : inverse ≤ 2 ^ 56 := by decide
    have hd : den ≤ 2 ^ 56 := by decide
    unfold partialSeed
    calc
      _ ≤ (2 ^ 56) ^ min j c * (2 ^ 56) ^ (j - c) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (Nat.pow_le_pow_left hd _)
      _ = 2 ^ (56 * j) := by
        rw [← pow_add, ← pow_mul, show min j c + (j - c) = j by omega]
      _ < _ := Nat.pow_lt_pow_right (by decide) ((Nat.mul_le_mul_left _ hj).trans_lt hsize)
  exact execFor x hr hc hs hcut hmem hfit

end WeightSeedRAM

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
  have hu := unset_le i
  have hd : 2 * den ≤ 2 ^ 56 := by norm_num [den]
  have hprod : Fits W (unset i ^ (h + 1)) := by
    apply (Nat.pow_le_pow_left (hu.trans hd) _).trans_lt
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have hw : 56 * (B + 1) < scoreWordWidth m u := by unfold scoreWordWidth; dsimp [B]; omega
    exact (Nat.mul_le_mul_left _ (by omega : h + 1 ≤ B + 1)).trans_lt (hw.trans_le hwidth)
  have hseed : weightSeed i u ≤ (2 ^ 56) ^ B := weightSeed_le i u
  let l := (m + 1).log2 + 1
  have hm : m + 1 < 2 ^ l := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hm' : h + 2 ≤ 2 ^ (l + 1) := by
    rw [pow_succ]
    omega
  have hweight : Fits W ((h + 1 + 1) * weightSeed i u) := by
    apply (Nat.mul_le_mul hm' hseed).trans_lt
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have hlo : l + 1 + 56 * B < scoreWordWidth m u := by unfold scoreWordWidth; dsimp [l, B]; omega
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
