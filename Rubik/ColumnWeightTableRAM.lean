module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Tabulate the initial products and common score weights by block height.
The product grows by multiplication and the weight scale decreases by an
exact division. These tables are shared by all events of a stage. -/

@[expose] public section

namespace Rubik.ColumnWeightTableRAM

open Cslib.WordRAM

abbrev cursor : Fin 12 := 0
abbrev limit : Fin 12 := 1
abbrev dest : Fin 12 := 2
abbrev product : Fin 12 := 3
abbrev scale : Fin 12 := 4
abbrev multiplier : Fin 12 := 5
abbrev divisor : Fin 12 := 6
abbrev one : Fin 12 := 7
abbrev two : Fin 12 := 8
abbrev addr : Fin 12 := 9
abbrev weighted : Fin 12 := 10

def step : Code .standard 12 := ram[
  addr ← two * cursor;
  addr ← dest + addr;
  *addr ← product;
  addr ← addr + one;
  weighted ← cursor * scale;
  *addr ← weighted;
  product ← product * multiplier;
  scale ← scale / divisor;
  cursor ← cursor + one ]

def code : Code .standard 12 := .loop (.lt cursor limit) step

structure Registers (x : Data 12) (n out mul div : ℕ) : Prop where
  count : x.regs limit = n
  base : x.regs dest = out
  grow : x.regs multiplier = mul
  shrink : x.regs divisor = div
  constOne : x.regs one = 1
  constTwo : x.regs two = 2

def scaleAt (seed div exponent height : ℕ) : ℕ := seed * div ^ (exponent - height)

theorem exec {W n out mul div exponent seed : ℕ} (x : Data 12)
    (hr : Registers x n out mul div) (hc : x.regs cursor = 0) (hp : x.regs product = 1)
    (hs : x.regs scale = scaleAt seed div exponent 0)
    (hm : 0 < mul) (hd : 0 < div) (hn : n ≤ exponent + 1)
    (hspace : Fits W (out + 2 * n + 2))
    (hprod : Fits W (mul ^ n)) (hscale : Fits W ((n + 1) * scaleAt seed div exponent 0)) :
    ∃ y, ExecWithin W code x y (11 * n + 2) ∧
      (∀ i < n, y.mem (out + 2 * i) = mul ^ i ∧
        y.mem (out + 2 * i + 1) = i * scaleAt seed div exponent i) ∧
      ∀ a, a < out ∨ out + 2 * n ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 12) : Prop :=
    Registers y n out mul div ∧ y.regs product = mul ^ j ∧
    (j ≤ exponent → y.regs scale = scaleAt seed div exponent j) ∧
    (∀ i < j, y.mem (out + 2 * i) = mul ^ i ∧
      y.mem (out + 2 * i + 1) = i * scaleAt seed div exponent i) ∧
    ∀ a, a < out ∨ out + 2 * j ≤ a → y.mem a = x.mem a
  have hbody (y : Data 12) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 9 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨⟨hn', ho, hmul, hdiv, h1, h2⟩, hyp, hys, hpre, hframe⟩ := hy
    let j := y.regs cursor
    let a := out + 2 * j
    let p := mul ^ j
    let s := scaleAt seed div exponent j
    let v := j * s
    have he : j ≤ exponent := by omega
    have hs' : y.regs scale = s := hys he
    have hbound (i : ℕ) (hi : i ≤ out + 2 * n + 2) := hspace.of_le hi
    have hpow : Fits W (mul ^ (j + 1)) := hprod.of_le (Nat.pow_le_pow_right hm (by omega))
    have hsf : s ≤ scaleAt seed div exponent 0 := by
      unfold s scaleAt
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.sub_le_sub_left (Nat.zero_le j) _))
    have hv : Fits W v := hscale.of_le (Nat.mul_le_mul (by omega) hsf)
    have hsn : Fits W (s / div) := hscale.of_le ((Nat.div_le_self ..).trans
      (hsf.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have ha₀ : Fits W (2 * j) := hbound _ (by omega)
    have ha : Fits W a := hbound _ (by dsimp [a]; omega)
    have ha₁ : Fits W (a + 1) := hbound _ (by dsimp [a]; omega)
    have hjFit : Fits W (j + 1) := hbound _ (by omega)
    let z := (y.set addr (2 * j)).set addr a |>.write a p |>.set addr (a + 1)
      |>.set weighted v |>.write (a + 1) v |>.set product (mul ^ (j + 1))
      |>.set scale (s / div) |>.set cursor (j + 1)
    have hstep : ExecWithin W step y z 9 := by
      have hm' : p * mul = mul ^ (j + 1) := (pow_succ ..).symm
      unfold step
      ram_eval [z, a, p, j, s, v, ho, h1, h2, hyp, hmul, hdiv, hs', hm', hpow, hv, hsn,
        ha₀, ha, ha₁, hjFit]
    have hm : z.mem = Function.update (Function.update y.mem a p) (a + 1) v := rfl
    refine ⟨z, hstep, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, by simp [z, j]⟩
    · simpa +decide [z] using hn'
    · simpa +decide [z] using ho
    · simpa +decide [z] using hmul
    · simpa +decide [z] using hdiv
    · simpa +decide [z] using h1
    · simpa +decide [z] using h2
    · simp +decide [z, j]
    · intro hj'
      have hsub : exponent - j = exponent - (j + 1) + 1 := by omega
      have hscale' : s / div = scaleAt seed div exponent (j + 1) := by
        dsimp only [s, scaleAt]
        rw [hsub, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hd]
      simpa +decide [z, j] using hscale'
    · intro i hi
      rw [hm]
      by_cases heq : i = j
      · subst i
        simp [a, p, v, s, Function.update_of_ne (by omega : a ≠ a + 1)]
      · have hlt : i < j := by omega
        have hn₀ : out + 2 * i ≠ a := by dsimp [a]; omega
        have hn₁ : out + 2 * i ≠ a + 1 := by dsimp [a]; omega
        have hn₂ : out + 2 * i + 1 ≠ a := by dsimp [a]; omega
        have hn₃ : out + 2 * i + 1 ≠ a + 1 := by dsimp [a]; omega
        rw [Function.update_of_ne hn₁, Function.update_of_ne hn₀,
          Function.update_of_ne hn₃, Function.update_of_ne hn₂]
        exact hpre i hlt
    · intro b hb
      rw [hm, Function.update_of_ne (show b ≠ a + 1 by dsimp [a]; omega),
        Function.update_of_ne (show b ≠ a by dsimp [a]; omega)]
      exact hframe b (by omega)
  have hstart : P (x.regs cursor) x := by
    rw [hc]
    exact ⟨hr, by simpa only [pow_zero] using hp, fun _ => hs, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.count) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2⟩

end Rubik.ColumnWeightTableRAM
