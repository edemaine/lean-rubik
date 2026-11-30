module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Fill a contiguous range with a constant or with successive ranks. -/

@[expose] public section

namespace Rubik.WordRangeFill

open Cslib.WordRAM

abbrev cursor : Fin 5 := 0
abbrev limit : Fin 5 := 1
abbrev value : Fin 5 := 2
abbrev increment : Fin 5 := 3
abbrev one : Fin 5 := 4

def step : Code .standard 5 := ram[
  *cursor ← value;
  value ← value + increment;
  cursor ← cursor + one ]

def code : Code .standard 5 := .loop (.lt cursor limit) step

theorem exec {w base n first delta : ℕ} (x : Data 5)
    (hc : x.regs cursor = base) (hl : x.regs limit = base + n)
    (hv : x.regs value = first) (hd : x.regs increment = delta) (h1 : x.regs one = 1)
    (ha : Fits w (base + n)) (hf : Fits w (first + n * delta)) :
    ∃ y, ExecWithin w code x y (5 * n + 2) ∧
      (∀ i < n, y.mem (base + i) = first + i * delta) ∧
      ∀ a, a < base ∨ base + n ≤ a → y.mem a = x.mem a := by
  let P (endAddr : ℕ) (y : Data 5) : Prop :=
    base ≤ endAddr ∧ y.regs limit = base + n ∧ y.regs increment = delta ∧ y.regs one = 1 ∧
    y.regs value = first + (endAddr - base) * delta ∧
    (∀ i < endAddr - base, y.mem (base + i) = first + i * delta) ∧
    ∀ a, a < base ∨ endAddr ≤ a → y.mem a = x.mem a
  have hstep (y : Data 5) (hy : P (y.regs cursor) y) (hn : y.regs cursor < base + n) :
      ∃ z, ExecWithin w step y z 3 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyBase, hyLim, hyDelta, hyOne, hyVal, hyPrefix, hyFrame⟩ := hy
    let p := y.regs cursor
    let j := p - base
    let v := first + j * delta
    have hsplit : base + j = p := by dsimp [j, p]; omega
    have hj : j + 1 ≤ n := by omega
    have hnext : v + delta = first + (p + 1 - base) * delta := by
      have he : p + 1 - base = j + 1 := by dsimp [j]; omega
      rw [he, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    have hvalue : Fits w (v + delta) := hf.of_le (by
      rw [hnext]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have hp : Fits w (p + 1) := ha.of_le (by omega)
    let z := (y.write p v).set value (v + delta) |>.set cursor (p + 1)
    have he : ExecWithin w step y z 3 := by
      unfold step
      ram_eval [z, p, j, v, hyVal, hyDelta, hyOne, hvalue, hp]
    have hm : z.mem = Function.update y.mem p v := rfl
    refine ⟨z, he, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [z, p]⟩
    · simpa +decide [z] using hyLim
    · simpa +decide [z] using hyDelta
    · simpa +decide [z] using hyOne
    · simpa +decide [z, p] using hnext
    · intro i hi
      rw [hm]
      by_cases h : i = j
      · subst i
        rw [hsplit, Function.update_self]
      · rw [Function.update_of_ne (by omega : base + i ≠ p)]
        exact hyPrefix i (by change i < j; omega)
    · intro a h
      rw [hm, Function.update_of_ne (by omega : a ≠ p)]
      exact hyFrame a (by omega)
  have hx : P (x.regs cursor) x := by
    rw [hc]
    exact ⟨le_rfl, hl, hd, h1, by simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using hv,
      fun i hi => (Nat.not_lt_zero i (by simpa only [Nat.sub_self] using hi)).elim, fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.2.1) hstep (by omega) hx
  refine ⟨y, by simpa only [code, hc, Nat.add_sub_cancel_left, Nat.mul_comm] using he, ?_, hy.2.2.2.2.2.2⟩
  intro i hi
  apply hy.2.2.2.2.2.1
  simpa only [Nat.add_sub_cancel_left] using hi

end Rubik.WordRangeFill
