module

public import Rubik.Slotnet61GridEnumeration
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute the first row and height of the sub-strip containing a given
active depth. Each calculation uses only the dimensions and depth index. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RowBlockRAM

open Cslib.WordRAM

abbrev row : Fin 10 := 0
abbrev active : Fin 10 := 1
abbrev superWidth : Fin 10 := 2
abbrev width : Fin 10 := 3
abbrev strip : Fin 10 := 4
abbrev start : Fin 10 := 5
abbrev stop : Fin 10 := 6
abbrev offset : Fin 10 := 7
abbrev first : Fin 10 := 8
abbrev height : Fin 10 := 9

def minimum (a b : Fin 10) : Code .standard 10 :=
  .branch (.lt a b) (.op (.copy a a)) (.op (.copy a b))

private theorem minimum_exec {W : ℕ} (x : Data 10) (a b : Fin 10) :
    ExecWithin W (minimum a b) x (x.set a (min (x.regs a) (x.regs b))) 3 := by
  unfold minimum
  by_cases h : x.regs a < x.regs b
  · rw [min_eq_left h.le]
    exact (ExecWithin.branch_pos (cond := .lt a b) h ExecWithin.copy).mono (by decide)
  · rw [min_eq_right (Nat.le_of_not_gt h)]
    exact ExecWithin.branch_neg (cond := .lt a b) h ExecWithin.copy

def findStrip : Code .standard 10 := ram[
  strip ← row / superWidth;
  start ← strip * superWidth;
  stop ← start + superWidth ]

def findBlock : Code .standard 10 := ram[
  offset ← row - start;
  offset ← offset / width;
  offset ← offset * width;
  first ← start + offset;
  height ← stop - first ]

def code : Code .standard 10 :=
  .seq findStrip (.seq (minimum stop active) (.seq findBlock (minimum height width)))

theorem exec {w r d W b : ℕ} (x : Data 10)
    (hr : x.regs row = r) (ha : x.regs active = d)
    (hW : x.regs superWidth = W) (hb : x.regs width = b)
    (hactive : r < d) (hp : 0 < W)
    (hspace : Fits w (d + W)) :
    ∃ y, ExecWithin w code x y 14 ∧ y.mem = x.mem ∧
      y.regs strip = r / W ∧ y.regs first = rowBlockStart d W b r ∧
      y.regs height = rowBlockHeight d W b r := by
  let k := r / W
  let lo := k * W
  let hi := lo + W
  let clipped := min hi d
  let j := r - lo
  let p := j / b
  let off := p * b
  let s := lo + off
  let h := clipped - s
  have hlo : lo ≤ r := Nat.div_mul_le_self ..
  have hstart : stripStart d W k = lo := min_eq_right (hlo.trans hactive.le)
  have hend : stripEnd d W k = clipped := by
    simp only [stripEnd, clipped, hi, lo, Nat.add_mul, Nat.one_mul, Nat.min_comm]
  have hi' : r < clipped := by rw [← hend]; exact (strip_contains_row hactive hp).2
  have off_le : off ≤ j := Nat.div_mul_le_self ..
  have hfirst : s = rowBlockStart d W b r := by
    simp only [s, off, p, j, rowBlockStart, rowBlockIndex, substripStart, ← hstart, k]
  have hheight : min h b = rowBlockHeight d W b r := by
    have hidx : rowBlockIndex d W b r = p := by
      unfold rowBlockIndex
      rw [hstart]
    unfold rowBlockHeight substripHeight stripHeight
    change min (clipped - (lo + off)) b =
      min b (stripEnd d W k - stripStart d W k - rowBlockIndex d W b r * b)
    rw [hend, hstart, hidx]
    change min (clipped - (lo + off)) b = min b (clipped - lo - off)
    rw [Nat.sub_sub, Nat.min_comm]
  have hkFit : Fits w k := hspace.of_le ((Nat.div_le_self ..).trans (by omega))
  have hloFit : Fits w lo := hspace.of_le (by omega)
  have hhiFit : Fits w hi := hspace.of_le (by dsimp [hi]; omega)
  let a := (x.set strip k).set start lo |>.set stop hi
  have ea : ExecWithin w findStrip x a 3 := by
    unfold findStrip
    ram_eval [a, k, lo, hi, hr, hW, hkFit, hloFit, hhiFit]
  let a' := a.set stop clipped
  have ea' : ExecWithin w (minimum stop active) a a' 3 := by
    have h₁ : a.regs stop = hi := by simp [a]
    have h₂ : a.regs active = d := by simpa +decide [a] using ha
    simpa only [h₁, h₂, a', clipped] using (minimum_exec (W := w) a stop active)
  have hjFit : Fits w j := hspace.of_le (by dsimp [j]; omega)
  have hpFit : Fits w p := hjFit.of_le (Nat.div_le_self ..)
  have hoFit : Fits w off := hjFit.of_le off_le
  have hsFit : Fits w s := hspace.of_le (by dsimp [s, j] at *; omega)
  have hhFit : Fits w h := hspace.of_le (by dsimp [h, clipped]; omega)
  let v := (a'.set offset j).set offset p |>.set offset off |>.set first s |>.set height h
  have ev : ExecWithin w findBlock a' v 5 := by
    have h₀ : a'.regs row = r := by simpa +decide [a, a'] using hr
    have h₁ : a'.regs start = lo := by simp +decide [a, a']
    have h₂ : a'.regs width = b := by simpa +decide [a, a'] using hb
    have h₃ : a'.regs stop = clipped := by simp [a']
    unfold findBlock
    ram_eval [v, j, p, off, s, h, h₀, h₁, h₂, h₃, hjFit, hpFit, hoFit, hsFit, hhFit]
  let y := v.set height (min h b)
  have ey : ExecWithin w (minimum height width) v y 3 := by
    have h₁ : v.regs height = h := by simp [v]
    have h₂ : v.regs width = b := by simpa +decide [v, a', a] using hb
    simpa only [h₁, h₂, y] using (minimum_exec (W := w) v height width)
  refine ⟨y, ea.seq (ea'.seq (ev.seq ey)), rfl, ?_, ?_, ?_⟩
  · simp +decide [y, v, a', a, k]
  · simpa +decide [y, v, a', a] using hfirst
  · simpa +decide [y, v, a', a] using hheight

end Rubik.Cube.Slotnet61.RowBlockRAM
