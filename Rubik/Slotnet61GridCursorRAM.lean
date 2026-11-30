module

public import Rubik.Slotnet61RowBlockRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Iterate the schedule by strip number and block number using word-sized indices. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridCursorRAM

open Cslib.WordRAM

abbrev strip : Fin 14 := 0
abbrev index : Fin 14 := 1
abbrev active : Fin 14 := 2
abbrev superWidth : Fin 14 := 3
abbrev width : Fin 14 := 4
abbrev one : Fin 14 := 5
abbrev lo : Fin 14 := 6
abbrev hi : Fin 14 := 7
abbrev total : Fin 14 := 8
abbrev count : Fin 14 := 9
abbrev offset : Fin 14 := 10
abbrev first : Fin 14 := 11
abbrev height : Fin 14 := 12

def stripBounds : Code .standard 14 := ram[
  lo ← strip * superWidth;
  hi ← lo + superWidth ]

def stripSize : Code .standard 14 := ram[
  total ← hi - lo;
  count ← total / width;
  count ← count + one ]

def stripCode : Code .standard 14 := .seq stripBounds
  (.seq (RowBlockRAM.minimum lo active) (.seq (RowBlockRAM.minimum hi active) stripSize))

def blockBounds : Code .standard 14 := ram[
  offset ← index * width;
  first ← lo + offset;
  height ← total - offset ]

def blockCode : Code .standard 14 := .seq blockBounds (RowBlockRAM.minimum height width)

structure StripRegisters (x : Data 14) (d W b k : ℕ) : Prop where
  stripIndex : x.regs strip = k
  activeCount : x.regs active = d
  stripWidth : x.regs superWidth = W
  blockWidth : x.regs width = b
  constOne : x.regs one = 1

structure BlockRegisters (x : Data 14) (d W b k : ℕ) : Prop where
  lower : x.regs lo = stripStart d W k
  rows : x.regs total = stripHeight d W k
  blockCount : x.regs count = stripHeight d W k / b + 1

/-- Compute the block loop's upper bound and shared strip boundaries. -/
theorem exec_strip {w m d W b k : ℕ} (x : Data 14) (h : StripRegisters x d W b k)
    (hm : d ≤ m) (hk : k ≤ m / W)
    (hf : Fits w (m + W + 1)) :
    ∃ y, ExecWithin w stripCode x y 11 ∧ y.mem = x.mem ∧
      StripRegisters y d W b k ∧ BlockRegisters y d W b k ∧ y.regs index = x.regs index := by
  let l := k * W
  let u := l + W
  let s := stripStart d W k
  let e := stripEnd d W k
  let n := stripHeight d W k
  let p := n / b
  have hl : l ≤ m := (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self ..)
  have hlFit : Fits w l := hf.of_le (by omega)
  have huFit : Fits w u := hf.of_le (by dsimp [u]; omega)
  let a := (x.set lo l).set hi u
  have ha : ExecWithin w stripBounds x a 2 := by
    unfold stripBounds
    ram_eval [a, l, u, h.stripIndex, h.stripWidth, hlFit, huFit]
  let c := a.set lo s
  have hc : ExecWithin w (RowBlockRAM.minimum lo active) a c 3 := by
    have ha₁ : a.regs lo = l := by simp +decide [a]
    have ha₂ : a.regs active = d := by simpa +decide [a] using h.activeCount
    simpa only [ha₁, ha₂, c, s, l, stripStart, Nat.min_comm] using
      (RowBlockRAM.minimum_exec (W := w) a lo active)
  let f := c.set hi e
  have he : ExecWithin w (RowBlockRAM.minimum hi active) c f 3 := by
    have hc₁ : c.regs hi = u := by simp +decide [c, a]
    have hc₂ : c.regs active = d := by simpa +decide [c, a] using h.activeCount
    simpa only [hc₁, hc₂, f, e, u, l, stripEnd, Nat.succ_mul, Nat.min_comm] using
      (RowBlockRAM.minimum_exec (W := w) c hi active)
  let y := (f.set total n).set count p |>.set count (p + 1)
  have hy : ExecWithin w stripSize f y 3 := by
    have hhi : f.regs hi = e := by simp [f]
    have hlo : f.regs lo = s := by simp +decide [f, c]
    have hb' : f.regs width = b := by simpa +decide [f, c, a] using h.blockWidth
    have h1 : f.regs one = 1 := by simpa +decide [f, c, a] using h.constOne
    have hn : n ≤ m := by
      have hn' : e ≤ d := min_le_left ..
      change e - s ≤ m
      omega
    have hp : p ≤ n := Nat.div_le_self ..
    have hnf : Fits w n := hf.of_le (by omega)
    have hpf : Fits w p := hf.of_le (by omega)
    have hpf' : Fits w (p + 1) := hf.of_le (by omega)
    have hdiff : e - s = n := rfl
    unfold stripSize
    ram_eval [y, p, hdiff, hhi, hlo, hb', h1, hnf, hpf, hpf']
  refine ⟨y, ha.seq (hc.seq (he.seq hy)), rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa +decide [y, f, c, a] using h.stripIndex
  · simpa +decide [y, f, c, a] using h.activeCount
  · simpa +decide [y, f, c, a] using h.stripWidth
  · simpa +decide [y, f, c, a] using h.blockWidth
  · simpa +decide [y, f, c, a] using h.constOne
  · simp +decide [y, f, c, s]
  · simp +decide [y, n]
  · simp only [y, Data.set_regs, Function.update_self, p, n]
  · simp +decide [y, f, c, a]

/-- Compute a block's first depth and height from its index. -/
theorem exec_block {w m d W b k j : ℕ} (x : Data 14) (h : StripRegisters x d W b k)
    (hs : BlockRegisters x d W b k) (hj : x.regs index = j) (hm : d ≤ m)
    (hjMax : j ≤ stripHeight d W k / b) (hf : Fits w m) :
    ∃ y, ExecWithin w blockCode x y 6 ∧ y.mem = x.mem ∧
      StripRegisters y d W b k ∧ BlockRegisters y d W b k ∧ y.regs index = j ∧
      y.regs first = substripStart (stripStart d W k) b j ∧
      y.regs height = substripHeight (stripHeight d W k) b j := by
  let s := stripStart d W k
  let n := stripHeight d W k
  let p := j * b
  let r := s + p
  let remaining := n - p
  have h₁ : p ≤ n := (Nat.mul_le_mul_right _ hjMax).trans (Nat.div_mul_le_self ..)
  have h₂ : s + n ≤ m := stripHeight_fit hm
  have hp : Fits w p := hf.of_le (by omega)
  have hr : Fits w r := hf.of_le (by dsimp [r]; omega)
  have hn : Fits w remaining := hf.of_le (by dsimp [remaining]; omega)
  let a := (x.set offset p).set first r |>.set height remaining
  have ha : ExecWithin w blockBounds x a 3 := by
    unfold blockBounds
    ram_eval [a, p, r, s, n, remaining, hj, h.blockWidth, hs.lower, hs.rows, hp, hr, hn]
  let y := a.set height (min remaining b)
  have hy : ExecWithin w (RowBlockRAM.minimum height width) a y 3 := by
    have ha₁ : a.regs height = remaining := by simp [a]
    have ha₂ : a.regs width = b := by simpa +decide [a] using h.blockWidth
    simpa only [ha₁, ha₂, y] using (RowBlockRAM.minimum_exec (W := w) a height width)
  refine ⟨y, ha.seq hy, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa +decide [y, a] using h.stripIndex
  · simpa +decide [y, a] using h.activeCount
  · simpa +decide [y, a] using h.stripWidth
  · simpa +decide [y, a] using h.blockWidth
  · simpa +decide [y, a] using h.constOne
  · simpa +decide [y, a] using hs.lower
  · simpa +decide [y, a] using hs.rows
  · simpa +decide [y, a] using hs.blockCount
  · simpa +decide [y, a] using hj
  · simp +decide [y, a, r, s, p, substripStart]
  · simp [y, remaining, n, p, substripHeight, Nat.min_comm]

end Rubik.Cube.Slotnet61.GridCursorRAM
