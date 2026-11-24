module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Find the next boundary in the sorted strip without copying records. -/

@[expose] public section

namespace Rubik.Cube.ColumnRunsRAM

open Cslib.WordRAM

abbrev cursor : Fin 9 := 0
abbrev limit : Fin 9 := 1
abbrev source : Fin 9 := 2
abbrev divisor : Fin 9 := 3
abbrev expected : Fin 9 := 4
abbrev sentinel : Fin 9 := 5
abbrev one : Fin 9 := 6
abbrev address : Fin 9 := 7
abbrev current : Fin 9 := 8

def loadMask : Code .standard 9 := ram[
  address ← source + cursor;
  current ← *address;
  current ← current / divisor ]

def peek : Code .standard 9 :=
  .branch (.lt cursor limit) loadMask (.op (.copy current sentinel))

def advance : Code .standard 9 := ram[cursor ← cursor + one]

def step : Code .standard 9 := .seq advance peek

def code : Code .standard 9 := .seq peek (.loop (.eq current expected) step)

structure Registers (x : Data 9) (n src cols mask stopWord : ℕ) : Prop where
  bound : x.regs limit = n
  input : x.regs source = src
  columns : x.regs divisor = cols
  wanted : x.regs expected = mask
  endMask : x.regs sentinel = stopWord
  increment : x.regs one = 1

private theorem peek_exec {W n src cols mask stopWord : ℕ} (x : Data 9)
    (hr : Registers x n src cols mask stopWord)
    (hspace : Fits W (src + n))
    (hmaskFit : ∀ i < n, Fits W (x.mem (src + i) / cols)) :
    ∃ y, ExecWithin W peek x y 4 ∧ Registers y n src cols mask stopWord ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs current =
        (if x.regs cursor < n then x.mem (src + x.regs cursor) / cols else stopWord) := by
  by_cases h : x.regs cursor < n
  · let addr := src + x.regs cursor
    let key := x.mem addr
    let val := key / cols
    let y := (x.set address addr).set current key |>.set current val
    have ha : Fits W addr := hspace.of_le (by dsimp [addr]; omega)
    have hv : Fits W val := hmaskFit _ h
    have hy : ExecWithin W loadMask x y 3 := by
      unfold loadMask
      ram_eval [y, addr, val, key, hr.input, hr.columns, ha, hv]
    refine ⟨y, ExecWithin.branch_pos (by simpa [hr.bound] using h) hy, ?_, rfl, ?_, ?_⟩
    · obtain ⟨hn, hs, hd, he, ht, ho⟩ := hr
      exact ⟨by simpa +decide [y] using hn, by simpa +decide [y] using hs,
        by simpa +decide [y] using hd, by simpa +decide [y] using he,
        by simpa +decide [y] using ht, by simpa +decide [y] using ho⟩
    · simp +decide [y]
    · simp +decide [y, val, key, addr, h]
  · let y := x.set current (x.regs sentinel)
    have hy : ExecWithin W (Code.op (.copy current sentinel) : Code .standard 9) x y 1 := ExecWithin.copy
    refine ⟨y, (ExecWithin.branch_neg (by simpa [hr.bound] using h) hy).mono (by omega),
      ?_, rfl, ?_, ?_⟩
    · obtain ⟨hn, hs, hd, he, ht, ho⟩ := hr
      exact ⟨by simpa +decide [y] using hn, by simpa +decide [y] using hs,
        by simpa +decide [y] using hd, by simpa +decide [y] using he,
        by simpa +decide [y] using ht, by simpa +decide [y] using ho⟩
    · simp +decide [y]
    · simp +decide [y, h, hr.endMask]

/-- Scan one run in place and return its exclusive end index. -/
theorem exec {W n src cols mask stopWord begin finish : ℕ} (x : Data 9)
    (hr : Registers x n src cols mask stopWord) (hc : x.regs cursor = begin)
    (hbegin : begin ≤ finish) (hfinish : finish ≤ n)
    (hspace : Fits W (src + n)) (hstop : stopWord ≠ mask)
    (hmaskFit : ∀ i < n, Fits W (x.mem (src + i) / cols))
    (hsame : ∀ i, begin ≤ i → i < finish → x.mem (src + i) / cols = mask)
    (hnext : finish < n → x.mem (src + finish) / cols ≠ mask) :
    ∃ y, ExecWithin W code x y (7 * (finish - begin) + 6) ∧
      Registers y n src cols mask stopWord ∧ y.mem = x.mem ∧ y.regs cursor = finish := by
  let read (j : ℕ) := if j < n then x.mem (src + j) / cols else stopWord
  let I (z : Data 9) : Prop :=
    Registers z n src cols mask stopWord ∧ z.mem = x.mem ∧
      begin ≤ z.regs cursor ∧ z.regs cursor ≤ finish ∧ z.regs current = read (z.regs cursor)
  have hguard (z : Data 9) (hz : I z) : (Cond.eq current expected).Holds z ↔ z.regs cursor < finish := by
    obtain ⟨hzr, _, hlow, hhigh, hread⟩ := hz
    simp only [Cond.holds_eq, hzr.wanted, hread]
    by_cases hh : z.regs cursor < finish
    · simp only [hh, iff_true, read, ite_eq_left (hh.trans_le hfinish)]
      exact hsame _ hlow hh
    · have he : z.regs cursor = finish := by omega
      rw [he]
      simp only [lt_irrefl, iff_false]
      by_cases hn : finish < n
      · simpa only [read, ite_eq_left hn] using hnext hn
      · simpa only [read, ite_eq_right hn] using hstop
  have hstep (z : Data 9) (hz : I z) (hg : (Cond.eq current expected).Holds z) :
      ∃ z' T, ExecWithin W step z z' T ∧ I z' ∧
        T + 2 + 7 * (finish - z'.regs cursor) ≤ 7 * (finish - z.regs cursor) := by
    have hj := (hguard z hz).mp hg
    obtain ⟨hzr, hmem, hlow, _, _⟩ := hz
    let j := z.regs cursor
    let u := z.set cursor (j + 1)
    have huf : Fits W (j + 1) := hspace.of_le (by omega)
    have hu : ExecWithin W advance z u 1 := by
      unfold advance
      ram_eval [u, j, huf, hzr.increment]
    have hum : u.mem = x.mem := hmem
    have hur : Registers u n src cols mask stopWord := by
      obtain ⟨hn, hs, hd, he, ht, ho⟩ := hzr
      exact ⟨by simpa +decide [u] using hn, by simpa +decide [u] using hs,
        by simpa +decide [u] using hd, by simpa +decide [u] using he,
        by simpa +decide [u] using ht, by simpa +decide [u] using ho⟩
    obtain ⟨z', hp, hr', hmem', hc', hs'⟩ := peek_exec u hur hspace
      (by simpa only [hum] using hmaskFit)
    have hcu : u.regs cursor = j + 1 := by simp [u]
    have hcz : z'.regs cursor = j + 1 := hc'.trans hcu
    refine ⟨z', 5, hu.seq hp, ⟨hr', hmem'.trans hum, by omega, by omega, ?_⟩, ?_⟩
    · simpa only [read, hcz, hcu, hum] using hs'
    · omega
  obtain ⟨u, hu, hur, hum, huc, hus⟩ := peek_exec x hr hspace hmaskFit
  have hstart : I u := ⟨hur, hum, by omega, by omega, by simpa only [read, huc] using hus⟩
  obtain ⟨y, hy, hiy, hstop'⟩ :=
    ExecWithin.loop_potential (body := step) I (fun z => 7 * (finish - z.regs cursor)) hstep hstart
  have hcy : y.regs cursor = finish := by have := hiy.2.2.2.1; rw [hguard y hiy] at hstop'; omega
  refine ⟨y, (hu.seq hy).mono ?_, hiy.1, hiy.2.1, hcy⟩
  rw [huc, hc]
  omega

end Rubik.Cube.ColumnRunsRAM
