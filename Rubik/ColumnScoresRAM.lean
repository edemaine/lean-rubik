module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Score the incident cache entries for one candidate in a single pass.
Each record contains a cache address, old factor, new factor, and weight. -/

@[expose] public section

namespace Rubik.ColumnScoresRAM

open Cslib.WordRAM

abbrev cursor : Fin 11 := 0
abbrev limit : Fin 11 := 1
abbrev source : Fin 11 := 2
abbrev sum : Fin 11 := 3
abbrev one : Fin 11 := 4
abbrev four : Fin 11 := 5
abbrev addr : Fin 11 := 6
abbrev value : Fin 11 := 7
abbrev divisor : Fin 11 := 8
abbrev factor : Fin 11 := 9
abbrev weight : Fin 11 := 10

def step : Code .standard 11 := ram[
  addr ← four * cursor;
  addr ← source + addr;
  value ← *addr;
  value ← *value;
  addr ← addr + one;
  divisor ← *addr;
  value ← value / divisor;
  addr ← addr + one;
  factor ← *addr;
  value ← value * factor;
  addr ← addr + one;
  weight ← *addr;
  value ← value * weight;
  sum ← sum + value;
  cursor ← cursor + one ]

def code : Code .standard 11 := .loop (.lt cursor limit) step

def quotient (mem : ℕ → ℕ) (a : ℕ) : ℕ := mem (mem a) / mem (a + 1)

def replacement (mem : ℕ → ℕ) (a : ℕ) : ℕ := quotient mem a * mem (a + 2)

def contribution (mem : ℕ → ℕ) (a : ℕ) : ℕ := replacement mem a * mem (a + 3)

def prefixScore (mem : ℕ → ℕ) (src n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, contribution mem (src + 4 * i)

/-- A trial reads the cache without modifying it and takes constant time
per prepared contribution, with a final loop test. -/
theorem exec_frame {W src n : ℕ} (x : Data 11)
    (hc : x.regs cursor = 0) (hl : x.regs limit = n) (hs : x.regs source = src)
    (hz : x.regs sum = 0) (h1 : x.regs one = 1) (h4 : x.regs four = 4)
    (hspace : Fits W (src + 4 * n + 4))
    (hdiv : ∀ i < n, 0 < x.mem (src + 4 * i + 1))
    (hptr : ∀ i < n, Fits W (x.mem (src + 4 * i)))
    (hread : ∀ i < n, Fits W (x.mem (x.mem (src + 4 * i))))
    (hproduct : ∀ i < n, Fits W (replacement x.mem (src + 4 * i)))
    (htotal : Fits W (prefixScore x.mem src n)) :
    ∃ y, ExecWithin W code x y (17 * n + 2) ∧ y.mem = x.mem ∧
      y.regs sum = prefixScore x.mem src n ∧
      y.regs limit = n ∧ y.regs source = src ∧ y.regs one = 1 ∧ y.regs four = 4 := by
  let P (j : ℕ) (y : Data 11) : Prop :=
    y.regs limit = n ∧ y.regs source = src ∧ y.regs one = 1 ∧ y.regs four = 4 ∧
    y.regs sum = prefixScore x.mem src j ∧ y.mem = x.mem
  have hbody (y : Data 11) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 15 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyl, hys, hy1, hy4, hsum, hmem⟩ := hy
    let j := y.regs cursor
    let a := src + 4 * j
    let p := x.mem a
    let k := x.mem p
    let d := x.mem (a + 1)
    let f := x.mem (a + 2)
    let w := x.mem (a + 3)
    let q := quotient x.mem a
    let v := replacement x.mem a
    let t := contribution x.mem a
    have hd : 0 < d := hdiv j hj
    have hp : Fits W p := hptr j hj
    have hk : Fits W k := hread j hj
    have hq : Fits W (k / d) := hk.of_le (Nat.div_le_self _ _)
    have hv : Fits W (k / d * f) := hproduct j hj
    have hprefix : prefixScore x.mem src (j + 1) = prefixScore x.mem src j + t := by
      simp only [prefixScore, Finset.sum_range_succ, t, a]
    have hprefixFit : Fits W (prefixScore x.mem src (j + 1)) := htotal.of_le
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    have ht : Fits W (k / d * f * w) := by
      change Fits W t
      exact hprefixFit.of_le (by rw [hprefix]; omega)
    have hsumFit : Fits W (prefixScore x.mem src j + k / d * f * w) := by
      change Fits W (prefixScore x.mem src j + t)
      exact hprefix ▸ hprefixFit
    have ha (i : ℕ) (hi : i ≤ 3) : Fits W (a + i) := hspace.of_le (by dsimp [a]; omega)
    have hfirst : Fits W a := by simpa using ha 0 (by decide)
    have hoff : Fits W (4 * j) := hspace.of_le (by omega)
    have hnext : Fits W (j + 1) := hspace.of_le (by omega)
    let z := (y.set addr (4 * j)).set addr a |>.set value p |>.set value k
      |>.set addr (a + 1) |>.set divisor d |>.set value q
      |>.set addr (a + 2) |>.set factor f |>.set value v
      |>.set addr (a + 3) |>.set weight w |>.set value t
      |>.set sum (prefixScore x.mem src (j + 1)) |>.set cursor (j + 1)
    have he : ExecWithin W step y z 15 := by
      unfold step
      ram_eval [z, hys, hy1, hy4, hsum, hmem, j, a, p, k, d, f, w, q, v, t,
        quotient, replacement, contribution, hd, hprefix, hp, hk, hq, hv, ht,
        hfirst, ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), hoff, hnext, hsumFit]
    exact ⟨z, he, ⟨by simpa +decide [z] using hyl, by simpa +decide [z] using hys,
      by simpa +decide [z] using hy1, by simpa +decide [z] using hy4,
      by simp +decide [z, j], hmem⟩, by simp +decide [z, j]⟩
  have hstart : P (x.regs cursor) x := ⟨hl, hs, h1, h4, by simp [hc, hz, prefixScore], rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2.2.2, hy.2.2.2.2.1,
    hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩

theorem exec {W src n : ℕ} (x : Data 11)
    (hc : x.regs cursor = 0) (hl : x.regs limit = n) (hs : x.regs source = src)
    (hz : x.regs sum = 0) (h1 : x.regs one = 1) (h4 : x.regs four = 4)
    (hspace : Fits W (src + 4 * n + 4))
    (hdiv : ∀ i < n, 0 < x.mem (src + 4 * i + 1))
    (hptr : ∀ i < n, Fits W (x.mem (src + 4 * i)))
    (hread : ∀ i < n, Fits W (x.mem (x.mem (src + 4 * i))))
    (hproduct : ∀ i < n, Fits W (replacement x.mem (src + 4 * i)))
    (htotal : Fits W (prefixScore x.mem src n)) :
    ∃ y, ExecWithin W code x y (17 * n + 2) ∧ y.mem = x.mem ∧
      y.regs sum = prefixScore x.mem src n := by
  obtain ⟨y, he, hm, hsum, _⟩ :=
    exec_frame x hc hl hs hz h1 h4 hspace hdiv hptr hread hproduct htotal
  exact ⟨y, he, hm, hsum⟩

end Rubik.ColumnScoresRAM
