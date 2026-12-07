module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Find the first minimum score in the candidate buffer. -/

@[expose] public section

namespace Rubik.Flat.Ternary.MinimumRAM

open Cslib.WordRAM

abbrev index : Fin 8 := 0
abbrev limit : Fin 8 := 1
abbrev source : Fin 8 := 2
abbrev one : Fin 8 := 3
abbrev rank : Fin 8 := 4
abbrev cost : Fin 8 := 5
abbrev addr : Fin 8 := 6
abbrev trial : Fin 8 := 7

def setup : Code .standard 8 := ram[
  cost ← *source;
  rank ← #0;
  index ← one ]

def loadTrial : Code .standard 8 := ram[
  addr ← source + index;
  trial ← *addr ]

def choose : Code .standard 8 := .branch (.lt trial cost)
  (ram[cost ← trial; rank ← index]) (.op (.copy rank rank))

def advance : Code .standard 8 := ram[index ← index + one]

def step : Code .standard 8 := .seq loadTrial (.seq choose advance)

def code : Code .standard 8 := .seq setup (.loop (.lt index limit) step)

structure Registers (x : Data 8) (n src : ℕ) : Prop where
  limit_eq : x.regs limit = n
  source_eq : x.regs source = src
  one_eq : x.regs one = 1

theorem exec {W n src : ℕ} (x : Data 8) (hr : Registers x n src)
    (hn : 0 < n) (hspace : Fits W (src + n)) :
    ∃ y, ExecWithin W code x y (9 * n + 5) ∧ y.mem = x.mem ∧
      y.regs rank < n ∧ y.regs cost = x.mem (src + y.regs rank) ∧
      ∀ j < n, y.regs cost ≤ x.mem (src + j) ∧
        (y.regs cost = x.mem (src + j) → y.regs rank ≤ j) := by
  let s := ((x.set cost (x.mem src)).set rank 0).set index 1
  have hs : ExecWithin W setup x s 3 := by
    unfold setup
    ram_eval [s, hr.source_eq, hr.one_eq, fits_zero W]
  let value (j : ℕ) := x.mem (src + j)
  let P (j : ℕ) (z : Data 8) : Prop := Registers z n src ∧ z.mem = x.mem ∧
    z.regs rank < j ∧ z.regs cost = value (z.regs rank) ∧
    ∀ k < j, z.regs cost ≤ value k ∧ (z.regs cost = value k → z.regs rank ≤ k)
  have hstep (z : Data 8) (hz : P (z.regs index) z) (hj : z.regs index < n) :
      ∃ y, ExecWithin W step z y 7 ∧ P (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨hzr, hzm, hzrnk, hzc, hzmin⟩ := hz
    let j := z.regs index
    let a := (z.set addr (src + j)).set trial (value j)
    have haj : a.regs index = j := by simp +decide [a, j]
    have haa : a.regs trial = value j := by simp [a]
    have har : a.regs rank = z.regs rank := by simp +decide [a]
    have hac : a.regs cost = z.regs cost := by simp +decide [a]
    have hload : ExecWithin W loadTrial z a 2 := by
      have hfit : Fits W (src + j) := hspace.of_le (by omega)
      have hval : z.mem (src + j) = value j := by rw [hzm]
      unfold loadTrial
      ram_eval [a, j, hzr.source_eq, hfit, hval]
    have hg : (Cond.lt trial cost).Holds a ↔ value j < z.regs cost := by
      simp [Cond.holds_lt, haa, hac]
    let b := if value j < z.regs cost then (a.set cost (value j)).set rank j else a
    have hb : ExecWithin W choose a b 4 := by
      by_cases h : value j < z.regs cost
      · rw [choose, show b = (a.set cost (value j)).set rank j by simp [b, h]]
        have he : ExecWithin W (ram[cost ← trial; rank ← index] : Code .standard 8)
            a ((a.set cost (value j)).set rank j) 2 := by
          ram_eval [haa, haj]
        exact (ExecWithin.branch_pos (hg.2 h) he).mono (by decide)
      · rw [choose, show b = a by simp [b, h]]
        have he : ExecWithin W (.op (.copy rank rank) : Code .standard 8) a a 1 := by
          have heq : a.set rank (a.regs rank) = a := by cases a; simp [Data.set]
          simpa only [heq] using (ExecWithin.copy (B := .standard) (w := W) (x := a) (d := rank) (s := rank))
        exact (ExecWithin.branch_neg (fun t => h (hg.1 t)) he).mono (by decide)
    have hbi : b.regs index = j := by
      by_cases h : value j < z.regs cost <;> simpa +decide [b, a, h] using haj
    have hb1 : b.regs one = 1 := by
      by_cases h : value j < z.regs cost <;> simpa +decide [b, a, h] using hzr.one_eq
    let y := b.set index (j + 1)
    have hlast : ExecWithin W advance b y 1 := by
      have hf : Fits W (j + 1) := hspace.of_le (by omega)
      unfold advance
      ram_eval [y, hbi, hb1, hf]
    have hyn : y.regs limit = n := by
      by_cases h : value j < z.regs cost <;> simpa +decide [y, b, a, h] using hzr.limit_eq
    have hys : y.regs source = src := by
      by_cases h : value j < z.regs cost <;> simpa +decide [y, b, a, h] using hzr.source_eq
    have hym : y.mem = x.mem := by by_cases h : value j < z.regs cost <;> simpa [y, b, a, h] using hzm
    refine ⟨y, hload.seq (hb.seq hlast), ⟨⟨hyn, hys, by simpa +decide [y] using hb1⟩, hym, ?_⟩,
      by simp [y, j]⟩
    by_cases h : value j < z.regs cost
    · have hyr : y.regs rank = j := by simp +decide [y, b, h]
      have hyc : y.regs cost = value j := by simp +decide [y, b, h]
      refine ⟨by rw [hyr]; omega, by rw [hyr, hyc], ?_⟩
      intro k hk
      rw [hyr, hyc]
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with hkj | rfl
      · have hh := h.trans_le (hzmin k hkj).1
        exact ⟨hh.le, fun he => (hh.ne he).elim⟩
      · exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hyr : y.regs rank = z.regs rank := by simp +decide [y, b, a, h]
      have hyc : y.regs cost = z.regs cost := by simp +decide [y, b, a, h]
      refine ⟨by rw [hyr]; omega, by rwa [hyr, hyc], ?_⟩
      intro k hk
      rw [hyr, hyc]
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with hkj | rfl
      · exact hzmin k hkj
      · exact ⟨Nat.le_of_not_gt h, fun _ => hzrnk.le⟩
  have hsi : s.regs index = 1 := by simp [s]
  have hsr : Registers s n src := by
    obtain ⟨h₁, h₂, h₃⟩ := hr
    exact ⟨by simpa +decide [s] using h₁, by simpa +decide [s] using h₂,
      by simpa +decide [s] using h₃⟩
  have hstart : P (s.regs index) s := by
    refine ⟨hsr, rfl, by simp +decide [s], by simp +decide [s, value], ?_⟩
    intro k hk
    have : k = 0 := by rw [hsi] at hk; omega
    subst k
    simp +decide [s, value]
  obtain ⟨y, hy, ⟨_, hym, hyr, hyc, hymin⟩, _⟩ :=
    ExecWithin.loop_count (x := s) P (fun _ h => h.1.limit_eq) hstep (by omega) hstart
  exact ⟨y, (hs.seq hy).mono (by rw [hsi]; omega), hym, hyr, hyc, hymin⟩

end Rubik.Flat.Ternary.MinimumRAM
