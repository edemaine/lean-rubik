module

public import Rubik.ColumnScoresRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Select the first minimum-scoring candidate from consecutive trial buffers. -/

@[expose] public section

namespace Rubik.ColumnScoreMinRAM

open Cslib.WordRAM

def bank (r : Fin 11) : Fin 16 := Fin.castLE (by decide) r

abbrev index : Fin 16 := 11
abbrev count : Fin 16 := 12
abbrev best : Fin 16 := 13
abbrev cost : Fin 16 := 14
abbrev stride : Fin 16 := 15

abbrev cursor : Fin 16 := bank ColumnScoresRAM.cursor
abbrev limit : Fin 16 := bank ColumnScoresRAM.limit
abbrev source : Fin 16 := bank ColumnScoresRAM.source
abbrev score : Fin 16 := bank ColumnScoresRAM.sum
abbrev one : Fin 16 := bank ColumnScoresRAM.one
abbrev four : Fin 16 := bank ColumnScoresRAM.four

def init : Code .standard 16 := ram[cursor ← #0; score ← #0]

def keepBest : Code .standard 16 :=
  .branch (.lt score cost) (ram[cost ← score; best ← index]) (.op (.copy best best))

def advance : Code .standard 16 := ram[source ← source + stride; index ← index + one]

def step : Code .standard 16 :=
  .seq init (.seq (ColumnScoresRAM.code.rename bank) (.seq keepBest advance))

def code : Code .standard 16 := .loop (.lt index count) step

def first (mem : ℕ → ℕ) (src n i : ℕ) : ℕ :=
  ColumnScoresRAM.prefixScore mem (src + 4 * n * i) n

structure Registers (x : Data 16) (n q : ℕ) : Prop where
  trials : x.regs count = q
  terms : x.regs limit = n
  increment : x.regs one = 1
  recordWidth : x.regs four = 4
  trialWidth : x.regs stride = 4 * n

structure FitsTrial (W : ℕ) (mem : ℕ → ℕ) (src n : ℕ) : Prop where
  divPos : ∀ i < n, 0 < mem (src + 4 * i + 1)
  pointer : ∀ i < n, Fits W (mem (src + 4 * i))
  oldValue : ∀ i < n, Fits W (mem (mem (src + 4 * i)))
  newValue : ∀ i < n, Fits W (ColumnScoresRAM.replacement mem (src + 4 * i))
  score : Fits W (ColumnScoresRAM.prefixScore mem src n)

/-- Select the minimum in one scan, retaining the first rank on ties.
Every candidate buffer has the same number of terms for this depth. -/
theorem exec {W src n q ceiling : ℕ} (x : Data 16)
    (hr : Registers x n q) (hq : 0 < q) (hi : x.regs index = 0)
    (hs : x.regs source = src) (hc : x.regs cost = ceiling)
    (hspace : Fits W (src + 4 * n * q + 4)) (hqFit : Fits W q)
    (hfit : ∀ i < q, FitsTrial W x.mem (src + 4 * n * i) n)
    (hceiling : ∀ i < q, first x.mem src n i < ceiling) :
    ∃ y, ExecWithin W code x y ((17 * n + 11) * q + 2) ∧ y.mem = x.mem ∧
      Registers y n q ∧
      y.regs best < q ∧ y.regs cost = first x.mem src n (y.regs best) ∧
      ∀ i < q, y.regs cost ≤ first x.mem src n i ∧
        (y.regs cost = first x.mem src n i → y.regs best ≤ i) := by
  let scoreAt := first x.mem src n
  let minimum (j : ℕ) (y : Data 16) := ∀ i < j, y.regs cost ≤ scoreAt i ∧
    (y.regs cost = scoreAt i → y.regs best ≤ i)
  let valid (j : ℕ) (y : Data 16) :=
    if j = 0 then y.regs cost = ceiling else
      y.regs best < j ∧ y.regs cost = scoreAt (y.regs best)
  let P (j : ℕ) (y : Data 16) : Prop := Registers y n q ∧ y.mem = x.mem ∧
    y.regs source = src + 4 * n * j ∧ valid j y ∧ minimum j y
  have hb : Function.Injective bank := Fin.castLE_injective (by decide)
  have hbody (y : Data 16) (hy : P (y.regs index) y) (hj : y.regs index < q) :
      ∃ z, ExecWithin W step y z (17 * n + 9) ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1 := by
    obtain ⟨⟨hcount, hlimit, h1, h4, hstride⟩, hmem, hsrc, hvalid, hmin⟩ := hy
    let j := y.regs index
    change valid j y at hvalid
    change minimum j y at hmin
    let start := src + 4 * n * j
    let v := (y.set cursor 0).set score 0
    have hv : ExecWithin W init y v 2 := by
      unfold init
      ram_eval [v, fits_zero W]
    have hstartFit : Fits W (start + 4 * n + 4) := hspace.of_le (by
      dsimp [start]
      rw [Nat.add_assoc src, ← Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)) _) _)
    obtain ⟨hd, hp, hk, hn, ht⟩ := hfit j hj
    have hvm : (v.comap bank).mem = x.mem := hmem
    obtain ⟨s, he, ⟨hsm, hscore, hlim, hsour, hsone, hsfour⟩, hf⟩ := ExecWithin.rename_post hb
      (ColumnScoresRAM.exec_frame (v.comap bank)
        (by simp +decide [v, Data.comap, bank]) (by simpa +decide [v, Data.comap, bank] using hlimit)
        (by simpa +decide [v, Data.comap, bank, start, j] using hsrc)
        (by simp +decide [v, Data.comap, bank]) (by simpa +decide [v, Data.comap, bank] using h1)
        (by simpa +decide [v, Data.comap, bank] using h4) hstartFit
        (by rw [hvm]; exact hd) (by rw [hvm]; exact hp) (by rw [hvm]; exact hk)
        (by rw [hvm]; exact hn) (by rw [hvm]; exact ht))
    have hout : s.mem = x.mem := hsm.trans hvm
    have hsScore : s.regs score = scoreAt j := by
      change s.regs score = _ at hscore
      simpa only [hvm, first, start, scoreAt] using hscore
    have same (r : Fin 16) (h : 11 ≤ r.val) : s.regs r = y.regs r := by
      rw [hf r (fun k he => by
        have hh := congrArg Fin.val he
        change k.val = r.val at hh
        omega)]
      have he₁ : score ≠ r := by
        intro he
        have hh := congrArg Fin.val he
        change 3 = r.val at hh
        omega
      have he₂ : cursor ≠ r := by
        intro he
        have hh := congrArg Fin.val he
        change 0 = r.val at hh
        omega
      simp [v, he₁.symm, he₂.symm]
    change s.regs limit = n at hlim
    change s.regs source = start at hsour
    change s.regs one = 1 at hsone
    change s.regs four = 4 at hsfour
    have hsIndex : s.regs index = j := same index (by decide)
    have hsCost : s.regs cost = y.regs cost := same cost (by decide)
    have hsBest : s.regs best = y.regs best := same best (by decide)
    let better := scoreAt j < y.regs cost
    let t := if better then (s.set cost (scoreAt j)).set best j else s
    let newBest := if better then j else y.regs best
    let newCost := if better then scoreAt j else y.regs cost
    have ht : ExecWithin W keepBest s t 3 := by
      by_cases h : better
      · have hg : (Cond.lt score cost).Holds s := by
          simpa only [Cond.holds_lt, hsScore, hsCost] using h
        have hp : ExecWithin W (ram[cost ← score; best ← index] : Code .standard 16) s
            ((s.set cost (scoreAt j)).set best j) 2 := by
          ram_eval [hsScore, hsIndex]
        simpa only [keepBest, t, ite_eq_left h] using ExecWithin.branch_pos hg hp
      · have hg : ¬(Cond.lt score cost).Holds s := by
          simpa only [Cond.holds_lt, hsScore, hsCost] using h
        have hp : ExecWithin W (.op (.copy best best) : Code .standard 16) s s 1 := by
          simpa [Data.set] using
            (ExecWithin.copy (B := .standard) (w := W) (x := s) (d := best) (s := best))
        simpa only [keepBest, t, ite_eq_right h] using ExecWithin.branch_neg hg hp
    have htCost : t.regs cost = newCost := by
      by_cases h : better <;> simp +decide [t, h, hsCost, newCost]
    have htBest : t.regs best = newBest := by
      by_cases h : better <;> simp +decide [t, h, hsBest, newBest]
    have htFrame (r : Fin 16) (hcost : r ≠ cost) (hbest : r ≠ best) : t.regs r = s.regs r := by
      by_cases h : better <;> simp [t, h, hcost, hbest]
    have htm : t.mem = x.mem := by by_cases h : better <;> simp [t, h, hout]
    have hSource : t.regs source = start := (htFrame source (by decide) (by decide)).trans hsour
    have hStride : t.regs stride = 4 * n :=
      (htFrame stride (by decide) (by decide)).trans ((same stride (by decide)).trans hstride)
    have hIndex : t.regs index = j := (htFrame index (by decide) (by decide)).trans hsIndex
    have hOne : t.regs one = 1 := (htFrame one (by decide) (by decide)).trans hsone
    have hnext : src + 4 * n * (j + 1) = start + 4 * n := by rw [Nat.mul_succ, Nat.add_assoc]
    have hnextFit : Fits W (start + 4 * n) := hstartFit.of_le (Nat.le_add_right ..)
    have hnextIndex : Fits W (j + 1) := hqFit.of_le (Nat.succ_le_of_lt hj)
    let z := (t.set source (start + 4 * n)).set index (j + 1)
    have hz : ExecWithin W advance t z 2 := by
      unfold advance
      ram_eval [z, hSource, hStride, hIndex, hOne, hnextFit, hnextIndex]
    have hzCost : z.regs cost = newCost := by simpa +decide [z, bank] using htCost
    have hzBest : z.regs best = newBest := by simpa +decide [z, bank] using htBest
    have hrz : Registers z n q := by
      constructor
      · simpa +decide [z, bank] using
          (htFrame count (by decide) (by decide)).trans ((same count (by decide)).trans hcount)
      · simpa +decide [z, bank] using (htFrame limit (by decide) (by decide)).trans hlim
      · simpa +decide [z, bank] using hOne
      · simpa +decide [z, bank] using (htFrame four (by decide) (by decide)).trans hsfour
      · simpa +decide [z, bank] using hStride
    have hold : ¬better → j ≠ 0 ∧ y.regs best < j ∧ y.regs cost = scoreAt (y.regs best) := by
      intro hn
      have hj0 : j ≠ 0 := by
        intro hj0
        have hcost : y.regs cost = ceiling := by simpa only [valid, hj0, ite_true] using hvalid
        apply hn
        change scoreAt j < y.regs cost
        rw [hcost]
        exact hceiling j hj
      exact ⟨hj0, by simpa only [valid, ite_eq_right hj0] using hvalid⟩
    refine ⟨z, (hv.seq (he.seq (ht.seq hz))).mono (by omega), ⟨hrz, htm, ?_, ?_, ?_⟩, ?_⟩
    · simp +decide [z, hnext, bank, j]
    · simp only [valid, Nat.succ_ne_zero, ite_false, hzCost, hzBest]
      by_cases h : better
      · simp [newBest, newCost, h, j]
      · obtain ⟨_, hi, hc⟩ := hold h
        simpa [newBest, newCost, h, hc] using (Nat.lt_succ_of_lt hi)
    · intro i hi
      rw [hzCost, hzBest]
      by_cases h : better
      · simp only [newCost, newBest, ite_eq_left h]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
        · have hlt := (show scoreAt j < y.regs cost from h).trans_le (hmin i h').1
          exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
        · exact ⟨le_rfl, fun _ => le_rfl⟩
      · simp only [newCost, newBest, ite_eq_right h]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
        · exact hmin i h'
        · exact ⟨Nat.le_of_not_gt h, fun _ => (hold h).2.1.le⟩
    · simp +decide [z, j, bank]
  have hstart : P (x.regs index) x := by simp [P, hi, hr, hs, valid, hc, minimum]
  obtain ⟨y, he, hy, _⟩ :=
    ExecWithin.loop_count P (fun _ h => h.1.trials) hbody (by omega) hstart
  obtain ⟨hr, hm, _, hv, hmin⟩ := hy
  have hz : q ≠ 0 := hq.ne'
  simp only [valid, ite_eq_right hz] at hv
  exact ⟨y, by simpa [code, hi, Nat.mul_comm] using he, hm, hr, hv.1, hv.2, hmin⟩

end Rubik.ColumnScoreMinRAM
