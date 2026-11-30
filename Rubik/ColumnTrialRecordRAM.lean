module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Write a trial's static fields. A row candidate replaces an unset factor
using the queried stage bit. A column candidate leaves the products alone. -/

@[expose] public section

namespace Rubik.ColumnTrialRecordRAM

open Cslib.WordRAM

abbrev dataBase : Fin 18 := 0
abbrev selectBase : Fin 18 := 1
abbrev cache : Fin 18 := 2
abbrev old : Fin 18 := 3
abbrev factor : Fin 18 := 4
abbrev weight : Fin 18 := 5
abbrev choice : Fin 18 := 6
abbrev rank : Fin 18 := 7
abbrev one : Fin 18 := 8
abbrev two : Fin 18 := 9
abbrev cursor : Fin 18 := 10
abbrev isRow : Fin 18 := 11
abbrev unset : Fin 18 := 12
abbrev on : Fin 18 := 13
abbrev off : Fin 18 := 14
abbrev mask : Fin 18 := 15
abbrev stage : Fin 18 := 16
abbrev bit : Fin 18 := 17

def extract : Code .standard 18 := ram[
  old ← unset;
  bit ← mask >>> stage;
  bit ← bit % two ]

def selectFactor : Code .standard 18 :=
  .branch (.eq bit one) (ram[factor ← on]) (ram[factor ← off])

def chooseFactors : Code .standard 18 :=
  .branch (.eq isRow one) (.seq extract selectFactor) (ram[old ← one; bit ← #0; factor ← one])

def writeTerm : Code .standard 18 := ram[
  cursor ← dataBase;
  *cursor ← cache;
  cursor ← cursor + one;
  *cursor ← old;
  cursor ← cursor + one;
  *cursor ← factor;
  cursor ← cursor + one;
  *cursor ← weight ]

def writeSelector : Code .standard 18 := ram[
  cursor ← selectBase;
  *cursor ← choice;
  cursor ← cursor + one;
  *cursor ← rank ]

def code : Code .standard 18 := .seq chooseFactors (.seq writeTerm writeSelector)

private theorem bit_digit (v i : ℕ) : (v >>> i) % 2 = (v.testBit i).toNat := by
  have h := Nat.testBit_shiftRight (i := i) (j := 0) v
  rw [Nat.add_zero, Nat.testBit_zero] at h
  by_cases he : (v >>> i) % 2 = 1
  · simp [he, ← h]
  · have hz : (v >>> i) % 2 = 0 := by omega
    simp [hz, ← h]

theorem exec {W : ℕ} (x : Data 18)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hmask : Fits W (x.regs mask)) (hs : x.regs selectBase + 2 ≤ x.regs dataBase)
    (hspace : Fits W (x.regs dataBase + 4)) :
    let row := x.regs isRow = 1
    let bitIn := (x.regs mask).testBit (x.regs stage)
    let divisor := if row then x.regs unset else 1
    let replacement := if row then (if bitIn then x.regs on else x.regs off) else 1
    ∃ y, ExecWithin W code x y 19 ∧
      y.mem (x.regs dataBase) = x.regs cache ∧
      y.mem (x.regs dataBase + 1) = divisor ∧ y.mem (x.regs dataBase + 2) = replacement ∧
      y.mem (x.regs dataBase + 3) = x.regs weight ∧
      y.mem (x.regs selectBase) = x.regs choice ∧ y.mem (x.regs selectBase + 1) = x.regs rank ∧
      ∀ a, (a < x.regs dataBase ∨ x.regs dataBase + 4 ≤ a) →
        (a < x.regs selectBase ∨ x.regs selectBase + 2 ≤ a) → y.mem a = x.mem a := by
  intro row bitIn div new
  let sh := x.regs mask >>> x.regs stage
  let v := sh % 2
  let p := (x.set old div).set bit (if row then v else 0) |>.set factor new
  have hsh : Fits W sh := hmask.of_le (Nat.shiftRight_le ..)
  have hbit : Fits W v := hspace.of_le (by have hv : v < 2 := Nat.mod_lt _ (by decide); omega)
  have hp : ExecWithin W chooseFactors x p 7 := by
    unfold chooseFactors
    by_cases h : row
    · have hx : x.regs isRow = x.regs one := h.trans h1.symm
      have hdiv : div = x.regs unset := ite_eq_left h
      let s := (x.set old div).set bit sh |>.set bit v
      have he : ExecWithin W extract x s 3 := by
        unfold extract
        ram_eval [s, sh, v, hdiv, h2, hsh, hbit]
      have hb : s.regs bit = v := by simp [s]
      have ho : s.regs one = 1 := by simpa +decide [s] using h1
      have hd : v = bitIn.toNat := bit_digit ..
      have hselect : ExecWithin W selectFactor s p 3 := by
        have hp' : p = s.set factor new := by
          apply Data.ext <;> simp +decide [p, s, h, Data.set, Function.update_idem]
        rw [hp']
        unfold selectFactor
        cases hmask' : bitIn
        · have hn : s.regs bit ≠ s.regs one := by simp [hb, ho, hd, hmask']
          have hl : s.regs off = new := by simp +decide [s, new, h, hmask']
          have hcopy : ExecWithin W (ram[factor ← off] : Code .standard 18) s (s.set factor new) 1 := by
            simpa only [hl] using (ExecWithin.copy (B := .standard) (w := W) (x := s) (d := factor) (s := off))
          exact ExecWithin.branch_neg (cond := .eq bit one) hn hcopy
        · have hv : s.regs bit = s.regs one := by simp [hb, ho, hd, hmask']
          have hl : s.regs on = new := by simp +decide [s, new, h, hmask']
          have hcopy : ExecWithin W (ram[factor ← on] : Code .standard 18) s (s.set factor new) 1 := by
            simpa only [hl] using (ExecWithin.copy (B := .standard) (w := W) (x := s) (d := factor) (s := on))
          exact (ExecWithin.branch_pos (cond := .eq bit one) hv hcopy).mono (by decide)
      exact ExecWithin.branch_pos (cond := .eq isRow one) hx (he.seq hselect)
    · have hx : x.regs isRow ≠ x.regs one := by rwa [h1]
      have he : ExecWithin W (ram[old ← one; bit ← #0; factor ← one] : Code .standard 18) x p 3 := by
        have hp' : p = ((x.set old 1).set bit 0).set factor 1 := by simp [p, div, new, h]
        rw [hp']
        ram_eval [h1, fits_zero W]
      exact (ExecWithin.branch_neg (cond := .eq isRow one) hx he).mono (by decide)
  let base := x.regs dataBase
  let sel := x.regs selectBase
  let a := (p.set cursor base).write base (x.regs cache)
    |>.set cursor (base + 1) |>.write (base + 1) div
    |>.set cursor (base + 2) |>.write (base + 2) new
    |>.set cursor (base + 3) |>.write (base + 3) (x.regs weight)
  have ha : ExecWithin W writeTerm p a 8 := by
    have ha₀ : Fits W (base + 1) := hspace.of_le (by omega)
    have ha₁ : Fits W (base + 2) := hspace.of_le (by omega)
    have ha₂ : Fits W (base + 3) := hspace.of_le (by omega)
    have h₀ : p.regs dataBase = base := by simp +decide [p, base]
    have h₁ : p.regs one = 1 := by simpa +decide [p] using h1
    have hc : p.regs cache = x.regs cache := by simp +decide [p]
    have ho : p.regs old = div := by simp +decide [p]
    have hn : p.regs factor = new := by simp [p]
    have hw : p.regs weight = x.regs weight := by simp +decide [p]
    unfold writeTerm
    ram_eval [a, h₀, h₁, hc, ho, hn, hw, ha₀, ha₁, ha₂]
  let y := (a.set cursor sel).write sel (x.regs choice)
    |>.set cursor (sel + 1) |>.write (sel + 1) (x.regs rank)
  have hy : ExecWithin W writeSelector a y 4 := by
    have hfit : Fits W (sel + 1) := hspace.of_le (by dsimp [sel]; omega)
    have h₀ : a.regs selectBase = sel := by simp +decide [a, p, sel]
    have h₁ : a.regs one = 1 := by simpa +decide [a, p] using h1
    have hc : a.regs choice = x.regs choice := by simp +decide [a, p]
    have hr : a.regs rank = x.regs rank := by simp +decide [a, p]
    unfold writeSelector
    ram_eval [y, h₀, h₁, hc, hr, hfit]
  have hm : y.mem = Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
        x.mem base (x.regs cache)) (base + 1) div) (base + 2) new) (base + 3) (x.regs weight))
      sel (x.regs choice)) (sel + 1) (x.regs rank) := rfl
  have hn (i : ℕ) : base + i ≠ sel := by dsimp [base, sel]; omega
  have hn' (i : ℕ) : base + i ≠ sel + 1 := by dsimp [base, sel]; omega
  refine ⟨y, hp.seq (ha.seq hy), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change y.mem base = x.regs cache
    have h₀ : base ≠ sel := by simpa only [Nat.add_zero] using hn 0
    have h₁ : base ≠ sel + 1 := by simpa only [Nat.add_zero] using hn' 0
    rw [hm, Function.update_of_ne h₁, Function.update_of_ne h₀]
    simp
  · rw [← show base = x.regs dataBase from rfl, hm]
    simp [Function.update_of_ne (hn 1), Function.update_of_ne (hn' 1)]
  · rw [← show base = x.regs dataBase from rfl, hm]
    simp [Function.update_of_ne (hn 2), Function.update_of_ne (hn' 2)]
  · rw [← show base = x.regs dataBase from rfl, hm]
    simp [Function.update_of_ne (hn 3), Function.update_of_ne (hn' 3)]
  · rw [← show sel = x.regs selectBase from rfl, hm, Function.update_of_ne (by omega)]
    exact Function.update_self ..
  · rw [← show sel = x.regs selectBase from rfl, hm]
    exact Function.update_self ..
  · intro k hdata hsel'
    change k < base ∨ base + 4 ≤ k at hdata
    change k < sel ∨ sel + 2 ≤ k at hsel'
    rw [hm, Function.update_of_ne (show k ≠ sel + 1 by omega), Function.update_of_ne (show k ≠ sel by omega),
      Function.update_of_ne (show k ≠ base + 3 by omega), Function.update_of_ne (show k ≠ base + 2 by omega),
      Function.update_of_ne (show k ≠ base + 1 by omega), Function.update_of_ne (show k ≠ base by omega)]

end Rubik.ColumnTrialRecordRAM
