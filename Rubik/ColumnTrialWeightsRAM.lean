module

public import Rubik.ColumnScoresRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Install the trial weights from the current column choices. Every term
has a two-word selector containing a choice address and a column rank. -/

@[expose] public section

namespace Rubik.ColumnTrialWeightsRAM

open Cslib.WordRAM

abbrev cursor : Fin 17 := 0
abbrev limit : Fin 17 := 1
abbrev terms : Fin 17 := 2
abbrev selectors : Fin 17 := 3
abbrev alphabet : Fin 17 := 4
abbrev one : Fin 17 := 5
abbrev two : Fin 17 := 6
abbrev three : Fin 17 := 7
abbrev four : Fin 17 := 8
abbrev addr : Fin 17 := 9
abbrev weightAddr : Fin 17 := 10
abbrev choiceAddr : Fin 17 := 11
abbrev choice : Fin 17 := 12
abbrev rank : Fin 17 := 13
abbrev factor : Fin 17 := 14
abbrev weight : Fin 17 := 15
abbrev result : Fin 17 := 16

def read : Code .standard 17 := ram[
  weightAddr ← four * cursor;
  weightAddr ← terms + weightAddr;
  weightAddr ← weightAddr + three;
  weight ← *weightAddr;
  addr ← two * cursor;
  addr ← selectors + addr;
  choiceAddr ← *addr;
  choice ← *choiceAddr;
  addr ← addr + one;
  rank ← *addr ]

def selectFactor : Code .standard 17 :=
  .branch (.eq choice alphabet) (ram[factor ← one])
    (.branch (.eq choice rank) (ram[factor ← alphabet]) (ram[factor ← #0]))

def write : Code .standard 17 := ram[
  result ← weight * factor;
  *weightAddr ← result;
  cursor ← cursor + one ]

def step : Code .standard 17 := .seq read (.seq selectFactor write)
def code : Code .standard 17 := .loop (.lt cursor limit) step

def scaled (q chosen rank base : ℕ) : ℕ :=
  base * (if chosen = q then 1 else if chosen = rank then q else 0)

def termWeight (mem : ℕ → ℕ) (src sel q i : ℕ) : ℕ :=
  let p := sel + 2 * i
  scaled q (mem (mem p)) (mem (p + 1)) (mem (src + 4 * i + 3))

structure Registers (x : Data 17) (src sel n q : ℕ) : Prop where
  bound : x.regs limit = n
  termsBase : x.regs terms = src
  selectorsBase : x.regs selectors = sel
  alphabetSize : x.regs alphabet = q
  constOne : x.regs one = 1
  constTwo : x.regs two = 2
  constThree : x.regs three = 3
  constFour : x.regs four = 4

private theorem factor_exec {W : ℕ} (x : Data 17) (ho : x.regs one = 1) :
    let v := if x.regs choice = x.regs alphabet then 1
      else if x.regs choice = x.regs rank then x.regs alphabet else 0
    ExecWithin W selectFactor x (x.set factor v) 5 := by
  dsimp only
  unfold selectFactor
  by_cases ha : x.regs choice = x.regs alphabet
  · rw [ite_eq_left ha]
    have he : ExecWithin W (ram[factor ← one] : Code .standard 17) x (x.set factor 1) 1 := by
      simpa only [ho] using (ExecWithin.copy (w := W) (x := x) (B := .standard) (d := factor) (s := one))
    exact (ExecWithin.branch_pos (cond := .eq choice alphabet) ha he).mono (by decide)
  · rw [ite_eq_right ha]
    apply ExecWithin.branch_neg (cond := .eq choice alphabet) ha
    by_cases hr : x.regs choice = x.regs rank
    · rw [ite_eq_left hr]
      exact (ExecWithin.branch_pos (cond := .eq choice rank) hr
        (.copy (B := .standard) (d := factor) (s := alphabet))).mono (by decide)
    · rw [ite_eq_right hr]
      exact ExecWithin.branch_neg (cond := .eq choice rank) hr (.const (fits_zero W))

/-- Read the current assignment and replace just the weight word of each
term. The static factors, selectors and cache pointers are unchanged. -/
theorem exec {W src sel n q : ℕ} (x : Data 17)
    (hr : Registers x src sel n q) (hc : x.regs cursor = 0)
    (hsel : sel + 2 * n ≤ src) (hspace : Fits W (src + 4 * n + 4))
    (hptr : ∀ i < n, x.mem (sel + 2 * i) < src ∨ src + 4 * n ≤ x.mem (sel + 2 * i))
    (hwa : ∀ i < n, Fits W (x.mem (sel + 2 * i)))
    (hweight : ∀ i < n, Fits W (termWeight x.mem src sel q i)) :
    ∃ y, ExecWithin W code x y (20 * n + 2) ∧
      (∀ i < n, y.mem (src + 4 * i + 3) = termWeight x.mem src sel q i) ∧
      ∀ a, (∀ i < n, a ≠ src + 4 * i + 3) → y.mem a = x.mem a := by
  let waddr (i : ℕ) := src + 4 * i + 3
  let P (j : ℕ) (y : Data 17) : Prop :=
    Registers y src sel n q ∧
    (∀ i < j, y.mem (waddr i) = termWeight x.mem src sel q i) ∧
    ∀ a, (∀ i < j, a ≠ waddr i) → y.mem a = x.mem a
  have hbody (y : Data 17) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 18 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨⟨hl, ht, hs, hq, h1, h2, h3, h4⟩, hp, hmem⟩ := hy
    let j := y.regs cursor
    let a := sel + 2 * j
    let b := src + 4 * j
    let ptr := x.mem a
    let c := x.mem ptr
    let r := x.mem (a + 1)
    let w := x.mem (b + 3)
    let f := if c = q then 1 else if c = r then q else 0
    let v := termWeight x.mem src sel q j
    have ha : a + 1 < src := by dsimp [a]; omega
    have hw : y.mem (b + 3) = w := hmem _ (fun i hi => by dsimp [b, waddr]; omega)
    have hsa : y.mem a = ptr := hmem _ (fun i hi => by dsimp [waddr]; omega)
    have hrank : y.mem (a + 1) = r := hmem _ (fun i hi => by dsimp [waddr]; omega)
    have hchoice : y.mem ptr = c := hmem _ (fun i hi => by
      have hp := hptr j hj
      change ptr < src ∨ src + 4 * n ≤ ptr at hp
      dsimp [waddr]
      omega)
    have hfits (i : ℕ) (hi : i ≤ src + 4 * n + 4) := hspace.of_le hi
    have ha₀ : Fits W a := hfits _ (by omega)
    have ha₁ : Fits W (a + 1) := hfits _ (by omega)
    have hb₀ : Fits W b := hfits _ (by dsimp [b]; omega)
    have hb₃ : Fits W (b + 3) := hfits _ (by dsimp [b]; omega)
    have hf₂ : Fits W (2 * j) := hfits _ (by omega)
    have hf₄ : Fits W (4 * j) := hfits _ (by omega)
    have hptrFit : Fits W ptr := hwa j hj
    let s := (y.set weightAddr (4 * j)).set weightAddr b |>.set weightAddr (b + 3)
      |>.set weight w |>.set addr (2 * j) |>.set addr a |>.set choiceAddr ptr
      |>.set choice c |>.set addr (a + 1) |>.set rank r
    have he : ExecWithin W read y s 10 := by
      unfold read
      ram_eval [s, a, b, ptr, c, r, w, j, ht, hs, h1, h2, h3, h4, hw, hsa, hrank, hchoice,
        ha₀, ha₁, hb₀, hb₃, hf₂, hf₄, hptrFit]
    have hsf : ExecWithin W selectFactor s (s.set factor f) 5 := by
      have h₁ : s.regs one = 1 := by simpa +decide [s] using h1
      simpa +decide [s, hq, f] using factor_exec (W := W) s h₁
    let t := s.set factor f
    let z := (t.set result v).write (b + 3) v |>.set cursor (j + 1)
    have hv : w * f = v := rfl
    have hvFit : Fits W v := hweight j hj
    have hjFit : Fits W (j + 1) := hfits _ (by omega)
    have hw' : ExecWithin W write t z 3 := by
      have hWeight : t.regs weight = w := by simp +decide [t, s]
      have hFactor : t.regs factor = f := by simp [t]
      have hWAddr : t.regs weightAddr = b + 3 := by simp +decide [t, s]
      have hOne : t.regs one = 1 := by simpa +decide [t, s] using h1
      have hCursor : t.regs cursor = j := by simp +decide [t, s, j]
      unfold write
      ram_eval [z, hWeight, hFactor, hWAddr, hOne, hCursor, hv, hvFit, hb₃, hjFit]
    have hm : z.mem = Function.update y.mem (waddr j) v := rfl
    have hzR : Registers z src sel n q := by
      exact ⟨by simpa +decide [z, t, s] using hl, by simpa +decide [z, t, s] using ht,
        by simpa +decide [z, t, s] using hs, by simpa +decide [z, t, s] using hq,
        by simpa +decide [z, t, s] using h1, by simpa +decide [z, t, s] using h2,
        by simpa +decide [z, t, s] using h3, by simpa +decide [z, t, s] using h4⟩
    refine ⟨z, he.seq (hsf.seq hw'), ⟨hzR, ?_, ?_⟩, by simp +decide [z, j]⟩
    · intro i hi
      rw [hm]
      by_cases hij : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (show waddr i ≠ waddr j by dsimp [waddr]; omega)]
        exact hp i (by omega)
    · intro a ha
      rw [hm, Function.update_of_ne (ha j (by omega))]
      exact hmem a (fun i hi => ha i (by omega))
  have hstart : P (x.regs cursor) x := ⟨hr, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.bound) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2⟩

end Rubik.ColumnTrialWeightsRAM
