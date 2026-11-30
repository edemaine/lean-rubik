module

public import Rubik.ColumnScoresRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Commit a selected trial. Each record identifies one independent cache
slot to update using the same exact division and multiplication as the trial. -/

@[expose] public section

namespace Rubik.ColumnCacheRAM

open Cslib.WordRAM
open ColumnScoresRAM (cursor limit source one four addr value divisor factor)

abbrev target : Fin 11 := 10

def step : Code .standard 11 := ram[
  addr ← four * cursor;
  addr ← source + addr;
  target ← *addr;
  value ← *target;
  addr ← addr + one;
  divisor ← *addr;
  value ← value / divisor;
  addr ← addr + one;
  factor ← *addr;
  value ← value * factor;
  *target ← value;
  cursor ← cursor + one ]

def code : Code .standard 11 := .loop (.lt cursor limit) step

/-- Update the cache without modifying the descriptor buffer. Distinct
records write distinct slots, so every division uses the pre-trial product. -/
theorem exec {W src n : ℕ} (x : Data 11)
    (hc : x.regs cursor = 0) (hl : x.regs limit = n) (hs : x.regs source = src)
    (h1 : x.regs one = 1) (h4 : x.regs four = 4)
    (hspace : Fits W (src + 4 * n + 4))
    (hdiv : ∀ i < n, 0 < x.mem (src + 4 * i + 1))
    (hptr : ∀ i < n, Fits W (x.mem (src + 4 * i)))
    (hread : ∀ i < n, Fits W (x.mem (x.mem (src + 4 * i))))
    (hproduct : ∀ i < n, Fits W (ColumnScoresRAM.replacement x.mem (src + 4 * i)))
    (hdistinct : ∀ i < n, ∀ j < n, x.mem (src + 4 * i) = x.mem (src + 4 * j) → i = j)
    (hdisjoint : ∀ i < n, x.mem (src + 4 * i) < src ∨ src + 4 * n ≤ x.mem (src + 4 * i)) :
    ∃ y, ExecWithin W code x y (14 * n + 2) ∧
      (∀ i < n, y.mem (x.mem (src + 4 * i)) = ColumnScoresRAM.replacement x.mem (src + 4 * i)) ∧
      ∀ a, (∀ i < n, a ≠ x.mem (src + 4 * i)) → y.mem a = x.mem a := by
  let desc (i : ℕ) := src + 4 * i
  let slot (i : ℕ) := x.mem (desc i)
  let fresh (i : ℕ) := ColumnScoresRAM.replacement x.mem (desc i)
  let P (j : ℕ) (y : Data 11) : Prop :=
    y.regs limit = n ∧ y.regs source = src ∧ y.regs one = 1 ∧ y.regs four = 4 ∧
    (∀ i < j, y.mem (slot i) = fresh i) ∧
    ∀ a, (∀ i < j, a ≠ slot i) → y.mem a = x.mem a
  have hbody (y : Data 11) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 12 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyl, hys, hy1, hy4, hdone, hframe⟩ := hy
    let j := y.regs cursor
    let a := desc j
    let p := slot j
    let k := x.mem p
    let d := x.mem (a + 1)
    let f := x.mem (a + 2)
    let v := fresh j
    have hdesc (i : ℕ) (hi : i ≤ 2) : y.mem (a + i) = x.mem (a + i) := by
      apply hframe
      intro l hl'
      have houtside := hdisjoint l (hl'.trans hj)
      change a + i ≠ slot l
      change slot l < src ∨ src + 4 * n ≤ slot l at houtside
      dsimp [a, desc, j]
      omega
    have hload : y.mem a = p := by simpa [p, slot, a] using hdesc 0 (by decide)
    have hcache : y.mem p = k := by
      apply hframe
      intro l hl'
      exact fun h => (Nat.ne_of_gt hl') (hdistinct j hj l (hl'.trans hj) h)
    have hd : 0 < d := hdiv j hj
    have hp : Fits W p := hptr j hj
    have hq : Fits W (k / d) := (hread j hj).of_le (Nat.div_le_self _ _)
    have hv : Fits W (k / d * f) := hproduct j hj
    have ha (i : ℕ) (hi : i ≤ 2) : Fits W (a + i) := hspace.of_le (by dsimp [a, desc, j]; omega)
    have ha₀ : Fits W a := by simpa using ha 0 (by decide)
    have hoff : Fits W (4 * j) := hspace.of_le (by omega)
    have hind : Fits W (j + 1) := hspace.of_le (by omega)
    let z := (y.set addr (4 * j)).set addr a |>.set target p |>.set value k
      |>.set addr (a + 1) |>.set divisor d |>.set value (k / d) |>.set addr (a + 2)
      |>.set factor f |>.set value v |>.write p v |>.set cursor (j + 1)
    have he : ExecWithin W step y z 12 := by
      unfold step
      ram_eval [z, hys, hy1, hy4, j, desc, a, slot, p, k, d, f, v, fresh,
        ColumnScoresRAM.replacement, ColumnScoresRAM.quotient,
        hload, hcache, hdesc 1 (by decide), hdesc 2 (by decide), hd, hp, hq, hv,
        ha₀, ha 1 (by decide), ha 2 (by decide), hoff, hind]
    have hm : z.mem = Function.update y.mem p v := rfl
    refine ⟨z, he, ⟨by simpa +decide [z] using hyl, by simpa +decide [z] using hys,
      by simpa +decide [z] using hy1, by simpa +decide [z] using hy4, ?_, ?_⟩,
      by simp +decide [z, j]⟩
    · intro i hi
      rw [hm]
      by_cases hij : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (fun he => hij (hdistinct i (by omega) j hj he))]
        exact hdone i (by omega)
    · intro i hi
      rw [hm, Function.update_of_ne (hi j (by omega))]
      exact hframe i (fun l hl' => hi l (by omega))
  have hstart : P (x.regs cursor) x :=
    ⟨hl, hs, h1, h4, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2.2⟩

end Rubik.ColumnCacheRAM
