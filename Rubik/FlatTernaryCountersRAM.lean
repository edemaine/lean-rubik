module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Advance the counters for one request size by the selected row's flags. -/

@[expose] public section

namespace Rubik.Flat.Ternary.CountersRAM

open Cslib.WordRAM

abbrev index : Fin 9 := 0
abbrev limit : Fin 9 := 1
abbrev counters : Fin 9 := 2
abbrev flags : Fin 9 := 3
abbrev one : Fin 9 := 4
abbrev countAddr : Fin 9 := 5
abbrev flagAddr : Fin 9 := 6
abbrev value : Fin 9 := 7
abbrev increment : Fin 9 := 8

def step : Code .standard 9 := ram[
  countAddr ← counters + index;
  flagAddr ← flags + index;
  value ← *countAddr;
  increment ← *flagAddr;
  value ← value + increment;
  *countAddr ← value;
  index ← index + one ]

def code : Code .standard 9 := .loop (.lt index limit) step

structure Registers (x : Data 9) (n dst src : ℕ) : Prop where
  limit_eq : x.regs limit = n
  counters_eq : x.regs counters = dst
  flags_eq : x.regs flags = src
  one_eq : x.regs one = 1

theorem exec {W n dst src : ℕ} (x : Data 9) (hr : Registers x n dst src)
    (hi : x.regs index = 0) (hsep : dst + n ≤ src) (haddr : Fits W (src + n))
    (hvalue : ∀ i < n, Fits W (x.mem (dst + i) + x.mem (src + i))) :
    ∃ y, ExecWithin W code x y (9 * n + 2) ∧ Registers y n dst src ∧
      (∀ i < n, y.mem (dst + i) = x.mem (dst + i) + x.mem (src + i)) ∧
      ∀ a, ¬(dst ≤ a ∧ a < dst + n) → y.mem a = x.mem a := by
  let val (i : ℕ) := x.mem (dst + i) + x.mem (src + i)
  let P (i : ℕ) (z : Data 9) : Prop :=
    Registers z n dst src ∧ (∀ j < i, z.mem (dst + j) = val j) ∧
      ∀ a, ¬(dst ≤ a ∧ a < dst + i) → z.mem a = x.mem a
  have hstep (z : Data 9) (hz : P (z.regs index) z) (h : z.regs index < n) :
      ∃ y, ExecWithin W step z y 7 ∧ P (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨hzr, hzread, hzframe⟩ := hz
    let i := z.regs index
    let a := dst + i
    let b := src + i
    let u := x.mem a
    let v := x.mem b
    let y := ((((z.set countAddr a).set flagAddr b).set value u).set increment v).set value (val i)
      |>.write a (val i) |>.set index (i + 1)
    have hza : z.mem a = u := hzframe a (by unfold a; omega)
    have hzb : z.mem b = v := hzframe b (by unfold b; omega)
    have ha : Fits W a := haddr.of_le (by unfold a; omega)
    have hb : Fits W b := haddr.of_le (by unfold b; omega)
    have hi' : Fits W (i + 1) := haddr.of_le (by omega)
    have hv : Fits W (val i) := hvalue i h
    have he : ExecWithin W step z y 7 := by
      unfold step
      ram_eval [y, i, a, b, u, v, val, hza, hzb, ha, hb, hi', hv, hzr.counters_eq, hzr.flags_eq, hzr.one_eq]
    have hyr : Registers y n dst src := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hzr
      exact ⟨by simpa +decide [y] using h₁, by simpa +decide [y] using h₂,
        by simpa +decide [y] using h₃, by simpa +decide [y] using h₄⟩
    have hmem : y.mem = Function.update z.mem (dst + i) (val i) := rfl
    obtain ⟨hread, hframe⟩ := prefix_write_step hzread hzframe hmem
    exact ⟨y, he, ⟨hyr, hread, hframe⟩, by simp [y, i]⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (x := x) P (fun _ h => h.1.limit_eq)
    hstep (by omega) (by rw [hi]; exact ⟨hr, by simp, fun _ _ => rfl⟩)
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hy⟩

end Rubik.Flat.Ternary.CountersRAM
