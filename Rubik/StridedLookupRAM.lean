module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Map a finite lookup table over a strided source and store the words at
a possibly different stride. This converts between rows and column blocks. -/

@[expose] public section

namespace Rubik.StridedLookupRAM

open Cslib.WordRAM

abbrev index : Fin 12 := 0
abbrev limit : Fin 12 := 1
abbrev source : Fin 12 := 2
abbrev target : Fin 12 := 3
abbrev sourceStride : Fin 12 := 4
abbrev targetStride : Fin 12 := 5
abbrev table : Fin 12 := 6
abbrev one : Fin 12 := 7
abbrev addr : Fin 12 := 8
abbrev readOffset : Fin 12 := 9
abbrev writeOffset : Fin 12 := 10
abbrev dataWord : Fin 12 := 11

def step : Code .standard 12 := ram[
  readOffset ← index * sourceStride;
  addr ← source + readOffset;
  dataWord ← *addr;
  addr ← table + dataWord;
  dataWord ← *addr;
  writeOffset ← index * targetStride;
  addr ← target + writeOffset;
  *addr ← dataWord;
  index ← index + one ]

def code : Code .standard 12 := .loop (.lt index limit) step

structure Layout where
  length : ℕ
  source : ℕ
  target : ℕ
  sourceStride : ℕ
  targetStride : ℕ
  table : ℕ
  entries : ℕ

def sourceAt (l : Layout) (i : ℕ) : ℕ := l.source + i * l.sourceStride
def targetAt (l : Layout) (i : ℕ) : ℕ := l.target + i * l.targetStride
def Owns (l : Layout) (k p : ℕ) : Prop := ∃ j < k, p = targetAt l j

structure Registers (l : Layout) (x : Data 12) : Prop where
  length_eq : x.regs limit = l.length
  source_eq : x.regs source = l.source
  target_eq : x.regs target = l.target
  sourceStride_eq : x.regs sourceStride = l.sourceStride
  targetStride_eq : x.regs targetStride = l.targetStride
  table_eq : x.regs table = l.table
  one_eq : x.regs one = 1

private theorem target_injective (l : Layout) (h : 0 < l.targetStride) :
    Function.Injective (targetAt l) := by
  intro i j he
  exact Nat.eq_of_mul_eq_mul_right h (Nat.add_left_cancel he)

theorem exec {W : ℕ} (l : Layout) (x : Data 12) (hr : Registers l x)
    (hi : x.regs index = 0) (hstride : 0 < l.targetStride)
    (hs : ∀ j < l.length, sourceAt l j < l.target) (ht : l.table + l.entries ≤ l.target)
    (haddr : Fits W (targetAt l l.length)) (hinput : ∀ j < l.length, x.mem (sourceAt l j) < l.entries) :
    ∃ y, ExecWithin W code x y (11 * l.length + 2) ∧ Registers l y ∧
      (∀ j < l.length, y.mem (targetAt l j) = x.mem (l.table + x.mem (sourceAt l j))) ∧
      ∀ p, ¬Owns l l.length p → y.mem p = x.mem p := by
  let P (i : ℕ) (z : Data 12) : Prop :=
    Registers l z ∧
    (∀ j < i, z.mem (targetAt l j) = x.mem (l.table + x.mem (sourceAt l j))) ∧
    ∀ p, ¬Owns l i p → z.mem p = x.mem p
  have hout (i : ℕ) : l.target ≤ targetAt l i := Nat.le_add_right ..
  have hprotect (i p : ℕ) (hp : p < l.target) : ¬Owns l i p := by
    rintro ⟨j, _, rfl⟩
    exact (not_lt_of_ge (hout j)) hp
  have hloop (z : Data 12) (hz : P (z.regs index) z) (hj : z.regs index < l.length) :
      ∃ y, ExecWithin W step z y 9 ∧ P (z.regs index + 1) y ∧ y.regs index = z.regs index + 1 := by
    let j := z.regs index
    let fromOffset := j * l.sourceStride
    let toOffset := j * l.targetStride
    let src := sourceAt l j
    let dst := targetAt l j
    let d := x.mem src
    let lookup := l.table + d
    let a := (z.set readOffset fromOffset).set addr src
    let b := ((a.set dataWord d).set addr lookup).set dataWord (x.mem lookup)
    let c := ((b.set writeOffset toOffset).set addr dst).write dst (x.mem lookup)
    let y := c.set index (j + 1)
    have hs' : src < l.target := hs _ hj
    have ht' : lookup < l.target := by
      have hd : x.mem src < l.entries := hinput j hj
      unfold lookup d
      omega
    have hd : z.mem src = d := hz.2.2 _ (hprotect j _ hs')
    have hl : z.mem lookup = x.mem lookup := hz.2.2 _ (hprotect j _ ht')
    have hfrom : Fits W src := haddr.of_le (hs'.le.trans (hout _))
    have hoff : Fits W fromOffset := hfrom.of_le (Nat.le_add_left ..)
    have hlook : Fits W lookup := haddr.of_le (ht'.le.trans (hout _))
    have hto : Fits W dst := haddr.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _)
    have htoff : Fits W toOffset := hto.of_le (Nat.le_add_left ..)
    have hinc : Fits W (j + 1) := haddr.of_le
      (hj.trans_le ((Nat.le_mul_of_pos_right _ hstride).trans (Nat.le_add_left ..)))
    obtain ⟨hn, hrs, hrt, hss, hts, htbl, h1⟩ := hz.1
    have hy : ExecWithin W step z y 9 := by
      unfold step
      dsimp only [d, src, lookup, dst, fromOffset, toOffset, j, sourceAt, targetAt] at hd hl hoff hfrom hlook htoff hto hinc
      ram_eval [a, b, c, y, d, src, dst, sourceAt, targetAt, lookup, fromOffset, toOffset, j, hrs,
        hrt, hss, hts, htbl, hd, hl, h1, hoff, hfrom, hlook, htoff, hto, hinc]
    refine ⟨y, hy, ⟨?_, ?_, ?_⟩, by simp [y, j]⟩
    · constructor <;> simp +decide [y, c, b, a, Data.write, hn, hrs, hrt, hss, hts, htbl, h1,
        Data.set_regs_of_ne]
    · intro k hk
      by_cases he : k = j
      · subst k
        exact Data.write_mem_self .. 
      · have hne : targetAt l k ≠ dst := fun h' => he (target_injective l hstride h')
        change Function.update z.mem dst (x.mem lookup) (targetAt l k) = _
        rw [Function.update_of_ne hne]
        exact hz.2.1 k (by omega)
    · intro p hp
      have hne : p ≠ dst := fun h' => hp ⟨j, Nat.lt_succ_self j, h'⟩
      change Function.update z.mem dst (x.mem lookup) p = _
      rw [Function.update_of_ne hne]
      exact hz.2.2 p (fun ⟨k, hk, hp'⟩ => hp ⟨k, Nat.lt_succ_of_lt hk, hp'⟩)
  have hinit : P (x.regs index) x :=
    ⟨hr, fun _ hj => by simp only [hi, Nat.not_lt_zero] at hj, fun _ _ => rfl⟩
  obtain ⟨y, hy, hP, _⟩ := ExecWithin.loop_count P (fun _ hz => hz.1.length_eq) hloop
    (by rw [hi]; exact Nat.zero_le _) hinit
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using hy, hP⟩

end Rubik.StridedLookupRAM
