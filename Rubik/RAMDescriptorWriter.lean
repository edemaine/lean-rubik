module

public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Write descriptor records generated during a counting loop. -/

@[expose] public section

namespace Rubik.RAMDescriptorWriter

open Cslib.WordRAM

variable {r : ℕ}

/-- A packed stream of equal-length records is equivalent to the individual
record assertions at the corresponding offsets. -/
theorem holds_records_iff {α : Type} {s base : ℕ} {xs : List α} {mem : ℕ → ℕ}
    (record : α → List ℕ) (hlen : ∀ a, (record a).length = s) :
    Block.HoldsList base (xs.flatMap record) mem ↔
      ∀ i : Fin xs.length, Block.HoldsList (base + i.val * s) (record (xs.get i)) mem := by
  induction xs generalizing base with
  | nil =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ => Block.holdsList_nil base mem⟩
  | cons a xs ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff, hlen, ih]
    constructor
    · rintro ⟨ha, hs⟩ i
      cases i using Fin.cases with
      | zero => simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, List.get_cons_zero] using ha
      | succ i =>
        change Block.HoldsList (base + (i.val + 1) * s) (record (xs.get i)) mem
        have he : base + (i.val + 1) * s = base + s + i.val * s := by ring
        exact he ▸ hs i
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, List.get_cons_zero] using h 0
      · have he : base + (i.val + 1) * s = base + s + i.val * s := by ring
        exact he ▸ h i.succ

theorem records_length {α : Type} {s : ℕ} (xs : List α) (record : α → List ℕ)
    (hlen : ∀ a, (record a).length = s) : (xs.flatMap record).length = xs.length * s := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, hlen, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm ..

def store (dest one : Fin r) : List (Fin r) → Code .standard r
  | [] => .op (.copy dest dest)
  | s :: ss => .seq (ram[*dest ← s; dest ← dest + one]) (store dest one ss)

theorem store_exec {w base : ℕ} (dest one : Fin r) (x : Data r) (rs : List (Fin r))
    (hd : x.regs dest = base) (h1 : x.regs one = 1) (hne : one ≠ dest)
    (hs : ∀ s ∈ rs, s ≠ dest) (hfit : Fits w (base + rs.length)) :
    ∃ y, ExecWithin w (store dest one rs) x y (2 * rs.length + 1) ∧
      y.regs dest = base + rs.length ∧
      Block.HoldsList base (rs.map x.regs) y.mem ∧
      (∀ a, a < base ∨ base + rs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i, i ≠ dest → y.regs i = x.regs i := by
  induction rs generalizing base x with
  | nil =>
    have he : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, by simpa using hd, Block.holdsList_nil base x.mem, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa only [store, List.length_nil, Nat.mul_zero, Nat.zero_add, he] using
      (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := dest) (s := dest))
  | cons s rs ih =>
    let t := (x.write base (x.regs s)).set dest (base + 1)
    have ht : ExecWithin w (ram[*dest ← s; dest ← dest + one]) x t 2 := by
      have hf : Fits w (base + 1) := hfit.of_le (by simp)
      ram_eval [t, hd, h1, hf]
    have hreg (i : Fin r) (hi : i ≠ dest) : t.regs i = x.regs i := Data.set_regs_of_ne hi _
    obtain ⟨y, hy, hyd, hyhold, hyframe, hyregs⟩ := ih t (base := base + 1)
      (Data.set_regs_self ..) ((hreg one hne).trans h1) (fun i hi => hs i (List.mem_cons_of_mem _ hi))
      (by simp only [List.length_cons] at hfit; exact hfit.of_le (by omega))
    have htail : rs.map t.regs = rs.map x.regs :=
      List.map_congr_left (fun i hi => hreg i (hs i (List.mem_cons_of_mem _ hi)))
    rw [htail] at hyhold
    have hfirst : Block.HoldsList base [x.regs s] y.mem := by
      intro i
      have hi : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
      change y.mem (base + i.val) = [x.regs s][i.val]
      simp only [hi, Nat.add_zero, List.getElem_cons_zero]
      exact (hyframe base (.inl (Nat.lt_succ_self _))).trans (Data.write_mem_self ..)
    refine ⟨y, (ht.seq hy).mono (by simp; omega), by simp only [List.length_cons]; omega,
      hfirst.append hyhold, ?_, fun i hi => (hyregs i hi).trans (hreg i hi)⟩
    intro a ha
    have hne' : a ≠ base := by simp only [List.length_cons] at ha; omega
    rw [hyframe a (by simp only [List.length_cons] at ha; omega)]
    exact Data.write_mem_of_ne hne' _

/-- A loop writes one possibly empty record per index. The callback accounts
for the arithmetic and the stores, including any branches it takes. -/
theorem stream_exec {w n t out : ℕ} (idx stop dest : Fin r) (body : Code .standard r)
    (record : ℕ → List ℕ) (R : Data r → Prop) (x : Data r)
    (hr : R x) (hi : x.regs idx = 0) (hd : x.regs dest = out)
    (hstop : ∀ y, R y → y.regs stop = n)
    (hstep : ∀ y, R y → y.regs idx < n →
      let j := y.regs idx
      let p := y.regs dest
      p = out + ((List.range j).flatMap record).length →
      ∃ z, ExecWithin w body y z t ∧ R z ∧ z.regs idx = j + 1 ∧
        z.regs dest = p + (record j).length ∧ Block.HoldsList p (record j) z.mem ∧
        ∀ a, a < p ∨ p + (record j).length ≤ a → z.mem a = y.mem a) :
    ∃ y, ExecWithin w (.loop (.lt idx stop) body) x y ((t + 2) * n + 2) ∧
      R y ∧ y.regs dest = out + ((List.range n).flatMap record).length ∧
      Block.HoldsList out ((List.range n).flatMap record) y.mem ∧
      ∀ a, a < out ∨ out + ((List.range n).flatMap record).length ≤ a → y.mem a = x.mem a := by
  let written (j : ℕ) := (List.range j).flatMap record
  let P (j : ℕ) (y : Data r) := R y ∧ y.regs dest = out + (written j).length ∧
    Block.HoldsList out (written j) y.mem ∧
    ∀ a, a < out ∨ out + (written j).length ≤ a → y.mem a = x.mem a
  have hp (j : ℕ) : written (j + 1) = written j ++ record j := by
    simp only [written, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hbody (y : Data r) (hy : P (y.regs idx) y) (hj : y.regs idx < n) :
      ∃ z, ExecWithin w body y z t ∧ P (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
    obtain ⟨z, hrun, hz, hzidx, hzd, hwrite, hframe⟩ := hstep y hy.1 hj hy.2.1
    have hold : Block.HoldsList out (written (y.regs idx)) z.mem := by
      apply hy.2.2.1.frame
      intro a _ ha
      exact hframe a (.inl (by rwa [hy.2.1]))
    refine ⟨z, hrun, ⟨hz, ?_, ?_, ?_⟩, hzidx⟩
    · rw [hzd, hy.2.1, hp, List.length_append, Nat.add_assoc]
    · rw [hp]
      rw [hy.2.1] at hwrite
      exact hold.append hwrite
    · intro a ha
      rw [hp, List.length_append] at ha
      rw [hframe a (by rw [hy.2.1]; omega)]
      exact hy.2.2.2 a (by omega)
  have hx : P (x.regs idx) x := by
    rw [hi]
    exact ⟨hr, by simpa [written] using hd, Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun y hy => hstop y hy.1) hbody (by omega) hx
  exact ⟨y, by simpa only [hi, Nat.sub_zero, Nat.mul_comm] using he, hy⟩

end Rubik.RAMDescriptorWriter
