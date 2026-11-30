module

public import CslibFrontier.Computability.WordRAM.Structured
import Mathlib.Tactic

/-! Dispatch on a finite table of fixed word-RAM routines. -/

@[expose] public section

namespace Rubik.RAMDispatch

open Cslib.WordRAM

variable {r : ℕ}

def code (tag scratch : Fin r) : ℕ → List (Code .standard r) → Code .standard r
  | _, [] => .op (.copy scratch scratch)
  | first, c :: cs => .seq (.op (.const scratch first))
    (.branch (.eq tag scratch) c (code tag scratch (first + 1) cs))

theorem exec {w T : ℕ} (tag scratch : Fin r) (hne : tag ≠ scratch)
    (first : ℕ) (cs : List (Code .standard r)) (i : Fin cs.length) (x : Data r)
    (htag : x.regs tag = first + i.val) (hfit : Fits w (first + cs.length))
    (Q : Data r → Prop)
    (hcase : ∀ a, a.mem = x.mem → (∀ j ≠ scratch, a.regs j = x.regs j) →
      ∃ y, ExecWithin w (cs.get i) a y T ∧ Q y) :
    ∃ y, ExecWithin w (code tag scratch first cs) x y (3 * cs.length + T) ∧ Q y := by
  induction cs generalizing first x with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    let a := x.set scratch first
    have ha : ExecWithin (B := .standard) w (.op (.const scratch first)) x a 1 :=
      ExecWithin.const (hfit.of_le (Nat.le_add_right ..))
    have har (j : Fin r) (hj : j ≠ scratch) : a.regs j = x.regs j := by
      simp only [a, Data.set_regs, Function.update_of_ne hj]
    have hat : a.regs tag = first + i.val := (har tag hne).trans htag
    have has : a.regs scratch = first := Function.update_self ..
    cases hi : i.val with
    | zero =>
      have hc : (c :: cs).get i = c := by
        obtain rfl : i = 0 := Fin.ext hi
        rfl
      obtain ⟨y, hy, hQ⟩ := hcase a rfl har
      rw [hc] at hy
      have ht : (Cond.eq tag scratch).Holds a := by simp [Cond.Holds, hat, has, hi]
      exact ⟨y, (ha.seq (ExecWithin.branch_pos ht hy)).mono (by simp; omega), hQ⟩
    | succ k =>
      have hlt : k < cs.length := by have := i.isLt; simp only [List.length_cons] at this; omega
      let j : Fin cs.length := ⟨k, hlt⟩
      have hc : (c :: cs).get i = cs.get j := by
        obtain rfl : i = j.succ := Fin.ext hi
        rfl
      have hat' : a.regs tag = (first + 1) + j.val := by rw [hat, hi]; simp [j]; omega
      have hfit' : Fits w ((first + 1) + cs.length) := hfit.of_le (by simp; omega)
      obtain ⟨y, hy, hQ⟩ := ih (first + 1) j a hat' hfit' (fun b hbm hbr => by
        rw [← hc]
        exact hcase b hbm (fun d hd => (hbr d hd).trans (har d hd)))
      have ht : ¬(Cond.eq tag scratch).Holds a := by
        simp only [Cond.Holds, hat, has, hi]
        omega
      exact ⟨y, (ha.seq (ExecWithin.branch_neg ht hy)).mono (by simp; omega), hQ⟩

end Rubik.RAMDispatch
