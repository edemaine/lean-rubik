module

public import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compile arithmetic expressions for dimension-dependent layout records.
Variables use fixed read-only registers and expression nodes use a
separate scratch interval. -/

@[expose] public section

namespace Rubik.RAMGeometryExpr

open Cslib.WordRAM

inductive Expr (vars : ℕ) where
  | constant (value : ℕ)
  | var (slot : Fin vars)
  | bin (op : BinOp) (a b : Expr vars)

variable {vars : ℕ}

def Expr.eval (input : Fin vars → ℕ) : Expr vars → ℕ
  | .constant value => value
  | .var slot => input slot
  | .bin op a b => op.eval (a.eval input) (b.eval input)

def Expr.size : Expr vars → ℕ
  | .constant _ | .var _ => 1
  | .bin _ a b => a.size + b.size + 1

def Expr.Safe (w : ℕ) (input : Fin vars → ℕ) : Expr vars → Prop
  | .constant v => Fits w v
  | .var _ => True
  | .bin op a b => a.Safe w input ∧ b.Safe w input ∧ Fits w (op.eval (a.eval input) (b.eval input))

private theorem Expr.size_pos (e : Expr vars) : 0 < e.size := by cases e <;> simp [Expr.size]

def evalCode {r atReg : ℕ} (e : Expr vars) (hvars : vars ≤ atReg)
    (hsize : atReg + e.size ≤ r) : Code .standard r :=
  let dest := (⟨atReg, by have := e.size_pos; omega⟩ : Fin r)
  match e with
  | .constant v => .op (.const dest v)
  | .var i =>
    .op (.copy dest ⟨i.val, by have := i.isLt; have := e.size_pos; omega⟩)
  | .bin op a b =>
    have hsz : atReg + (a.size + b.size + 1) ≤ r := hsize
    let left : Fin r := ⟨atReg + 1, by have := a.size_pos; omega⟩
    let right : Fin r := ⟨atReg + 1 + a.size, by have := b.size_pos; omega⟩
    .seq (evalCode a (atReg := atReg + 1) (by omega) (by omega))
      (.seq (evalCode b (atReg := atReg + 1 + a.size) (by omega) (by omega))
        (.op (.bin op dest left right)))

/-- Evaluate one expression in native instructions, preserving the input
registers and all memory. -/
theorem eval_exec {W r atReg : ℕ} (e : Expr vars) (x : Data r) (hvars : vars ≤ atReg)
    (hsize : atReg + e.size ≤ r) (input : Fin vars → ℕ)
    (hread : ∀ i : Fin vars, x.regs ⟨i.val, by have := i.isLt; have := e.size_pos; omega⟩ = input i)
    (hs : e.Safe W input) :
    ∃ y, ExecWithin W (evalCode e hvars hsize) x y e.size ∧ y.mem = x.mem ∧
      y.regs ⟨atReg, by have := e.size_pos; omega⟩ = e.eval input ∧
      ∀ i : Fin r, i.val < atReg ∨ atReg + e.size ≤ i.val → y.regs i = x.regs i := by
  induction e generalizing atReg x with
  | constant v =>
    let dest : Fin r := ⟨atReg, by simp [Expr.size] at hsize; omega⟩
    let y := x.set dest v
    refine ⟨y, ExecWithin.const hs, rfl, Data.set_regs_self .., ?_⟩
    intro i hi
    apply Data.set_regs_of_ne
    intro he
    have hv := congrArg Fin.val he
    change i.val = atReg at hv
    simp only [Expr.size] at hi
    omega
  | var slot =>
    let dest : Fin r := ⟨atReg, by simp [Expr.size] at hsize; omega⟩
    let src : Fin r := ⟨slot.val, by have := slot.isLt; omega⟩
    let y := x.set dest (input slot)
    have hy : ExecWithin W (evalCode (.var slot) hvars hsize) x y 1 := by
      have h := ExecWithin.copy (B := .standard) (w := W) (x := x) (d := dest) (s := src)
      change ExecWithin W (.op (.copy dest src)) x y 1
      simpa only [y, show x.regs src = input slot from hread slot] using h
    refine ⟨y, hy, rfl, Data.set_regs_self .., ?_⟩
    intro i hi
    apply Data.set_regs_of_ne
    intro he
    have hv := congrArg Fin.val he
    change i.val = atReg at hv
    simp only [Expr.size] at hi
    omega
  | bin op a b iha ihb =>
    have hsz : atReg + (a.size + b.size + 1) ≤ r := hsize
    let dest : Fin r := ⟨atReg, by omega⟩
    let left : Fin r := ⟨atReg + 1, by have := a.size_pos; omega⟩
    let right : Fin r := ⟨atReg + 1 + a.size, by have := b.size_pos; omega⟩
    obtain ⟨y, hy, hym, hyv, hyr⟩ := iha x (atReg := atReg + 1) (by omega) (by omega) hread hs.1
    have hyr' (i : Fin vars) :
        y.regs ⟨i.val, by have := i.isLt; omega⟩ = input i :=
      (hyr _ (.inl (by change i.val < atReg + 1; have := i.isLt; omega))).trans (hread i)
    obtain ⟨z, hz, hzm, hzv, hzr⟩ := ihb y (atReg := atReg + 1 + a.size)
      (by omega) (by omega) hyr' hs.2.1
    have hleft : z.regs left = a.eval input :=
      (hzr left (.inl (by change atReg + 1 < atReg + 1 + a.size; have := a.size_pos; omega))).trans hyv
    have hright : z.regs right = b.eval input := hzv
    let t := z.set dest (op.eval (a.eval input) (b.eval input))
    have ht : ExecWithin W (.op (.bin op dest left right)) z t 1 := by
      have hf : Fits W (op.eval (z.regs left) (z.regs right)) := by rw [hleft, hright]; exact hs.2.2
      have he := ExecWithin.bin (f := op) (d := dest) (x := z) (i := left) (j := right) hf
      simpa only [hleft, hright, t] using he
    refine ⟨t, ?_, hzm.trans hym, Data.set_regs_self .., ?_⟩
    · change ExecWithin W (.seq _ (.seq _ (.op (.bin op dest left right)))) x t _
      exact (hy.seq (hz.seq ht)).mono (by simp only [Expr.size]; omega)
    · intro i hi
      have hne : i ≠ dest := fun he => by
        have hv := congrArg Fin.val he
        change i.val = atReg at hv
        simp only [Expr.size] at hi
        omega
      simp only [Expr.size] at hi
      have hb : i.val < atReg + 1 + a.size ∨ atReg + 1 + a.size + b.size ≤ i.val := by
        rcases hi with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      have ha : i.val < atReg + 1 ∨ atReg + 1 + a.size ≤ i.val := by
        rcases hi with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      exact (Data.set_regs_of_ne hne _).trans ((hzr i hb).trans (hyr i ha))

end Rubik.RAMGeometryExpr
