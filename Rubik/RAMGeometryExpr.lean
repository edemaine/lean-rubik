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
  deriving DecidableEq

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

theorem Expr.size_pos (e : Expr vars) : 0 < e.size := by cases e <;> simp [Expr.size]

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


instance (n : ℕ) : OfNat (Expr vars) n := ⟨.constant n⟩
instance : Add (Expr vars) := ⟨.bin .add⟩
instance : Sub (Expr vars) := ⟨.bin .sub⟩
instance : Mul (Expr vars) := ⟨.bin .mul⟩
instance : Div (Expr vars) := ⟨.bin .div⟩
instance : Mod (Expr vars) := ⟨.bin .mod⟩

@[simp] theorem eval_nat (input : Fin vars → ℕ) (n : ℕ) : (OfNat.ofNat n : Expr vars).eval input = n := rfl
@[simp] theorem eval_add (input : Fin vars → ℕ) (a b : Expr vars) :
    (a + b).eval input = a.eval input + b.eval input := rfl
@[simp] theorem eval_sub (input : Fin vars → ℕ) (a b : Expr vars) :
    (a - b).eval input = a.eval input - b.eval input := rfl
@[simp] theorem eval_mul (input : Fin vars → ℕ) (a b : Expr vars) :
    (a * b).eval input = a.eval input * b.eval input := rfl
@[simp] theorem eval_div (input : Fin vars → ℕ) (a b : Expr vars) :
    (a / b).eval input = a.eval input / b.eval input := rfl
@[simp] theorem eval_mod (input : Fin vars → ℕ) (a b : Expr vars) :
    (a % b).eval input = a.eval input % b.eval input := rfl

def minimum (a b : Expr vars) : Expr vars := a - (a - b)

@[simp] theorem eval_minimum (input : Fin vars → ℕ) (a b : Expr vars) :
    (minimum a b).eval input = min (a.eval input) (b.eval input) := by
  simp only [minimum, eval_sub]
  omega

/-- The arithmetic used in geometry records, with no shifts or bitwise
operations. Bounds on intermediate values follow from the expression size. -/
def Expr.Arithmetic : Expr vars → Prop
  | .constant _ | .var _ => True
  | .bin op a b =>
    (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod) ∧ a.Arithmetic ∧ b.Arithmetic

def Expr.arithmeticDecidable : (e : Expr vars) → Decidable e.Arithmetic
  | .var _ | .constant _ => isTrue trivial
  | .bin op a b =>
    letI := a.arithmeticDecidable
    letI := b.arithmeticDecidable
    show Decidable ((op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod) ∧
      a.Arithmetic ∧ b.Arithmetic) from inferInstance

instance (e : Expr vars) : Decidable e.Arithmetic := e.arithmeticDecidable

def Expr.literalMax : Expr vars → ℕ
  | .var _ => 0
  | .constant v => v
  | .bin _ a b => max a.literalMax b.literalMax

private theorem op_le {op : BinOp} (h : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod)
    {a b L R : ℕ} (ha : a ≤ L) (hb : b ≤ R) (hL : 2 ≤ L) (hR : 2 ≤ R) :
    op.eval a b ≤ L * R := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · change a + b ≤ L * R
    have hr : R ≤ L * (R - 1) := by
      calc
        _ ≤ 2 * (R - 1) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hL
    have hsplit : L * R = L * (R - 1) + L := by
      calc
        _ = L * ((R - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · exact (Nat.sub_le _ _).trans (ha.trans (Nat.le_mul_of_pos_right _ (by omega)))
  · exact Nat.mul_le_mul ha hb
  · exact (Nat.div_le_self ..).trans (ha.trans (Nat.le_mul_of_pos_right _ (by omega)))
  · exact (Nat.mod_le ..).trans (ha.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem Expr.bounded {e : Expr vars} (h : e.Arithmetic) (input : Fin vars → ℕ) (B : ℕ)
    (hv : ∀ i, input i ≤ B) (hc : e.literalMax ≤ B) :
    e.eval input ≤ (B + 2) ^ e.size := by
  induction e with
  | var i => simpa [Expr.eval, Expr.size] using (hv i).trans (Nat.le_add_right _ 2)
  | constant v => simpa [Expr.eval, Expr.size, Expr.literalMax] using hc.trans (Nat.le_add_right _ 2)
  | bin op a b iha ihb =>
    obtain ⟨hop, ha, hb⟩ := h
    have hmax : max a.literalMax b.literalMax ≤ B := hc
    have h₂ (p : ℕ) (hp : 0 < p) : 2 ≤ (B + 2) ^ p :=
      (show 2 ≤ B + 2 by omega).trans (Nat.le_self_pow hp.ne' _)
    have hu := op_le hop (iha ha ((le_max_left ..).trans hmax)) (ihb hb ((le_max_right ..).trans hmax))
      (h₂ a.size a.size_pos) (h₂ b.size b.size_pos)
    rw [← Nat.pow_add] at hu
    exact hu.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

theorem Expr.safe_of_bound {W : ℕ} {e : Expr vars} (h : e.Arithmetic) (input : Fin vars → ℕ)
    (B : ℕ) (hv : ∀ i, input i ≤ B) (hc : e.literalMax ≤ B)
    (hf : Fits W ((B + 2) ^ e.size)) : e.Safe W input := by
  induction e with
  | var => trivial
  | constant => exact hf.of_le (Expr.bounded h input B hv hc)
  | bin op a b iha ihb =>
    obtain ⟨_, ha, hb⟩ := h
    have hmax : max a.literalMax b.literalMax ≤ B := hc
    refine ⟨iha ha ((le_max_left ..).trans hmax) (hf.of_le (Nat.pow_le_pow_right (by omega) ?_)),
      ihb hb ((le_max_right ..).trans hmax) (hf.of_le (Nat.pow_le_pow_right (by omega) ?_)),
      hf.of_le (Expr.bounded (e := .bin op a b) ⟨‹_›, ha, hb⟩ input B hv hc)⟩
    · change a.size ≤ a.size + b.size + 1; omega
    · change b.size ≤ a.size + b.size + 1; omega

end Rubik.RAMGeometryExpr
