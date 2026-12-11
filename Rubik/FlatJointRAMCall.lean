module

public import Rubik.FlatJointRAMLayout
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Initialize each callee from six read-only parameters. Subroutines reuse
the same register bank, with a shared cursor for appending move records. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr RAMRegisterInit

abbrev R : ℕ := 256
abbrev E := Expr 6

abbrev dest : Fin R := 255
abbrev dim : E := .var 0
abbrev unit : E := .var 1
abbrev log : E := .var 2
abbrev fixed : E := .var 3
abbrev block : E := .var 4
abbrev radix : E := .var 5

def exprWidth : E := block * unit
def exprPitch : E := 1024 * ((dim + 1) * (dim + 1)) + block * (dim + 1)
def exprBase (s : ℕ) : E := fixed + .constant s * exprPitch
def exprStrips : E := 2 * ((dim / exprWidth + 1) / 2) + 1

def params (t m : ℕ) : Fin 6 → ℕ :=
  ![m, unitFor t m, m.log2 + 1, Lookup.tableEnd t, blockRows t, 16 ^ blockRows t]

def Reads (t m : ℕ) (x : Data R) : Prop :=
  ∀ i : Fin 6, x.regs (Fin.castLE (by decide) i) = params t m i

theorem evalWidth (t m : ℕ) : exprWidth.eval (params t m) = width t (unitFor t m) := rfl

theorem evalBase (t m s : ℕ) : (exprBase s).eval (params t m) = base t m s := by
  simp [exprBase, exprPitch, params, Expr.eval, base, pitch, pow_two]

theorem evalStrips (t m : ℕ) :
    exprStrips.eval (params t m) = Sparse.oddStripCount m (width t (unitFor t m)) := rfl

def bank {n : ℕ} (hn : n ≤ 127) (out : Option (Fin n)) (i : Fin n) : Fin R :=
  if some i = out then dest else ⟨128 + i.val, by change 128 + i.val < 256; have := i.isLt; omega⟩

theorem bank_injective {n : ℕ} (hn : n ≤ 127) (out : Option (Fin n)) :
    Function.Injective (bank hn out) := by
  intro a b h
  unfold bank at h
  split at h <;> split at h
  · rename_i h₁ h₂
    exact Option.some.inj (h₁.trans h₂.symm)
  · have he := congrArg Fin.val h
    change 255 = 128 + b.val at he
    have := b.isLt
    omega
  · have he := congrArg Fin.val h
    change 128 + a.val = 255 at he
    have := a.isLt
    omega
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem bank_large {n : ℕ} (hn : n ≤ 127) (out : Option (Fin n)) (i : Fin n) :
    128 ≤ (bank hn out i).val := by
  unfold bank
  split
  · decide
  · exact Nat.le_add_right ..

def setupTasks {n : ℕ} (hn : n ≤ 127) (out : Option (Fin n)) (args : Fin n → E) :
    List (Assignment 6 R) :=
  ((List.finRange n).filter fun i => some i ≠ out).map fun i => (bank hn out i, args i)

def Sized {n : ℕ} (args : Fin n → E) : Prop := ∀ i, (args i).size ≤ 64

def setup {n : ℕ} (hn : n ≤ 127) (o : Option (Fin n)) (args : Fin n → E)
    (hs : Sized args) : Code .standard R :=
  program dest (setupTasks hn o args) (by
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    have he := hs i
    change 6 + (args i).size ≤ 256
    omega)

def call {n : ℕ} (hn : n ≤ 127) (o : Option (Fin n)) (args : Fin n → E) (hs : Sized args)
    (code : Code .standard n) : Code .standard R :=
  .seq (setup hn o args hs) (code.rename (bank hn o))

def setupTime {n : ℕ} (hn : n ≤ 127) (o : Option (Fin n)) (args : Fin n → E) : ℕ :=
  cost (setupTasks hn o args)

theorem setupTime_le {n : ℕ} (hn : n ≤ 127) (o : Option (Fin n)) (args : Fin n → E)
    (hs : Sized args) : setupTime hn o args ≤ 65 * n + 1 := by
  unfold setupTime cost setupTasks
  rw [List.map_map]
  let xs := (List.finRange n).filter fun i => some i ≠ o
  change (xs.map fun i => (args i).size + 1).sum + 1 ≤ _
  have h := List.sum_le_length_nsmul (xs.map fun i => (args i).size + 1) 65 (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.add_le_add_right (hs i) _)
  simp only [List.length_map, nsmul_eq_mul, Nat.cast_id] at h
  have hx : xs.length ≤ n := (List.length_filter_le ..).trans_eq (List.length_finRange)
  have hw := Nat.mul_le_mul_right 65 hx
  exact Nat.add_le_add_right (h.trans (hw.trans_eq (Nat.mul_comm _ _))) 1

private theorem setup_exec {t m n : ℕ} (hn : n ≤ 127) (o : Option (Fin n))
    (args : Fin n → E) (hs : Sized args) (x : Data R) (hr : Reads t m x)
    (hfit : ∀ i, (args i).Safe (wordWidth t m) (params t m)) :
    ∃ y, ExecWithin (wordWidth t m) (setup hn o args hs) x y (setupTime hn o args) ∧
      Reads t m y ∧ y.mem = x.mem ∧ y.regs dest = x.regs dest ∧
      ∀ i, some i ≠ o → (y.comap (bank hn o)).regs i = (args i).eval (params t m) := by
  let tasks := setupTasks hn o args
  have hspec (p : Assignment 6 R) (hp : p ∈ tasks) :
      ∃ i, some i ≠ o ∧ p = (bank hn o i, args i) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2, rfl⟩
  have hs' (p : Assignment 6 R) (hp : p ∈ tasks) : 6 + p.2.size ≤ 128 := by
    obtain ⟨i, _, rfl⟩ := hspec p hp
    have := hs i
    change 6 + (args i).size ≤ 128
    omega
  have hl (p : Assignment 6 R) (hp : p ∈ tasks) : 128 ≤ p.1.val := by
    obtain ⟨i, _, rfl⟩ := hspec p hp
    exact bank_large hn o i
  have hnodup : (tasks.map Prod.fst).Nodup := by
    simp only [tasks, setupTasks, List.map_map]
    exact ((List.nodup_finRange _).filter _).map (bank_injective hn o)
  have hdest : dest ∉ tasks.map Prod.fst := by
    intro h
    obtain ⟨a, ha, h⟩ := List.mem_map.mp h
    obtain ⟨i, hi, rfl⟩ := hspec a ha
    have he := congrArg Fin.val h
    simp only [bank, hi, ite_false] at he
    change 128 + i.val = 255 at he
    have := i.isLt
    omega
  obtain ⟨y, hy, hym, hyv, hyf⟩ := RAMRegisterInit.exec dest tasks x
    (fun p hp => (hs' p hp).trans (by decide)) hs' hl hnodup (params t m)
    (fun i _ => hr i) (fun p hp => by obtain ⟨i, _, rfl⟩ := hspec p hp; exact hfit i)
  refine ⟨y, hy, ?_, hym, hyf dest (.inr (by decide)) hdest, ?_⟩
  · intro i
    rw [hyf _ (.inl i.isLt) (by
      intro he
      obtain ⟨p, hp, he⟩ := List.mem_map.mp he
      have hh := hl p hp
      have hi : p.1.val = i.val := congrArg Fin.val he
      have := i.isLt
      omega)]
    exact hr i
  · intro i hi
    apply hyv (bank hn o i, args i)
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩, rfl⟩

theorem call_exec {t m n time : ℕ} (hn : n ≤ 127) (o : Option (Fin n))
    (args : Fin n → E) (hs : Sized args) (code : Code .standard n)
    (x : Data R) (hr : Reads t m x)
    (hfit : ∀ i, (args i).Safe (wordWidth t m) (params t m))
    {P : Data n → Prop}
    (hcall : ∀ a : Data n, a.mem = x.mem →
      (∀ i, some i ≠ o → a.regs i = (args i).eval (params t m)) →
      (∀ i, some i = o → a.regs i = x.regs dest) →
      ∃ b, ExecWithin (wordWidth t m) code a b time ∧ P b) :
    ∃ y, ExecWithin (wordWidth t m) (call hn o args hs code) x y (setupTime hn o args + time) ∧
      Reads t m y ∧ P (y.comap (bank hn o)) ∧
      (o = none → y.regs dest = x.regs dest) := by
  obtain ⟨a, ha, hra, ham, had, hav⟩ := setup_exec hn o args hs x hr hfit
  obtain ⟨y, hy, hP, hyf⟩ := ExecWithin.rename_post (bank_injective hn o)
    (hcall (a.comap (bank hn o)) ham hav (fun i hi => by simpa [bank, hi] using had))
  refine ⟨y, ha.seq hy, ?_, hP, ?_⟩
  · intro i
    rw [hyf _ (fun j hj => by
      have hj' : (bank hn o j).val = i.val := congrArg Fin.val hj
      have := bank_large hn o j
      have := i.isLt
      omega)]
    exact hra i
  · intro hnone
    rw [hyf dest (fun j hj => by
      have hj' := congrArg Fin.val hj
      simp only [bank, hnone, reduceCtorEq, ite_false] at hj'
      change 128 + j.val = 255 at hj'
      have := j.isLt
      omega)]
    exact had

end Rubik.Flat.JointRouting.SolverRAM
