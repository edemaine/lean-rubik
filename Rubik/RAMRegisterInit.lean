module

public import Rubik.RAMGeometryExpr
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Evaluate fixed arithmetic expressions into distinct target registers.
The inputs and scratch occupy the prefix of the register file. -/

@[expose] public section

namespace Rubik.RAMRegisterInit

open Cslib.WordRAM RAMGeometryExpr

variable {vars size : ℕ}

abbrev Assignment (vars size : ℕ) := Fin size × Expr vars

def assign (e : Assignment vars size) (hs : vars + e.2.size ≤ size) : Code .standard size :=
  let tmp : Fin size := ⟨vars, by have := e.2.size_pos; omega⟩
  .seq (evalCode e.2 le_rfl hs) (.op (.copy e.1 tmp))

def program (spare : Fin size) (xs : List (Assignment vars size))
    (hs : ∀ p ∈ xs, vars + p.2.size ≤ size) : Code .standard size :=
  match xs with
  | [] => .op (.copy spare spare)
  | p :: ps => .seq (assign p (hs p (List.mem_cons_self ..)))
      (program spare ps (fun q hq => hs q (List.mem_cons_of_mem _ hq)))

def cost (xs : List (Assignment vars size)) : ℕ := (xs.map (fun p => p.2.size + 1)).sum + 1

theorem exec {W scratch : ℕ} (spare : Fin size) (xs : List (Assignment vars size))
    (x : Data size) (hs : ∀ p ∈ xs, vars + p.2.size ≤ size)
    (hroom : ∀ p ∈ xs, vars + p.2.size ≤ scratch)
    (hdst : ∀ p ∈ xs, scratch ≤ p.1.val)
    (hn : (xs.map Prod.fst).Nodup)
    (input : Fin vars → ℕ) (hinput : ∀ i : Fin vars, ∀ hi : i.val < size, x.regs ⟨i.val, hi⟩ = input i)
    (hfit : ∀ p ∈ xs, p.2.Safe W input) :
    ∃ y, ExecWithin W (program spare xs hs) x y (cost xs) ∧ y.mem = x.mem ∧
      (∀ p ∈ xs, y.regs p.1 = p.2.eval input) ∧
      ∀ i : Fin size, (i.val < vars ∨ scratch ≤ i.val) → i ∉ xs.map Prod.fst → y.regs i = x.regs i := by
  induction xs generalizing x with
  | nil =>
    have he : x.set spare (x.regs spare) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, rfl, by simp, fun _ _ _ => rfl⟩
    simpa only [program, cost, List.map_nil, List.sum_nil, Nat.zero_add, he] using
      (ExecWithin.copy (B := .standard) (w := W) (x := x) (d := spare) (s := spare))
  | cons p ps ih =>
    have hp : p ∈ p :: ps := List.mem_cons_self ..
    have hpr := hroom p hp
    have hpd := hdst p hp
    obtain ⟨a, ha, ham, hav, haf⟩ := eval_exec p.2 x le_rfl (hs p hp) input (fun i => hinput i _) (hfit p hp)
    let b := a.set p.1 (p.2.eval input)
    have hb : ExecWithin W (assign p (hs p hp)) x b (p.2.size + 1) := by
      unfold assign
      exact ha.seq (by
        simpa only [hav, b] using (ExecWithin.copy (B := .standard) (w := W) (x := a)
          (d := p.1) (s := ⟨vars, by have := p.2.size_pos; omega⟩)))
    have hbr (i : Fin size) (hl : i.val < vars ∨ scratch ≤ i.val) (hi : i ≠ p.1) :
        b.regs i = x.regs i :=
      (Data.set_regs_of_ne hi _).trans (haf i (hl.imp_right (hpr.trans ·)))
    have hbi (i : Fin vars) (hi : i.val < size) : b.regs ⟨i.val, hi⟩ = input i := by
      rw [hbr _ (.inl (show i.val < vars from i.isLt)) (fun he => by
        have he' : i.val = p.1.val := congrArg Fin.val he
        have := i.isLt
        omega)]
      exact hinput i hi
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨y, hy, hym, hyv, hyf⟩ := ih b
      (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      (fun q hq => hroom q (List.mem_cons_of_mem _ hq))
      (fun q hq => hdst q (List.mem_cons_of_mem _ hq)) hn.2 hbi
      (fun q hq => hfit q (List.mem_cons_of_mem _ hq))
    refine ⟨y, ?_, hym.trans ham, ?_, ?_⟩
    · simpa only [program, cost, List.map_cons, List.sum_cons, Nat.add_assoc] using hb.seq hy
    · intro q hq
      rcases List.mem_cons.mp hq with he | hq
      · subst q
        exact (hyf p.1 (.inr hpd) hn.1).trans (Data.set_regs_self ..)
      · exact hyv q hq
    · intro i hi hne
      simp only [List.map_cons, List.mem_cons, not_or] at hne
      exact (hyf i hi hne.2).trans (hbr i hi hne.1)

end Rubik.RAMRegisterInit
