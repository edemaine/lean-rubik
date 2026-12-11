module

public import Rubik.FlatFourChoiceEmitReady
import Rubik.RAMGeometryRecords
import Mathlib.Tactic

/-! Compile the finite preparation and cross scan plans to native
arithmetic instructions that write their descriptors for the input size. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout.ScanGeometry

open Cslib.WordRAM RAMGeometryExpr

attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

inductive Kind
  | prep
  | mid
  | cross (pivot : Bool)

abbrev E := Expr 6

def args (m : ℕ) : Fin 6 → ℕ :=
  ![m, base m 24, base m 7, base m 2, base m 3, base m 6]

def fields (n addr stride select first step : E) : List E :=
  [.constant 0, n, addr, stride, select, first, step, .constant 1]

def main : MovePlan.Scan → List E
  | .rows a => fields (.var 0) (.var 1) 1 (.constant a.val) (.constant (18 + GroupedRAM.rowTag)) 36
  | .cols b => fields (.var 0) 0 0 0 (.constant (18 + GroupedRAM.colTag b)) 18
  | .middle => fields (.var 0) (.var 2) 1 1 (.constant (18 + GroupedRAM.rowTag)) 36

def cross (pivot : Bool) : Odd.FourChoiceRAM.PrefixRAM.Scan → List E
  | .pivot => fields 1 (.var 5) 0 1 (.constant GroupedRAM.rowTag) 0
  | .rows b => fields (.var 0) (Expr.var 3 + .constant b.toNat) 2 1
      (.constant (18 * (b.toNat + 1) + GroupedRAM.rowTag)) 36
  | .cols b => fields (.var 0) (Expr.var 4 + .constant (if pivot then !b else b).toNat)
      2 (.constant (!pivot).toNat) (.constant (18 + GroupedRAM.colTag b)) 18
  | .shiftRows => fields (.var 0) (.var 2) 1 1 (.constant (18 + GroupedRAM.rowTag)) 36
  | .shiftCols => fields (.var 0) 0 0 0 (.constant (18 + GroupedRAM.colTag true)) 18

def records : Kind → List (List E)
  | .prep => MovePlan.preparation.map main
  | .mid => [main .middle]
  | .cross b => Odd.FourChoiceRAM.PrefixRAM.scans.map (cross b)

def slot : Kind → ℕ
  | .prep => 20
  | .mid => 21
  | .cross b => 22 + b.toNat

def count : Kind → ℕ
  | .prep => 108
  | .mid => 1
  | .cross _ => 7

def layouts (m : ℕ) : Kind → ℕ → Rubik.Flat.Ternary.MoveScanRAM.Layout
  | .prep => MovePlan.layoutAt m (moves m 0).scans MovePlan.preparation
  | .mid => MovePlan.layoutAt m (moves m 0).scans [.middle]
  | .cross b => Odd.FourChoiceRAM.PrefixRAM.layoutAt (odd m 0).cross m b

private theorem main_eval' (m p q r c v : ℕ) (s : MovePlan.Scan) :
    recordWords (main s) (![m, p, q, r, c, v] : Fin 6 → ℕ) =
      (Rubik.Flat.Ternary.MoveScanPass.fields (MovePlan.scanLayout m ⟨p, q, 0⟩ s)).map Prod.snd := by
  cases s <;> rfl

private theorem cross_eval' (m p q r c v : ℕ) (b : Bool) (s : Odd.FourChoiceRAM.PrefixRAM.Scan) :
    recordWords (cross b s) (![m, p, q, r, c, v] : Fin 6 → ℕ) =
      (Rubik.Flat.Ternary.MoveScanPass.fields (Odd.FourChoiceRAM.PrefixRAM.scanLayout ⟨v, r, c, q, 0⟩ m b s)).map Prod.snd := by
  cases s <;> rfl

private theorem main_eval (m : ℕ) (s : MovePlan.Scan) :
    recordWords (main s) (args m) =
      (Rubik.Flat.Ternary.MoveScanPass.fields (MovePlan.scanLayout m (moves m 0).scans s)).map Prod.snd :=
  main_eval' m (base m 24) (base m 7) (base m 2) (base m 3) (base m 6) s

private theorem cross_eval (m : ℕ) (b : Bool) (s : Odd.FourChoiceRAM.PrefixRAM.Scan) :
    recordWords (cross b s) (args m) =
      (Rubik.Flat.Ternary.MoveScanPass.fields (Odd.FourChoiceRAM.PrefixRAM.scanLayout (odd m 0).cross m b s)).map Prod.snd :=
  cross_eval' m (base m 24) (base m 7) (base m 2) (base m 3) (base m 6) b s

private theorem length_records (k : Kind) : (records k).length = count k := by
  cases k <;> rfl

private theorem word_length (k : Kind) (r : List E) (hr : r ∈ records k) : r.length = 8 := by
  cases k with
  | prep =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    cases s <;> rfl
  | mid => simp only [records, List.mem_singleton] at hr; subst r; rfl
  | cross b =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    cases s <;> rfl

private def good (e : E) : Prop :=
  e.Arithmetic ∧ e.size ≤ 3 ∧ e.literalMax ≤ 64

private theorem main_bound (s : MovePlan.Scan) (e : E) (h : e ∈ main s) : good e := by
  have hr : GroupedRAM.rowTag < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
  have hc (b : Bool) : GroupedRAM.colTag b < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
  cases s with
  | rows a =>
    have ha := a.isLt
    simp only [main, fields, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [good, Expr.Arithmetic, Expr.size, Expr.literalMax, *]
    all_goals omega
  | cols b =>
    have hb := hc b
    simp only [main, fields, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [good, Expr.Arithmetic, Expr.size, Expr.literalMax, *]
    all_goals omega
  | middle =>
    simp only [main, fields, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [good, Expr.Arithmetic, Expr.size, Expr.literalMax, *]
    all_goals omega

private theorem cross_bound (b : Bool) (s : Odd.FourChoiceRAM.PrefixRAM.Scan) (e : E) (h : e ∈ cross b s) :
    good e := by
  cases s <;> try (rename_i a; cases a)
  all_goals cases b
  all_goals
    simp only [cross, fields, List.mem_cons, List.not_mem_nil, or_false] at h;
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold good <;> decide

private theorem fields_bound (k : Kind) (e : E) (h : e ∈ (records k).flatten) : good e := by
  obtain ⟨r, hr, hre⟩ := List.mem_flatten.mp h
  cases k with
  | prep =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact main_bound s e hre
  | mid =>
    simp only [records, List.mem_singleton] at hr
    subst r
    exact main_bound .middle e hre
  | cross b =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact cross_bound b s e hre

abbrev dest : Fin 11 := 10
abbrev one : Fin 11 := 9

def code (k : Kind) : Code .standard 11 :=
  recordCode dest one (records k).flatten (fun e he => by
    have := (fields_bound k e he).2.1
    omega)

private theorem packed_length (rs : List (List E)) (h : ∀ r ∈ rs, r.length = 8) :
    rs.flatten.length = rs.length * 8 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hl := h r (List.mem_cons_self ..)
    have hs := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem packed_at (f : List E → List ℕ) (rs : List (List E)) {p : ℕ} {mem : ℕ → ℕ}
    (hw : Block.HoldsList p (rs.flatMap f) mem) (hl : ∀ r ∈ rs, (f r).length = 8)
    (i : Fin rs.length) : Block.HoldsList (p + i.val * 8) (f (rs.get i)) mem := by
  induction rs generalizing p with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff, hl r (List.mem_cons_self ..)] at hw
    cases i using Fin.cases with
    | zero => simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, List.get_cons_zero] using hw.1
    | succ i =>
      change Block.HoldsList (p + (i.val + 1) * 8) (f (rs.get i)) mem
      have h := ih hw.2 (fun s hs => hl s (List.mem_cons_of_mem _ hs)) i
      simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
        Nat.add_right_comm p _ 8] using h

theorem exec {m W bound : ℕ} (k : Kind) (x : Data 11) (hd : x.regs dest = base m (slot k))
    (h1 : x.regs one = 1)
    (hargs : ∀ i : Fin 6, x.regs (Fin.castLE (by decide) i) = args m i)
    (hb : ∀ i, args m i ≤ bound) (hc : 64 ≤ bound) (hfit : Fits W ((bound + 2) ^ 3))
    (haddr : Fits W (base m (slot k) + count k * 8)) :
    ∃ y, ExecWithin W (code k) x y 4321 ∧
      (∀ i < count k, Block.HoldsList (base m (slot k) + i * 8)
        ((Rubik.Flat.Ternary.MoveScanPass.fields (layouts m k i)).map Prod.snd) y.mem) ∧
      ∀ p, p < base m (slot k) ∨ base m (slot k) + count k * 8 ≤ p → y.mem p = x.mem p := by
  have hl : (records k).flatten.length = count k * 8 := by
    rw [← length_records]
    exact packed_length _ (word_length k)
  obtain ⟨y, hy, _, hw, hf, _⟩ := record_exec dest one (records k).flatten x
    (fun e he => by have := (fields_bound k e he).2.1; omega)
    (by decide) (by decide) (by decide)
    (fun e he => by have := (fields_bound k e he).2.1; change 6 + e.size ≤ 10; omega)
    (fun e he => by have := (fields_bound k e he).2.1; right; change 6 + e.size ≤ 9; omega)
    h1 hd (by simpa only [hl] using haddr) (args m) hargs
    (fun e he =>
      let h := fields_bound k e he
      Expr.safe_of_bound h.1 _ bound hb (h.2.2.trans hc)
        (hfit.of_le (Nat.pow_le_pow_right (by omega) h.2.1)))
  have hcount : count k ≤ 108 := by cases k <;> simp [count]
  have hsum := List.sum_le_length_nsmul ((records k).flatten.map fun e => e.size + 2) 5 (by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := (fields_bound k e he).2.1
    omega)
  have hcost : recordCost (records k).flatten ≤ 4321 := by
    simp only [List.length_map, hl, nsmul_eq_mul] at hsum
    exact Nat.add_le_add_right (hsum.trans
      (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right 8 hcount))) 1
  refine ⟨y, hy.mono hcost, ?_, by simpa only [hl] using hf⟩
  have hx : recordWords (records k).flatten (args m) =
      (records k).flatMap (fun r => recordWords r (args m)) := by
    simp only [recordWords, List.map_flatten, List.flatMap]
  rw [hx] at hw
  intro i hi
  have hi' : i < (records k).length := by simpa only [length_records] using hi
  have hword := packed_at (fun r => recordWords r (args m)) (records k) hw
    (fun r hr => by simpa only [recordWords, List.length_map] using word_length k r hr) ⟨i, hi'⟩
  change Block.HoldsList (base m (slot k) + i * 8)
    (recordWords ((records k)[i]'hi') (args m)) y.mem at hword
  cases k with
  | prep =>
    have hx : i < MovePlan.preparation.length := by rw [MovePlan.preparation_length]; exact hi
    simpa only [records, List.getElem_map, main_eval, layouts, MovePlan.layoutAt,
      List.getElem?_eq_getElem hx, Option.getD_some] using hword
  | mid =>
    have : i = 0 := by change i < 1 at hi; omega
    subst i
    simpa only [records, List.getElem_cons_zero, main_eval, layouts, MovePlan.layoutAt,
      List.getElem?_cons_zero, Option.getD_some] using hword
  | cross b =>
    have hx : i < Odd.FourChoiceRAM.PrefixRAM.scans.length := hi
    simpa only [records, List.getElem_map, cross_eval, layouts, Odd.FourChoiceRAM.PrefixRAM.layoutAt,
      List.getElem?_eq_getElem hx, Option.getD_some] using hword

end Rubik.Flat.FourChoice.RAMLayout.ScanGeometry
