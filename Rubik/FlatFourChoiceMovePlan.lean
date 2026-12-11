module

public import Rubik.FlatTernaryMoveScanPass
public import Rubik.FlatFourChoiceGroupedMoves
import all Rubik.FlatFourChoiceGroupedMoves
import all Rubik.FlatTernaryGroupedMoves
import Mathlib.Tactic

/-! The finite preparation recipes and compensation word expressed as
scans. Each scan emits at most one move per physical row or column. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.MovePlan

open Finset Cslib.WordRAM GroupedRAM Rubik.Flat.Ternary.MoveScanRAM
open Rubik.Flat.Ternary.GroupedRAM (execute_rowMoves_perm execute_columns_perm)

inductive Scan where
  | rows (a : Fin 12)
  | cols (side : Bool)
  | middle
  deriving DecidableEq

def rectangle (a : Fin 12) (s : Fin 3) : List Scan :=
  let r := Scan.rows a
  match s with
  | 0 => [r, .cols true, r, .cols true]
  | 1 => [.cols true, r, .cols true, r]
  | 2 => [.cols false, r, .cols false, r]

def preparation : List Scan :=
  (List.finRange 12).flatMap fun a => (Sparse.recipe a).flatMap (rectangle a)

theorem preparation_length : preparation.length = 108 := by decide

structure Layout where
  picks : ℕ
  parity : ℕ
  zero : ℕ

def scanLayout (m : ℕ) (l : Layout) : Scan → Rubik.Flat.Ternary.MoveScanRAM.Layout
  | .rows a => ⟨m, l.picks, 1, a.val, 18 + rowTag, 36⟩
  | .cols b => ⟨m, l.zero, 0, 0, 18 + colTag b, 18⟩
  | .middle => ⟨m, l.parity, 1, 1, 18 + rowTag, 36⟩

def eligible {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (s : Scan) (i : Fin m) : Bool :=
  match s with
  | .rows a => decide (pick i = a)
  | .cols _ => true
  | .middle => Conjugated.parity (i.val / wide u)

def move {m : ℕ} : Scan → Fin m → Move (Fin m) (Fin m)
  | .cols b => fun i => .col i b
  | _ => fun i => .row i false

def scanMoves {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (s : Scan) :
    List (Move (Fin m) (Fin m)) :=
  ((List.finRange m).filter (eligible pick u s)).map (move s)

def planMoves {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (plan : List Scan) : List (Move (Fin m) (Fin m)) :=
  plan.flatMap (scanMoves pick u)

structure Memory {m : ℕ} (l : Layout) (u : ℕ) (pick : Fin m → Fin 12) (mem : ℕ → ℕ) : Prop where
  picks : ∀ i : Fin m, mem (l.picks + i.val) = (pick i).val
  parity : ∀ i : Fin m, mem (l.parity + i.val) = (Conjugated.parity (i.val / wide u)).toNat
  zero : mem l.zero = 0

private theorem map_filter {α β : Type} (xs : List α) (p : α → Bool) (f : α → β) :
    (xs.filter p).map f = xs.flatMap (fun a => if p a then [f a] else []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases he : p a <;> simp [he, ih]

theorem moves_match {m u : ℕ} (l : Layout) (pick : Fin m → Fin 12) (mem : ℕ → ℕ)
    (h : Memory l u pick mem) (s : Scan) :
    moves (scanLayout m l s) mem = (scanMoves pick u s).map encodeMove := by
  unfold moves scanMoves
  rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_map]
  have hl : (scanLayout m l s).length = m := by cases s <;> rfl
  rw [hl, map_filter]
  apply List.flatMap_congr
  intro i _
  have hword : moveAt (scanLayout m l s) i.val = encodeMove (move s i) := by
    cases s <;> simp [moveAt, scanLayout, move, encodeMove] <;> ring
  have hselect : mem (sourceAt (scanLayout m l s) i.val) = (scanLayout m l s).choice ↔
      eligible pick u s i = true := by
    cases s with
    | rows a =>
      simpa only [eligible, sourceAt, scanLayout, Nat.mul_one, h.picks, decide_eq_true_eq] using
        (Fin.ext_iff : pick i = a ↔ (pick i).val = a.val).symm
    | cols b => simp [eligible, sourceAt, scanLayout, h.zero]
    | middle =>
      simp only [eligible, sourceAt, scanLayout, Nat.mul_one, h.parity]
      cases Conjugated.parity (i.val / wide u) <;> decide
  simp only [record, hword, hselect, Function.comp_apply]


noncomputable def canonicalScan {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) :
    Scan → List (Move (Fin m) (Fin m))
  | .rows a => rowWord false (univ.filter fun i => pick i = a)
  | .cols b => colWord b univ
  | .middle => rowWord false (oddRows m u)

private theorem filter_perm {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).Perm ((univ : Finset (Fin m)).filter (fun i => p i = true)).toList := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (nodup_toList _)).mpr
  intro i
  simp

theorem execute_scanMoves {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (s : Scan)
    (q : Board (Fin m) (Fin m)) :
    execute (scanMoves pick u s) q = execute (canonicalScan pick u s) q := by
  cases s with
  | rows a =>
    have hp := filter_perm (fun i => decide (pick i = a))
    have hpair : (((List.finRange m).filter fun i => decide (pick i = a)).map fun i => (i, false)).Perm
        (((univ : Finset (Fin m)).filter fun i => pick i = a).toList.map fun i => (i, false)) := by
      simpa only [decide_eq_true_eq] using hp.map (fun i => (i, false))
    unfold scanMoves
    rw [show eligible pick u (.rows a) = (fun i => decide (pick i = a)) from rfl]
    simpa [move, canonicalScan, rowWord, rowMoves, List.map_map, Function.comp_def]
      using execute_rowMoves_perm hpair q
  | cols b =>
    have hp : (List.finRange m).Perm (univ : Finset (Fin m)).toList := by
      simpa using filter_perm (fun (_ : Fin m) => true)
    change execute (((List.finRange m).filter fun _ => true).map fun i => Move.col i b) q =
      execute (colWord b univ) q
    simpa [colWord] using execute_columns_perm hp b q
  | middle =>
    have hp := filter_perm (fun (i : Fin m) => Conjugated.parity (i.val / wide u))
    have hpair := hp.map (fun i => (i, false))
    unfold scanMoves
    rw [show eligible pick u .middle = (fun i => Conjugated.parity (i.val / wide u)) from rfl]
    simpa [move, canonicalScan, oddRows, rowWord, rowMoves, List.map_map, Function.comp_def]
      using execute_rowMoves_perm hpair q

theorem execute_planMoves {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (plan : List Scan)
    (q : Board (Fin m) (Fin m)) :
    execute (planMoves pick u plan) q = execute (plan.flatMap (canonicalScan pick u)) q := by
  induction plan generalizing q with
  | nil => rfl
  | cons s ss ih =>
    simp only [planMoves, List.flatMap_cons, execute_append, execute_scanMoves]
    exact ih _

theorem canonical_preparation {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) :
    preparation.flatMap (canonicalScan pick u) = Sparse.prepare pick := by
  simp only [preparation, Sparse.prepare, Sparse.recipeWord, List.flatMap_assoc]
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro s _
  fin_cases s <;> simp [rectangle, canonicalScan, rectangleWord]

theorem planMoves_length {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (plan : List Scan) :
    (planMoves pick u plan).length ≤ plan.length * m := by
  induction plan with
  | nil => simp [planMoves]
  | cons s ss ih =>
    have hl : (scanMoves pick u s).length ≤ m := by
      simpa [scanMoves] using List.length_filter_le (eligible pick u s) (List.finRange m)
    simp only [planMoves, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

def layoutAt (m : ℕ) (l : Layout) (plan : List Scan) (j : ℕ) : Rubik.Flat.Ternary.MoveScanRAM.Layout :=
  scanLayout m l (plan[j]?.getD .middle)

theorem words_match {m u : ℕ} (l : Layout) (pick : Fin m → Fin 12) (mem : ℕ → ℕ)
    (h : Memory l u pick mem) (plan : List Scan) :
    Rubik.Flat.Ternary.MoveScanPass.words (layoutAt m l plan) mem plan.length = (planMoves pick u plan).map encodeMove := by
  have he : plan = (List.range plan.length).map (fun i => plan[i]?.getD .middle) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [List.getElem?_eq_getElem hi]
  have hp : (List.range plan.length).map (fun i => plan[i]?.getD .middle) = plan := he.symm
  unfold Rubik.Flat.Ternary.MoveScanPass.words planMoves
  rw [List.map_flatMap]
  have hh : plan.flatMap (fun s => (scanMoves pick u s).map encodeMove) =
      (List.range plan.length).flatMap
        (fun i => (scanMoves pick u (plan[i]?.getD .middle)).map encodeMove) := by
    simpa only [List.flatMap_map, Function.comp_def] using
      congrArg (fun ps => ps.flatMap (fun s => (scanMoves pick u s).map encodeMove)) hp.symm
  rw [hh]
  apply List.flatMap_congr
  intro i _
  exact moves_match l pick mem h _

end Rubik.Flat.FourChoice.MovePlan
