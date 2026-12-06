module

public import Rubik.FlatSparseRouting
import Mathlib.Tactic

/-! A three-choice column pass, followed by two binary passes. -/

@[expose] public section

namespace Rubik.Flat.Ternary

open Finset RectangleStage
open Sparse (Word localAction toggle)
open Conjugated (parity)

def wide (u : ℕ) : ℕ := 1565 * u
def dense (u : ℕ) : ℕ := 1000 * u

def action (a : Fin 3) (q : Orbit) : Orbit :=
  match a with
  | 0 => col false q
  | 1 => row false (col false (row false q))
  | 2 => row true (col false (row true q))

def localFirst (p : Bool) (a : Fin 3) (q : Orbit) : Orbit :=
  toggle false p (action a (toggle false p q))

def run (p r : Bool) (a : Fin 3) (tail : Fin 4) (q : Orbit) : Orbit :=
  let state := localAction false r (tail.val.testBit 0) (localFirst p a q)
  localAction true r (tail.val.testBit 1) (if p then row false state else state)

def tailFor (p r : Bool) (a : Fin 3) (q : Orbit) : Option (Fin 4) :=
  (List.finRange 4).find? fun b => run p r a b q == solved

/-- The eleven samples give mass five to the choice required on the
orbit with a unique first choice, and mass three to each other choice. -/
def symbol (p r : Bool) (a : Fin 11) : Fin 3 :=
  let s : Fin 3 := if a.val < 3 then 0 else if a.val < 8 then 1 else 2
  if p && !r then (Equiv.swap (0 : Fin 3) 1) s else s

def allowed (p r : Bool) (q : Orbit) : Finset (Fin 11) :=
  univ.filter fun a => (tailFor p r (symbol p r a) q).isSome

attribute [local instance] Fintype.decidableForallFintype

theorem tailFor_solves : ∀ (p r : Bool) (a : Fin 11) (q : Orbit), a ∈ allowed p r q →
    run p r (symbol p r a) ((tailFor p r (symbol p r a) q).getD 0) q = solved := by decide

theorem allowed_sizes : ∀ (p r : Bool) (q : Orbit), valid q = true →
    (allowed p r q).card ∈ ({5, 6, 8, 11} : Finset ℕ) := by decide

theorem sample_valid : ∀ (a : Fin 12) (q : Orbit), valid q = true →
    valid (Sparse.sample a q) = true := by decide

theorem size_rates : ∀ (p r : Bool) (q : Orbit), valid q = true →
    ((univ : Finset (Fin 12)).filter (fun a =>
      (allowed p r (Sparse.sample a q)).card = 5)).card = 2 ∧
    ((univ : Finset (Fin 12)).filter (fun a =>
      (allowed p r (Sparse.sample a q)).card = 6)).card = 4 ∧
    ((univ : Finset (Fin 12)).filter (fun a =>
      (allowed p r (Sparse.sample a q)).card = 8)).card = 4 := by decide

abbrev Pattern {m : ℕ} (rows : Finset (Fin m)) := rows → Fin 3

def columnPattern {m : ℕ} (hit : Fin m → Fin m → Fin 3)
    (rows : Finset (Fin m)) (j : Fin m) : Pattern rows := fun i => hit i j

def rowsOf {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows) (a : Fin 3) : Finset (Fin m) :=
  (rows.attach.filter fun i => pat i = a).image Subtype.val

theorem mem_rowsOf {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows) (a : Fin 3)
    (i : Fin m) : i ∈ rowsOf pat a ↔ ∃ hi : i ∈ rows, pat ⟨i, hi⟩ = a := by
  simp only [rowsOf, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, h, hpat, he⟩ => he ▸ ⟨h, hpat⟩, fun ⟨h, hp⟩ => ⟨_, h, hp, rfl⟩⟩

def colsOf {m : ℕ} (hit : Fin m → Fin m → Fin 3) {rows : Finset (Fin m)}
    (pat : Pattern rows) : Finset (Fin m) :=
  univ.filter fun j => columnPattern hit rows j = pat

noncomputable def groupWord {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows)
    (cols : Finset (Fin m)) : Word m :=
  rowWord false (rowsOf pat 1) ++ Conjugated.groupWord true false (rowsOf pat 2) cols ++
    rowWord false (rowsOf pat 1)

private theorem execute_groupWord {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows)
    (cols : Finset (Fin m)) (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (groupWord pat cols) q i j =
      if j ∈ cols then action (if hi : i ∈ rows then pat ⟨i, hi⟩ else 0) (q i j) else q i j := by
  by_cases hj : j ∈ cols
  · by_cases hi : i ∈ rows
    · generalize ha : pat ⟨i, hi⟩ = a
      fin_cases a <;>
        simp [groupWord, Conjugated.execute_groupWord, Conjugated.action, mem_rowsOf, hj, hi, ha, action]
    · simp [groupWord, Conjugated.execute_groupWord, Conjugated.action, mem_rowsOf, hi, hj, action]
  · by_cases hi : i ∈ rowsOf pat 1 <;> simp [groupWord, Conjugated.execute_groupWord, hj, hi]

noncomputable def presentPass {m : ℕ} (hit : Fin m → Fin m → Fin 3)
    (rows : Finset (Fin m)) : Word m :=
  (univ.image (columnPattern hit rows)).toList.flatMap fun pat => groupWord pat (colsOf hit pat)

theorem execute_presentPass {m : ℕ} (hit : Fin m → Fin m → Fin 3)
    (rows : Finset (Fin m)) (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (presentPass hit rows) q i j =
      action (if i ∈ rows then hit i j else 0) (q i j) := by
  let keys := (univ.image (columnPattern hit rows)).toList
  let test (pat : Pattern rows) := decide (j ∈ colsOf hit pat)
  have hh : keys.any test = true := List.any_eq_true.mpr
    ⟨columnPattern hit rows j, mem_toList.mpr (mem_image_of_mem _ (mem_univ _)), by simp [test, colsOf]⟩
  have he := execute_unique (grid := grid) keys (fun pat => groupWord pat (colsOf hit pat))
    test (action (if i ∈ rows then hit i j else 0)) i j
    (by
      intro pat _ state
      change execute _ state i j = _
      rw [execute_groupWord]
      by_cases h : j ∈ colsOf hit pat
      · have hp := (mem_filter.mp h).2
        subst pat
        by_cases hi : i ∈ rows <;> simp [grid, test, h, hi, columnPattern]
      · simp [grid, test, h])
    (nodup_toList _) (fun a _ b _ ha hb =>
      ((mem_filter.mp (of_decide_eq_true ha)).2).symm.trans ((mem_filter.mp (of_decide_eq_true hb)).2)) q
  simpa only [presentPass, grid, id_eq, keys, hh, ite_true] using he

noncomputable def passPrefix {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w n : ℕ) : Word m :=
  (List.range n).flatMap fun t => presentPass hit (stripRows m w t)

theorem passPrefix_succ {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w n : ℕ) :
    passPrefix hit w (n + 1) = passPrefix hit w n ++ presentPass hit (stripRows m w n) := by
  simp [passPrefix, List.range_succ]

private theorem passPrefix_effect {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w n : ℕ)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (passPrefix hit w n) q i j =
      toggle false (parity n) (if i.val / w < n then
        col false (localFirst (parity (i.val / w)) (hit i j) (q i j)) else q i j) := by
  induction n with
  | zero => simp [passPrefix, execute, toggle, Conjugated.parity]
  | succ n ih =>
    rw [passPrefix_succ, execute_append, execute_presentPass, ih, Conjugated.parity_succ]
    by_cases h : i.val / w = n
    · simp only [stripRows, mem_filter, mem_univ, true_and, h, lt_self_iff_false,
        ite_false, ite_true, Nat.lt_succ_self, localFirst]
      cases parity n <;> simp [toggle]
    · have hn : i.val / w < n + 1 ↔ i.val / w < n := by omega
      simp only [stripRows, mem_filter, mem_univ, true_and, h, hn, ite_false]
      cases parity n <;> simp [toggle, action]

noncomputable def phase {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w : ℕ) : Word m :=
  passPrefix hit w (Sparse.oddStripCount m w)

theorem execute_phase {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w : ℕ)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (phase hit w) q i j = localFirst (parity (i.val / w)) (hit i j) (q i j) := by
  have hi := (Nat.div_le_div_right i.isLt.le : i.val / w ≤ m / w).trans_lt
    (Sparse.oddStripCount_bounds m w).1
  simp [phase, passPrefix_effect, hi, toggle]

def oddRows (m u : ℕ) : Finset (Fin m) :=
  univ.filter fun i => parity (i.val / wide u) = true

end Rubik.Flat.Ternary
