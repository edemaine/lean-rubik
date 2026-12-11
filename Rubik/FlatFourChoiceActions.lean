module

public import Rubik.FlatSparseRouting
import Mathlib.Tactic

/-! A four-choice column pass, followed by two binary passes. -/

@[expose] public section

namespace Rubik.Flat.FourChoice

open Finset RectangleStage
open Sparse (Word localAction toggle)
open Conjugated (parity)

def wide (u : ℕ) : ℕ := 159871 * u
def dense (u : ℕ) : ℕ := 100000 * u

/-- Conjugate by either row, both rows, or neither row. -/
def action (a : Fin 4) (q : Orbit) : Orbit :=
  let low (x : Orbit) := if a.val.testBit 0 then row false x else x
  let high (x : Orbit) := if a.val.testBit 1 then row true x else x
  low (high (col false (high (low q))))

def localFirst (p : Bool) (a : Fin 4) (q : Orbit) : Orbit :=
  toggle false p (action a (toggle false p q))

def run (p r : Bool) (a : Fin 4) (tail : Fin 4) (q : Orbit) : Orbit :=
  let state := localAction false r (tail.val.testBit 0) (localFirst p a q)
  localAction true r (tail.val.testBit 1) (if p then row false state else state)

def tailFor (p r : Bool) (a : Fin 4) (q : Orbit) : Option (Fin 4) :=
  (List.finRange 4).find? fun b => run p r a b q == solved

/-- Give weight seven to the unique viable choice on one orbit and weight
three to each of the other choices. -/
def symbol (p r : Bool) (a : Fin 16) : Fin 4 :=
  let s : Fin 4 := if a.val < 3 then 0 else if a.val < 10 then 1 else if a.val < 13 then 2 else 3
  if p && !r then (Equiv.swap (0 : Fin 4) 1) s else s

def allowed (p r : Bool) (q : Orbit) : Finset (Fin 16) :=
  univ.filter fun a => (tailFor p r (symbol p r a) q).isSome

attribute [local instance] Fintype.decidableForallFintype

theorem tailFor_solves : ∀ (p r : Bool) (a : Fin 16) (q : Orbit), a ∈ allowed p r q →
    run p r (symbol p r a) ((tailFor p r (symbol p r a) q).getD 0) q = solved := by
  intro p r a q ha
  have h : (tailFor p r (symbol p r a) q).isSome = true := (mem_filter.mp ha).2
  cases ht : tailFor p r (symbol p r a) q with
  | none => simp [ht] at h
  | some t =>
    have ht' : (List.finRange 4).find? (fun b => run p r (symbol p r a) b q == solved) =
        some t := ht
    have hb : (run p r (symbol p r a) t q == solved) = true :=
      List.find?_some (p := fun b => run p r (symbol p r a) b q == solved) ht'
    simpa only [ht, Option.getD_some] using beq_iff_eq.mp hb

/-- The states of mass seven and nine. The other valid states have mass thirteen. -/
private def matchMass (p r : Bool) (q : Orbit) : ℕ :=
  let (one, small, small') : Orbit × Orbit × Orbit :=
    match p, r with
    | false, false => ((true, true, false, false), (false, false, true, true), (true, false, true, false))
    | false, true => ((false, false, true, true), (false, true, false, true), (true, true, false, false))
    | true, false => ((false, true, false, true), (true, false, true, false), (true, true, true, true))
    | true, true => ((false, false, true, true), (true, true, false, false), (true, true, true, true))
  if !valid q then 0 else if q = one then 7 else if q = small ∨ q = small' then 9 else 13

private theorem allowed_card : ∀ (p r : Bool) (q : Orbit),
    (allowed p r q).card = matchMass p r q := by decide +kernel

theorem allowed_sizes : ∀ (p r : Bool) (q : Orbit), valid q = true →
    (allowed p r q).card ∈ ({7, 9, 13} : Finset ℕ) := by
  simp_rw [allowed_card]
  decide +kernel

/-- The second counter includes both request masses that cost more than
the baseline. The third counter tracks requests of mass thirteen. -/
def counted (k : Fin 3) (mass : ℕ) : Prop :=
  if k = 0 then mass = 7 else if k = 1 then mass ≤ 9 else mass = 13

instance (k : Fin 3) (mass : ℕ) : Decidable (counted k mass) := by
  unfold counted
  infer_instance

def rateFactor (k : Fin 3) : ℕ := 1 + 2 * min k.val 1

theorem counted_rates : ∀ (p r : Bool) (q : Orbit), valid q = true → ∀ k : Fin 3,
    ((univ : Finset (Fin 12)).filter (fun a =>
      counted k (allowed p r (Sparse.sample a q)).card)).card = 2 * rateFactor k := by
  simp_rw [allowed_card]
  decide +kernel

abbrev Pattern {m : ℕ} (rows : Finset (Fin m)) := rows → Fin 4

def columnPattern {m : ℕ} (hit : Fin m → Fin m → Fin 4)
    (rows : Finset (Fin m)) (j : Fin m) : Pattern rows := fun i => hit i j

def rowsUsing {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows) (k : Nat) : Finset (Fin m) :=
  (rows.attach.filter fun i => (pat i).val.testBit k).image Subtype.val

theorem mem_rowsUsing {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows) (k : Nat)
    (i : Fin m) : i ∈ rowsUsing pat k ↔ ∃ hi : i ∈ rows, (pat ⟨i, hi⟩).val.testBit k = true := by
  simp only [rowsUsing, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, h, hp, he⟩ => he ▸ ⟨h, hp⟩, fun ⟨h, hp⟩ => ⟨_, h, hp, rfl⟩⟩

def colsOf {m : ℕ} (hit : Fin m → Fin m → Fin 4) {rows : Finset (Fin m)}
    (pat : Pattern rows) : Finset (Fin m) :=
  univ.filter fun j => columnPattern hit rows j = pat

noncomputable def groupWord {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows)
    (cols : Finset (Fin m)) : Word m :=
  rowWord false (rowsUsing pat 0) ++ Conjugated.groupWord true false (rowsUsing pat 1) cols ++
    rowWord false (rowsUsing pat 0)

private theorem execute_groupWord {m : ℕ} {rows : Finset (Fin m)} (pat : Pattern rows)
    (cols : Finset (Fin m)) (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (groupWord pat cols) q i j =
      if j ∈ cols then action (if hi : i ∈ rows then pat ⟨i, hi⟩ else 0) (q i j) else q i j := by
  by_cases hj : j ∈ cols
  · by_cases hi : i ∈ rows
    · have hm (k : ℕ) : i ∈ rowsUsing pat k ↔ (pat ⟨i, hi⟩).val.testBit k = true := by
        rw [mem_rowsUsing]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
      simp only [groupWord, execute_append, execute_rowWord, Conjugated.execute_groupWord,
        hm, hj, dite_eq_left hi, ite_true]
      cases h₀ : (pat ⟨i, hi⟩).val.testBit 0 <;> cases h₁ : (pat ⟨i, hi⟩).val.testBit 1 <;>
        simp [action, Conjugated.action, h₀, h₁]
    · simp [groupWord, Conjugated.execute_groupWord, Conjugated.action, mem_rowsUsing, hj, hi, action]
  · by_cases hi : i ∈ rowsUsing pat 0 <;> simp [groupWord, Conjugated.execute_groupWord, hj, hi]

noncomputable def presentPass {m : ℕ} (hit : Fin m → Fin m → Fin 4)
    (rows : Finset (Fin m)) : Word m :=
  (univ.image (columnPattern hit rows)).toList.flatMap fun pat => groupWord pat (colsOf hit pat)

theorem execute_presentPass {m : ℕ} (hit : Fin m → Fin m → Fin 4)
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

noncomputable def passPrefix {m : ℕ} (hit : Fin m → Fin m → Fin 4) (w n : ℕ) : Word m :=
  (List.range n).flatMap fun t => presentPass hit (stripRows m w t)

theorem passPrefix_succ {m : ℕ} (hit : Fin m → Fin m → Fin 4) (w n : ℕ) :
    passPrefix hit w (n + 1) = passPrefix hit w n ++ presentPass hit (stripRows m w n) := by
  simp [passPrefix, List.range_succ]

private theorem passPrefix_effect {m : ℕ} (hit : Fin m → Fin m → Fin 4) (w n : ℕ)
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

noncomputable def phase {m : ℕ} (hit : Fin m → Fin m → Fin 4) (w : ℕ) : Word m :=
  passPrefix hit w (Sparse.oddStripCount m w)

theorem execute_phase {m : ℕ} (hit : Fin m → Fin m → Fin 4) (w : ℕ)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (phase hit w) q i j = localFirst (parity (i.val / w)) (hit i j) (q i j) := by
  have hi := (Nat.div_le_div_right i.isLt.le : i.val / w ≤ m / w).trans_lt
    (Sparse.oddStripCount_bounds m w).1
  simp [phase, passPrefix_effect, hi, toggle]

def oddRows (m u : ℕ) : Finset (Fin m) :=
  univ.filter fun i => parity (i.val / wide u) = true

end Rubik.Flat.FourChoice
