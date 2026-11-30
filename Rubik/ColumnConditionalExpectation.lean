module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! A product estimate for events determined by a column choice and the choices
of the rows in its block. It can be minimized by fixing one choice at a time. -/

@[expose] public section

namespace Rubik.ColumnConditionalExpectation

open Finset

variable {J A : Type*} [Fintype A] [Nonempty A]

def mean (f : A → ℚ) : ℚ := (∑ a, f a) / Fintype.card A

private theorem mean_const (x : ℚ) : mean (fun _ : A => x) = x := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt Fintype.card_pos : Fintype.card A ≠ 0)
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem mean_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

omit [Nonempty A] in
private theorem mean_scale (x : ℚ) (f : A → ℚ) :
    mean (fun a => x * f a) = x * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

omit [Nonempty A] in
private theorem mean_add (f g : A → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

omit [Nonempty A] in
private theorem mean_comm (f : A → A → ℚ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

/-- The cost bound of a column event uses a product of one factor per row. -/
structure Event (J A : Type*) where
  column : J
  rows : Finset J
  factor : J → A → A → ℚ
  unset : ℚ
  scale : ℚ

namespace Event

omit [Fintype A] [Nonempty A] in
def WellFormed (e : Event J A) : Prop :=
  e.column ∉ e.rows ∧ 0 ≤ e.unset ∧ 0 ≤ e.scale ∧ ∀ r a b, 0 ≤ e.factor r a b

def AverageBound (e : Event J A) : Prop :=
  ∀ r ∈ e.rows, ∀ c, mean (e.factor r c) ≤ e.unset

omit [Fintype A] [Nonempty A] in
def rowFactor (e : Event J A) (p : J → Option A) (c : A) (r : J) : ℚ :=
  (p r).elim e.unset (e.factor r c)

omit [Fintype A] [Nonempty A] in
def product (e : Event J A) (p : J → Option A) (c : A) : ℚ :=
  ∏ r ∈ e.rows, e.rowFactor p c r

def estimate (e : Event J A) (p : J → Option A) : ℚ :=
  e.scale * (p e.column).elim (mean (e.product p)) (e.product p)

omit [Fintype A] [Nonempty A] in
theorem rowFactor_nonneg (e : Event J A) (h : e.WellFormed)
    (p : J → Option A) (c : A) (r : J) : 0 ≤ e.rowFactor p c r := by
  unfold rowFactor
  cases p r with
  | none => exact h.2.1
  | some a => exact h.2.2.2 r c a

theorem estimate_empty (e : Event J A) :
    e.estimate (fun _ => none) = e.scale * e.unset ^ e.rows.card := by
  change e.scale * mean (fun _ : A => ∏ _r ∈ e.rows, e.unset) = _
  simp [mean_const]

omit [Nonempty A] in
theorem estimate_full (e : Event J A) (p : J → A) :
    e.estimate (some ∘ p) = e.scale * ∏ r ∈ e.rows, e.factor r (p e.column) (p r) := rfl

variable [DecidableEq J]

omit [Fintype A] [Nonempty A] in
private theorem rowFactor_update_other (e : Event J A) (p : J → Option A)
    (c : A) {r j : J} (h : r ≠ j) (a : A) :
    e.rowFactor (Function.update p j (some a)) c r = e.rowFactor p c r := by
  simp [rowFactor, Function.update_of_ne h]

omit [Fintype A] [Nonempty A] in
theorem product_update (e : Event J A) (p : J → Option A) (c a : A) {j : J} (hj : j ∈ e.rows) :
    e.product (Function.update p j (some a)) c =
      (∏ r ∈ e.rows.erase j, e.rowFactor p c r) * e.factor j c a := by
  unfold product
  rw [← prod_erase_mul _ _ hj]
  simp only [rowFactor, Function.update_self]
  congr 1
  exact prod_congr rfl (fun r hr => congrArg
    (fun v : Option A => v.elim e.unset (e.factor r c))
    (Function.update_of_ne (mem_erase.mp hr).1 _ _))

omit [Fintype A] [Nonempty A] in
theorem product_update_other (e : Event J A) (p : J → Option A)
    (c a : A) {j : J} (hj : j ∉ e.rows) :
    e.product (Function.update p j (some a)) c = e.product p c := by
  apply prod_congr rfl
  intro r hr
  exact e.rowFactor_update_other p c (fun he : r = j => hj (he ▸ hr)) a

omit [Nonempty A] in
theorem estimate_update_other (e : Event J A) (p : J → Option A) (a : A)
    {j : J} (hj : j ∉ e.rows) (hc : e.column ≠ j) :
    e.estimate (Function.update p j (some a)) = e.estimate p := by
  unfold estimate
  rw [Function.update_of_ne hc]
  have he : e.product (Function.update p j (some a)) = e.product p :=
    funext (fun c => e.product_update_other p c a hj)
  rw [he]

omit [Fintype A] [Nonempty A] in
/-- Update a cached product by replacing just the factor of the chosen row. -/
theorem product_replace (e : Event J A) (p : J → Option A) (c a : A) {j : J}
    (hj : j ∈ e.rows) (h : e.rowFactor p c j ≠ 0) :
    e.product (Function.update p j (some a)) c =
      e.product p c / e.rowFactor p c j * e.factor j c a := by
  rw [e.product_update p c a hj]
  congr 1
  symm
  apply (div_eq_iff h).mpr
  exact (prod_erase_mul e.rows (fun r => e.rowFactor p c r) hj).symm

omit [Nonempty A] in
private theorem mean_product_update_le (e : Event J A) (h : e.WellFormed)
    (hb : e.AverageBound) (p : J → Option A) {j : J} (hj : j ∈ e.rows)
    (hp : p j = none) (c : A) :
    mean (fun a => e.product (Function.update p j (some a)) c) ≤ e.product p c := by
  simp_rw [e.product_update p c _ hj]
  rw [mean_scale, product, ← prod_erase_mul _ _ hj]
  simp only [rowFactor, hp, Option.elim_none]
  exact mul_le_mul_of_nonneg_left (hb j hj c)
    (prod_nonneg fun r _ => e.rowFactor_nonneg h p c r)

/-- Fixing a previously unset choice has average cost at most its old estimate. -/
theorem mean_estimate_update_le (e : Event J A) (h : e.WellFormed) (hb : e.AverageBound)
    (p : J → Option A) {j : J} (hp : p j = none) :
    mean (fun a => e.estimate (Function.update p j (some a))) ≤ e.estimate p := by
  unfold estimate
  rw [mean_scale]
  apply mul_le_mul_of_nonneg_left _ h.2.2.1
  by_cases hc : e.column = j
  · subst j
    have hprod (a : A) :
        e.product (Function.update p e.column (some a)) = e.product p :=
      funext (fun c => e.product_update_other p c a h.1)
    simp only [Function.update_self, Option.elim_some, hprod, hp, Option.elim_none, le_refl]
  · simp_rw [Function.update_of_ne hc]
    cases p e.column with
    | none =>
        simp only [Option.elim_none]
        rw [mean_comm]
        apply mean_mono
        intro c
        by_cases hr : j ∈ e.rows
        · exact e.mean_product_update_le h hb p hr hp c
        · simp_rw [e.product_update_other p _ _ hr]
          rw [mean_const]
    | some c =>
        simp only [Option.elim_some]
        by_cases hr : j ∈ e.rows
        · exact e.mean_product_update_le h hb p hr hp c
        · simp_rw [e.product_update_other p _ _ hr]
          rw [mean_const]

end Event

variable [DecidableEq J]

/-- The sum of the current estimates of all events. -/
def total (events : List (Event J A)) (p : J → Option A) : ℚ :=
  (events.map fun e => e.estimate p).sum

/-- The indices on which an event depends. -/
def Event.support (e : Event J A) : Finset J := insert e.column e.rows

def incident (events : List (Event J A)) (j : J) : List (Event J A) :=
  events.filter fun e => decide (j ∈ e.support)

omit [Nonempty A] in
theorem total_update (events : List (Event J A)) (p : J → Option A) (j : J) (a : A) :
    total events (Function.update p j (some a)) - total events p =
      total (incident events j) (Function.update p j (some a)) - total (incident events j) p := by
  induction events with
  | nil => rfl
  | cons e es ih =>
      by_cases h : j ∈ e.support
      · simp only [incident, List.filter_cons, h, decide_true, ite_true, total, List.map_cons,
          List.sum_cons] at ih ⊢
        linarith
      · have hn : j ≠ e.column ∧ j ∉ e.rows := by
          simpa [Event.support] using h
        simp only [incident, List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false,
          total, List.map_cons, List.sum_cons, e.estimate_update_other p a hn.2 hn.1.symm] at ih ⊢
        linarith

private theorem mean_total_update_le (events : List (Event J A))
    (hw : ∀ e ∈ events, e.WellFormed ∧ e.AverageBound)
    (p : J → Option A) {j : J} (hp : p j = none) :
    mean (fun a => total events (Function.update p j (some a))) ≤ total events p := by
  induction events with
  | nil =>
      change mean (fun _ : A => 0) ≤ 0
      rw [mean_const]
  | cons e es ih =>
      have he := hw e (by simp)
      simp only [total, List.map_cons, List.sum_cons, mean_add]
      exact add_le_add (e.mean_estimate_update_le he.1 he.2 p hp)
        (ih fun d hd => hw d (List.mem_cons_of_mem _ hd))

/-- Try the fixed alphabet of choices, comparing only the incident events. -/
def bestChoice (alphabet : List A) (default : A) (events : List (Event J A))
    (p : J → Option A) (j : J) : A :=
  let touched := incident events j
  (alphabet.argmin fun a => total touched (Function.update p j (some a))).getD default

omit [Nonempty A] in
private theorem bestChoice_le (alphabet : List A) (default : A) (hall : ∀ a, a ∈ alphabet)
    (events : List (Event J A)) (p : J → Option A) (j : J) (a : A) :
    total events (Function.update p j (some (bestChoice alphabet default events p j))) ≤
      total events (Function.update p j (some a)) := by
  let score (b : A) := total (incident events j) (Function.update p j (some b))
  cases h : alphabet.argmin score with
  | none =>
      have hempty := List.argmin_eq_none.mp h
      simpa [hempty] using hall a
  | some b =>
      have hbest : score b ≤ score a :=
        List.le_of_mem_argmin (hall a) (by simp [h])
      have he : bestChoice alphabet default events p j = b := by
        simp only [bestChoice]
        change (alphabet.argmin score).getD default = b
        simp [h]
      rw [he]
      have hb := total_update events p j b
      have ha := total_update events p j a
      dsimp [score] at hbest
      linarith

/-- Fix the next choice if it is unset. -/
def fix (alphabet : List A) (default : A) (events : List (Event J A))
    (p : J → Option A) (j : J) : J → Option A :=
  if (p j).isSome then p else Function.update p j (some (bestChoice alphabet default events p j))

private theorem fix_le (alphabet : List A) (default : A) (hall : ∀ a, a ∈ alphabet)
    (events : List (Event J A)) (hw : ∀ e ∈ events, e.WellFormed ∧ e.AverageBound)
    (p : J → Option A) (j : J) :
    total events (fix alphabet default events p j) ≤ total events p := by
  cases h : p j with
  | some a => simp [fix, h]
  | none =>
      simp only [fix, h, Option.isSome_none, Bool.false_eq_true, ite_false]
      have hm := mean_total_update_le events hw p h
      calc
        _ = mean (fun _ : A => total events
            (Function.update p j (some (bestChoice alphabet default events p j)))) := (mean_const _).symm
        _ ≤ mean (fun a => total events (Function.update p j (some a))) :=
          mean_mono (bestChoice_le alphabet default hall events p j)
        _ ≤ _ := hm

def assignment (alphabet : List A) (default : A) (events : List (Event J A))
    (order : List J) : J → A :=
  fun j => ((order.foldl (fix alphabet default events) (fun _ => none)) j).getD default

/-- Filling all the variables greedily preserves the initial bound. -/
theorem assignment_le (alphabet : List A) (default : A) (hall : ∀ a, a ∈ alphabet)
    (events : List (Event J A)) (hw : ∀ e ∈ events, e.WellFormed ∧ e.AverageBound)
    (order : List J) (horder : ∀ j, j ∈ order) :
    total events (some ∘ assignment alphabet default events order) ≤ total events (fun _ => none) := by
  let step := fix alphabet default events
  have hstep (p : J → Option A) (j i : J)
      (hi : i = j ∨ (p i).isSome = true) : ((step p j) i).isSome = true := by
    unfold step fix
    split
    · rcases hi with rfl | h
      · assumption
      · exact h
    · by_cases he : i = j
      · subst i
        simp
      · simp [Function.update_of_ne he, hi.resolve_left he]
  have hfold (xs : List J) (p : J → Option A) :
      total events (xs.foldl step p) ≤ total events p ∧
        ∀ i, i ∈ xs ∨ (p i).isSome = true → ((xs.foldl step p) i).isSome = true := by
    induction xs generalizing p with
    | nil => simp
    | cons j js ih =>
        refine ⟨(ih (step p j)).1.trans (fix_le alphabet default hall events hw p j), ?_⟩
        intro i hi
        apply (ih (step p j)).2 i
        rcases hi with hi | hi
        · rcases List.mem_cons.mp hi with h | h
          · exact Or.inr (hstep p j i (Or.inl h))
          · exact Or.inl h
        · exact Or.inr (hstep p j i (Or.inr hi))
  have hfinal : some ∘ assignment alphabet default events order =
      order.foldl step (fun _ => none) := by
    funext j
    have hj := (hfold order (fun _ => none)).2 j (Or.inl (horder j))
    change some (((order.foldl step (fun _ => none)) j).getD default) = _
    cases hh : (order.foldl step (fun _ => none)) j <;> simp_all
  rw [hfinal]
  exact (hfold _ _).1

/-- Total event visits when an incidence list is available for every index. -/
def visits [Fintype J] (events : List (Event J A)) : ℕ :=
  ∑ j : J, (incident events j).length

omit [Fintype A] [Nonempty A] in
theorem visits_eq [Fintype J] (events : List (Event J A))
    (h : ∀ e ∈ events, e.column ∉ e.rows) :
    visits events = (events.map fun e => e.rows.card + 1).sum := by
  induction events with
  | nil => simp [visits, incident]
  | cons e es ih =>
      have ht (j : J) : (incident (e :: es) j).length =
          (if j ∈ e.support then 1 else 0) + (incident es j).length := by
        by_cases hj : j ∈ e.support <;> simp [incident, hj, Nat.add_comm]
      have hs : ∑ j : J, (if j ∈ e.support then (1 : ℕ) else 0) = e.rows.card + 1 := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
          univ_inter, Event.support, card_insert_of_notMem (h e (by simp))]
        rfl
      simp only [visits, ht, sum_add_distrib, hs, List.map_cons, List.sum_cons]
      exact congrArg ((e.rows.card + 1) + ·) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

end Rubik.ColumnConditionalExpectation
