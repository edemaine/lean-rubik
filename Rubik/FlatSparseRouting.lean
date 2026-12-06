module

public import Rubik.FlatConjugated
import Mathlib.Tactic

/-! Two sparse passes use the same strip partition. A third pass uses a
separate partition. Each pass uses a column turn per strip, with an optional
row conjugation on the selected pairs. -/

@[expose] public section

namespace Rubik.Flat.Sparse

open Finset RectangleStage
open Conjugated (action parity parity_succ)

abbrev Word (m : ℕ) := List (Move (Fin m) (Fin m))

/-- An odd number of strips, including any empty strips used as padding. -/
def oddStripCount (m w : ℕ) : ℕ := 2 * ((m / w + 1) / 2) + 1

theorem oddStripCount_bounds (m w : ℕ) :
    m / w < oddStripCount m w ∧ oddStripCount m w ≤ m / w + 2 := by
  unfold oddStripCount
  omega

@[simp] theorem parity_oddStripCount (m w : ℕ) : parity (oddStripCount m w) = true := by
  unfold parity oddStripCount
  apply decide_eq_true
  omega

def toggle (b p : Bool) (q : Orbit) : Orbit := if p then col b q else q

def localAction (b p on : Bool) (q : Orbit) : Orbit :=
  toggle b p (action false b on (toggle b p q))

def routeBit (s : Fin 3) (r : Fin 6) : Bool :=
  match s with
  | 0 => r.val % 3 == 1
  | 1 => r.val % 3 == 2
  | 2 => decide (3 ≤ r.val)

def localRoute (p r : Bool) (k : Fin 6) (q : Orbit) : Orbit :=
  localAction true r (routeBit 2 k)
    (localAction false p (routeBit 1 k) (localAction false p (routeBit 0 k) q))

def label (p r : Bool) (q : Orbit) : Fin 6 :=
  ((List.finRange 6).find? fun k => localRoute p r k q == solved).getD 0

attribute [local instance] Fintype.decidableForallFintype

theorem localRoute_label : ∀ (p r : Bool) (q : Orbit), valid q = true →
    localRoute p r (label p r q) q = solved := by decide

/-- Only emit the row patterns that occur in the columns. -/
noncomputable def presentPass {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) : Word m :=
  Conjugated.passUsing false b hit rows univ (univ.image (pattern hit rows)).toList

theorem execute_presentPass {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (presentPass b hit rows) q i j =
      action false b (decide (i ∈ rows) && hit i j) (q i j) := by
  simpa only [presentPass, mem_univ, ite_true] using
    Conjugated.execute_passUsing_of_covers false b hit rows univ _ (nodup_toList _)
      (fun j hj => mem_toList.mpr (mem_image_of_mem _ hj)) q i j

noncomputable def passPrefix {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w n : ℕ) : Word m :=
  (List.range n).flatMap fun t => presentPass b hit (stripRows m w t)

theorem passPrefix_succ {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w n : ℕ) :
    passPrefix b hit w (n + 1) = passPrefix b hit w n ++ presentPass b hit (stripRows m w n) := by
  simp [passPrefix, List.range_succ]

private theorem passPrefix_effect {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w n : ℕ)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (passPrefix b hit w n) q i j =
      toggle b (parity n) (if i.val / w < n then
        col b (localAction b (parity (i.val / w)) (hit i j) (q i j)) else q i j) := by
  induction n with
  | zero => simp [passPrefix, execute, toggle, parity]
  | succ n ih =>
    rw [passPrefix_succ, execute_append, execute_presentPass, ih, parity_succ]
    by_cases h : i.val / w = n
    · simp only [stripRows, mem_filter, mem_univ, true_and, h, decide_true, Bool.true_and,
        lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true, localAction]
      cases parity n <;> simp [toggle, Conjugated.action]
    · have hn : i.val / w < n + 1 ↔ i.val / w < n := by omega
      simp only [stripRows, mem_filter, mem_univ, true_and, h, decide_false, Bool.false_and,
        hn]
      cases parity n <;> simp [toggle, Conjugated.action]

noncomputable def phase {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w : ℕ) : Word m :=
  passPrefix b hit w (oddStripCount m w)

theorem execute_phase {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w : ℕ)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (phase b hit w) q i j =
      localAction b (parity (i.val / w)) (hit i j) (q i j) := by
  have hi := (Nat.div_le_div_right i.isLt.le : i.val / w ≤ m / w).trans_lt
    (oddStripCount_bounds m w).1
  simp [phase, passPrefix_effect, hi, toggle]

def hit {m : ℕ} (q : Board (Fin m) (Fin m)) (w d : ℕ) (s : Fin 3) (i j : Fin m) : Bool :=
  routeBit s (label (parity (i.val / w)) (parity (i.val / d)) (q i j))

noncomputable def route {m : ℕ} (q : Board (Fin m) (Fin m)) (w d : ℕ) : Word m :=
  phase false (hit q w d 0) w ++ phase false (hit q w d 1) w ++ phase true (hit q w d 2) d

theorem execute_route {m : ℕ} (q : Board (Fin m) (Fin m)) (w d : ℕ)
    (h : ∀ i j, valid (q i j) = true) : execute (route q w d) q = fun _ _ => solved := by
  funext i j
  simp only [route, execute_append, execute_phase]
  exact localRoute_label _ _ _ (h i j)

/-- A constant family of row preparations acts transitively on the six local states. -/
def recipe : Fin 12 → List (Fin 3)
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2, 2]
  | 4 => [2, 1]
  | 5 => [1, 2]
  | 6 => [1, 1]
  | 7 => [2, 2, 1]
  | 8 => [2, 1, 2]
  | 9 => [2, 1, 1]
  | 10 => [2, 2, 1, 2]
  | 11 => [2, 2, 1, 1]

def sample (a : Fin 12) (q : Orbit) : Orbit := (recipe a).foldl (fun q s => stage s q) q

theorem recipe_length : ∀ a, (recipe a).length ≤ 4 := by decide

theorem sparse_rate : ∀ (p r : Bool) (s : Fin 2) (q : Orbit), valid q = true →
    ((univ : Finset (Fin 12)).filter (fun a =>
      routeBit (s.castSucc) (label p r (sample a q)))).card = 4 := by
  decide

noncomputable def recipeWord {m : ℕ} (steps : List (Fin 3)) (rows : Finset (Fin m)) : Word m :=
  steps.flatMap fun s => rectangleWord s rows univ

theorem execute_recipeWord {m : ℕ} (steps : List (Fin 3)) (rows : Finset (Fin m))
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (recipeWord steps rows) q i j =
      if i ∈ rows then steps.foldl (fun q s => stage s q) (q i j) else q i j := by
  induction steps generalizing q with
  | nil => simp [recipeWord, execute]
  | cons s steps ih =>
    rw [show recipeWord (s :: steps) rows = rectangleWord s rows univ ++ recipeWord steps rows from rfl,
      execute_append, ih, execute_rectangleWord]
    by_cases hi : i ∈ rows <;> simp [hi]

noncomputable def prepare {m : ℕ} (pick : Fin m → Fin 12) : Word m :=
  (List.finRange 12).flatMap fun a => recipeWord (recipe a) (univ.filter fun i => pick i = a)

theorem execute_prepare {m : ℕ} (pick : Fin m → Fin 12)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (prepare pick) q i j = sample (pick i) (q i j) := by
  have he := execute_unique (grid := grid) (List.finRange 12)
    (fun a => recipeWord (recipe a) (univ.filter fun i => pick i = a))
    (fun a => decide (pick i = a)) (sample (pick i)) i j
    (by
      intro a _ state

      by_cases h : pick i = a
      · subst a
        simp [grid, execute_recipeWord, sample]
      · simp [grid, execute_recipeWord, h])
    (List.nodup_finRange _) (by
      intro a _ b _ ha hb
      exact (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)) q
  have hh : (List.finRange 12).any (fun a => decide (pick i = a)) = true :=
    List.any_eq_true.mpr ⟨pick i, List.mem_finRange _, by simp⟩
  simpa only [prepare, grid, hh, ite_true, id_eq] using he

theorem prepare_length {m : ℕ} (pick : Fin m → Fin 12) : (prepare pick).length ≤ 192 * m := by
  have hr (steps : List (Fin 3)) (rows : Finset (Fin m)) :
      (recipeWord steps rows).length = steps.length * (2 * rows.card + 2 * m) := by
    simp [recipeWord, List.length_flatMap, rectangleWord_length, List.map_const']
  have h := List.sum_le_length_nsmul ((List.finRange 12).map fun a =>
    (recipeWord (recipe a) (univ.filter fun i => pick i = a)).length) (16 * m) (by
      intro k hk
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
      rw [hr]
      have hc : (univ.filter fun i => pick i = a).card ≤ m := by
        simpa using card_filter_le (univ : Finset (Fin m)) (fun i => pick i = a)
      calc
        _ ≤ 4 * (2 * m + 2 * m) := by gcongr; exact recipe_length a
        _ = _ := by ring)
  simpa [prepare, List.length_flatMap, nsmul_eq_mul, ← Nat.mul_assoc] using h

end Rubik.Flat.Sparse
