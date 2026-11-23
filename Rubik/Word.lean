module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-! Move words and cancellation of repeated setup turns (Lemma 4). -/

@[expose] public section

namespace Rubik

/-- Evaluation is in execution order: the first letter acts first. -/
def eval {M G : Type*} [Monoid G] (move : M → G) (word : List M) : G :=
  (word.reverse.map move).prod

@[simp] theorem eval_nil {M G : Type*} [Monoid G] (move : M → G) :
    eval move [] = 1 := rfl

@[simp] theorem eval_append {M G : Type*} [Monoid G] (move : M → G) (u v : List M) :
    eval move (u ++ v) = eval move v * eval move u := by
  simp [eval]

@[simp] theorem eval_singleton {M G : Type*} [Monoid G] (move : M → G) (m : M) :
    eval move [m] = move m := by simp [eval]

theorem eval_cons {M G : Type*} [Monoid G] (move : M → G) (m : M) (word : List M) :
    eval move (m :: word) = eval move word * move m := by
  change eval move ([m] ++ word) = _
  rw [eval_append, eval_singleton]

/-- The inverse word reverses the turns and inverts each turn. -/
def undo {M : Type*} (inv : M → M) (word : List M) : List M :=
  word.reverse.map inv

@[simp] theorem undo_length {M : Type*} (inv : M → M) (word : List M) :
    (undo inv word).length = word.length := by simp [undo]

theorem eval_undo {M G : Type*} [Group G] (move : M → G) (inv : M → M)
    (hinv : ∀ m, move (inv m) = (move m)⁻¹) (word : List M) :
    eval move (undo inv word) = (eval move word)⁻¹ := by
  induction word with
  | nil => simp [undo]
  | cons m word ih =>
      have h : undo inv (m :: word) = undo inv word ++ [inv m] := by simp [undo]
      rw [h, eval_append, eval_singleton, hinv, ih, eval_cons, mul_inv_rev]

/-- The commutator word in the paper's execution order. -/
def commutator {M : Type*} (inv : M → M) (a b : List M) : List M :=
  a ++ b ++ undo inv a ++ undo inv b

/-- The conjugation can be performed once around the concatenation of all bodies. -/
theorem eval_batch_setup {M G : Type*} [Group G] (move : M → G) (inv : M → M)
    (hinv : ∀ m, move (inv m) = (move m)⁻¹) (setup : List M) (bodies : List (List M)) :
    eval move (setup ++ bodies.flatten ++ undo inv setup) =
      eval move ((bodies.map (fun b => setup ++ b ++ undo inv setup)).flatten) := by
  induction bodies with
  | nil => simp [eval_undo _ _ hinv]
  | cons body bodies ih =>
      simp only [List.flatten_cons, List.map_cons, eval_append, eval_undo _ _ hinv] at *
      rw [← ih]
      group

theorem batch_setup_length {M : Type*} (inv : M → M) (setup : List M)
    (bodies : List (List M)) :
    (setup ++ bodies.flatten ++ undo inv setup).length =
      (bodies.map List.length).sum + 2 * setup.length := by
  simp [List.length_flatten]
  omega

/-- A trajectory is the list of positions visited, including the starting position. -/
def trajectory {M P : Type*} (move : M → Equiv.Perm P) (word : List M) (p : P) : List P :=
  List.scanl (fun pos m => move m pos) p word

/-- If all the letters in a word fix a starting position, so does the whole word. -/
theorem eval_fix {M P : Type*} (move : M → Equiv.Perm P) (word : List M) (p : P)
    (h : ∀ m ∈ word, move m p = p) : eval move word p = p := by
  induction word with
  | nil => rfl
  | cons m word ih =>
      rw [show m :: word = [m] ++ word from rfl, eval_append, eval_singleton]
      change eval move word (move m p) = p
      rw [h m (by simp)]
      exact ih (fun a ha => h a (by simp [ha]))

/-- Commutator locality for arbitrary permutations. If the first block fixes the
starting position and also the position reached by the second block, the
commutator fixes the starting position. -/
theorem commutator_fix_left {P : Type*} (a b : Equiv.Perm P) (p : P)
    (h₀ : a p = p) (h₁ : a (b p) = b p) : (b⁻¹ * a⁻¹ * b * a) p = p := by
  change b.symm (a.symm (b (a p))) = p
  have hs : a.symm (b p) = b p := (a.symm_apply_eq).2 h₁.symm
  rw [h₀, hs, b.symm_apply_apply]

/-- The corresponding locality statement when the second block fixes the positions
before and after the first block. -/
theorem commutator_fix_right {P : Type*} (a b : Equiv.Perm P) (p : P)
    (h₀ : b p = p) (h₁ : b (a p) = a p) : (b⁻¹ * a⁻¹ * b * a) p = p := by
  change b.symm (a.symm (b (a p))) = p
  rw [h₁, a.symm_apply_apply]
  exact (b.symm_apply_eq).2 h₀.symm


/-- A nontrivial commutator trajectory encounters a moved position of each
block. The relevant positions are the start and the ends of the first two
blocks, before the inverse blocks undo the turns. -/
theorem commutator_touches {M P : Type*} (move : M → Equiv.Perm P) (inv : M → M)
    (hinv : ∀ m, move (inv m) = (move m)⁻¹) (a b : List M) (p : P)
    (h : eval move (commutator inv a b) p ≠ p) :
    (∃ m ∈ a, move m p ≠ p ∨
      move m (eval move b (eval move a p)) ≠ eval move b (eval move a p)) ∧
    (∃ m ∈ b, move m p ≠ p ∨ move m (eval move a p) ≠ eval move a p) := by
  classical
  simp only [commutator, eval_append, eval_undo _ _ hinv] at h
  constructor
  · by_contra! ha
    have hea := eval_fix move a p (fun m hm => (ha m hm).1)
    have heba := eval_fix move a (eval move b p) (fun m hm => by simpa [hea] using (ha m hm).2)
    exact h (by simpa only [mul_assoc] using commutator_fix_left (eval move a) (eval move b) p hea heba)
  · by_contra! hb
    have heb := eval_fix move b p (fun m hm => (hb m hm).1)
    have heab := eval_fix move b (eval move a p) (fun m hm => (hb m hm).2)
    exact h (by simpa only [mul_assoc] using commutator_fix_right (eval move a) (eval move b) p heb heab)

end Rubik
