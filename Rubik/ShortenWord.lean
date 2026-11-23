module

public import Rubik.ShortWords
import Mathlib.Tactic

/-! Compute a short representative by deleting repeated prefix products. -/

@[expose] public section

namespace Rubik

variable {M G : Type*} [Monoid G] [DecidableEq G]

def prefixCollision (move : M → G) (w : List M) :
    Option (Fin (w.length + 1) × Fin (w.length + 1)) :=
  let indices := List.finRange (w.length + 1)
  (indices.flatMap fun i => indices.map (fun j => (i, j))).find? fun (i, j) =>
    decide (i < j ∧ eval move (w.take i.val) = eval move (w.take j.val))

def shortenWord (move : M → G) (w : List M) : List M :=
  match prefixCollision move w with
  | none => w
  | some (a, b) =>
    let shorter := w.take a.val ++ w.drop b.val
    if _hlen : shorter.length < w.length then shortenWord move shorter else w
termination_by w.length
decreasing_by exact _hlen

private theorem prefixCollision_sound (move : M → G) {w : List M}
    {a b : Fin (w.length + 1)} (h : prefixCollision move w = some (a, b)) :
    a < b ∧ eval move (w.take a.val) = eval move (w.take b.val) := by
  unfold prefixCollision at h
  have hh := List.find?_some h
  exact of_decide_eq_true hh

private theorem prefixCollision_complete (move : M → G) {w : List M}
    (h : prefixCollision move w = none) :
    Function.Injective (fun i : Fin (w.length + 1) => eval move (w.take i.val)) := by
  have hnot (a b : Fin (w.length + 1)) (hab : a < b)
      (heq : eval move (w.take a.val) = eval move (w.take b.val)) : False := by
    unfold prefixCollision at h
    exact (List.find?_eq_none.mp h (a, b) (by
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩))
      (decide_eq_true ⟨hab, heq⟩)
  intro a b heq
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (hnot a b hlt heq).elim
  · exact he
  · exact (hnot b a hgt heq.symm).elim

/-- The computed word has the same action and fewer letters than the finite
monoid's cardinality. It introduces no new moves. -/
theorem shortenWord_spec [Fintype G] (move : M → G) (w : List M) :
    eval move (shortenWord move w) = eval move w ∧
      (shortenWord move w).length < Fintype.card G ∧
      ∀ a ∈ shortenWord move w, a ∈ w := by
  let n := w.length
  have hn : w.length ≤ n := le_rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases he : prefixCollision move w with
    | none =>
      rw [shortenWord, he]
      change eval move w = eval move w ∧ w.length < Fintype.card G ∧ ∀ a ∈ w, a ∈ w
      have hc := Fintype.card_le_of_injective _ (prefixCollision_complete move he)
      rw [Fintype.card_fin] at hc
      exact ⟨rfl, by omega, fun _ ha => ha⟩
    | some p =>
      rcases p with ⟨a, b⟩
      obtain ⟨hab, hprefix⟩ := prefixCollision_sound move he
      let shorter := w.take a.val ++ w.drop b.val
      have hlen : shorter.length < w.length := by
        have ha := a.isLt
        have hb := b.isLt
        have hab' : a.val < b.val := hab
        simp [shorter, List.length_take, List.length_drop]
        omega
      have hsmall : shorter.length < n := hlen.trans_le hn
      obtain ⟨heval, hcard, hmem⟩ := ih _ hsmall shorter le_rfl
      have hsame : shortenWord move w = shortenWord move shorter := by
        rw [shortenWord, he]
        change (if _ : shorter.length < w.length then shortenWord move shorter else w) = _
        exact dite_eq_left hlen
      rw [hsame]
      refine ⟨heval.trans ?_, hcard, ?_⟩
      · change eval move (w.take a.val ++ w.drop b.val) = eval move w
        rw [eval_append, hprefix, ← eval_append, List.take_append_drop]
      · intro x hx
        rcases List.mem_append.mp (hmem x hx) with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop h

end Rubik
