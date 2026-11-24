module

public import Rubik.WingAlgorithms
public meta import Rubik.WingAlgorithms
import Mathlib.Tactic

/-! Project every slice turn to the oriented wing permutation at a fixed depth. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm

set_option maxRecDepth 8192 in
private theorem reference_wing_turn (t : Move 1) (i : Fin 24) (b : Bool) :
    permutation t (wingSticker 1 (wingWire i) b) =
      wingSticker 1 (wingWire (wingAction (permutation t) i)) b := by
  have h (turn : Move 1) : (List.finRange 24).all (fun k => [false, true].all (fun side =>
      (permutation turn (wingSticker 1 (wingWire k) side)).val ==
        (wingSticker 1 (wingWire (wingAction (permutation turn) k)) side).val)) = true := by
    rcases turn with ⟨a, ⟨d, side⟩, angle⟩
    fin_cases d <;> cases a <;> cases side <;> cases angle <;> decide +kernel
  have hi := List.all_eq_true.mp (h t) i (List.mem_finRange i)
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hi b (by cases b <;> simp)))

private theorem refWing_injective : Function.Injective refWing := by
  let index (s : Sticker 1) : Fin 24 :=
    ((List.finRange 24).find? fun j => (refWing j).val == s.val).getD 0
  have h (i : Fin 24) : index (refWing i) = i := by
    dsimp only [index]
    fin_cases i <;> decide +kernel
  exact Function.LeftInverse.injective h

theorem wingAction_inverse (t : Move 1) (k : Fin 24) :
    wingAction (permutation (inverse t)) (wingAction (permutation t) k) = k := by
  apply refWing_injective
  change wingSticker 1 (wingWire _) false = wingSticker 1 (wingWire k) false
  rw [← reference_wing_turn (inverse t), ← reference_wing_turn t, inverse_perm]
  exact (permutation t).symm_apply_apply _

def wingReferenceTurn (t : Move 1) : Perm (Fin 24) where
  toFun := wingAction (permutation t)
  invFun := wingAction (permutation (inverse t))
  left_inv := wingAction_inverse t
  right_inv k := by
    have h := wingAction_inverse (inverse t) k
    have he : inverse (inverse t) = t := by
      rcases t with ⟨a, c, angle⟩
      cases angle <;> rfl
    simpa only [he] using h

def wingMove {m : ℕ} (d : Fin (m + 1)) (t : Move m) : Perm (Fin 24) :=
  if t.2.1.1 = 0 then wingReferenceTurn (t.1, (0, t.2.1.2), t.2.2)
  else if t.2.1.1 = d then wingReferenceTurn (t.1, (1, t.2.1.2), t.2.2)
  else 1

theorem wingMove_action {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (t : Move m) (i : Fin 24) (b : Bool) :
    permutation t (wingSticker d (wingWire i) b) =
      wingSticker d (wingWire (wingMove d t i)) b := by
  rw [← liftOne_wingSticker d (wingWire i) b, ← liftOne_projectMove hd,
    ← liftOne_wingSticker d (wingWire (wingMove d t i)) b]
  congr 1
  rcases t with ⟨a, ⟨depth, side⟩, angle⟩
  by_cases h₀ : depth = 0
  · simpa [projectMove, wingMove, h₀, wingReferenceTurn] using
      reference_wing_turn (a, (0, side), angle) i b
  · by_cases hd' : depth = d
    · simpa [projectMove, wingMove, h₀, hd, hd', wingReferenceTurn] using
        reference_wing_turn (a, (1, side), angle) i b
    · simp [projectMove, wingMove, h₀, hd']

theorem wingMove_word {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (w : List (Move m)) (i : Fin 24) (b : Bool) :
    eval permutation w (wingSticker d (wingWire i) b) =
      wingSticker d (wingWire (eval (wingMove d) w i)) b := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    rw [eval_cons, eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      wingMove_action hd, ih]

private theorem parity_reference :
    wingReferenceTurn (.x, (1, false), .positive) =
      swap (0 : Fin 24) 1 * (swap 0 3 * swap 0 2) := by
  have h : ∀ k : Fin 24, wingReferenceTurn (.x, (1, false), .positive) k =
      ((swap 0 1 * (swap 0 3 * swap 0 2) : Perm (Fin 24)) k) := by
    intro k
    fin_cases k <;> decide +kernel
  exact Equiv.ext h

theorem wingMove_parityTurn {m : ℕ} (i j : Fin m) :
    sign (wingMove i.succ (parityTurn j)) = if i = j then -1 else 1 := by
  by_cases h : i = j
  · subst j
    simp [wingMove, parityTurn, Fin.succ_ne_zero, parity_reference, Perm.sign_mul,
      sign_swap (by decide : (0 : Fin 24) ≠ 1), sign_swap (by decide : (0 : Fin 24) ≠ 3),
      sign_swap (by decide : (0 : Fin 24) ≠ 2)]
  · have h' : j.succ ≠ i.succ := fun hh => (Ne.symm h) (Fin.succ_injective _ hh)
    simp [wingMove, parityTurn, Fin.succ_ne_zero, h', h]

/-- Each wing parity can be corrected independently using a single slice turn. -/
theorem correctWingParity {m : ℕ} (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ m ∧
      (∀ i : Fin m, sign (eval (wingMove i.succ) (scramble ++ w)) = 1) ∧
      ∀ s : Sticker m, DepthsIn (· = 0) s → eval permutation w s = s := by
  classical
  let chosen (i : Fin m) : List (Move m) :=
    if sign (eval (wingMove i.succ) scramble) = 1 then [] else [parityTurn i]
  let w := (List.finRange m).flatMap chosen
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [List.length_flatMap]
    have h := List.sum_le_length_nsmul ((List.finRange m).map fun i => (chosen i).length) 1 (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      unfold chosen
      split <;> simp)
    simpa using h
  · intro i
    have hoff (j : Fin m) (hji : j ≠ i) : eval (wingMove i.succ) (chosen j) = 1 := by
      have hj : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
      unfold chosen
      split
      · rfl
      · simp [wingMove, parityTurn, Fin.succ_ne_zero, hj]
    have he := eval_single_block (wingMove i.succ) chosen i (List.finRange m) (List.nodup_finRange m) hoff
    rw [ite_eq_left (List.mem_finRange i)] at he
    change eval (wingMove i.succ) w = _ at he
    rw [eval_append, he, Perm.sign_mul]
    rcases Int.units_eq_one_or (sign (eval (wingMove i.succ) scramble)) with h | h
    · simp [chosen, h]
    · simp [chosen, h, wingMove_parityTurn]
  · intro s hs
    apply eval_fix
    intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
    have hw : t = parityTurn i := by
      unfold chosen at hi
      split at hi <;> simp_all
    subst t
    apply permutation_off_layer
    intro he
    exact Fin.succ_ne_zero i ((congrArg Prod.fst he).symm.trans (hs .x))

end Rubik.Cube
