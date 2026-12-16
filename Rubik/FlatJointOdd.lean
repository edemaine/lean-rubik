module

public import Rubik.FlatJointAsymptotics
public import Rubik.FlatFourChoiceOdd
import all Rubik.FlatFourChoiceOdd
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! The twenty-one passes turn each low column twenty-one times on the middle row.
The fixed inter-pass row turns give a known correction on the middle column. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset Filter
open Conjugated (parity)
open JointRouting (Input Portfolio)
open scoped Topology

noncomputable def jointShift {m : ℕ} (w : ℕ) : Sparse.Word m :=
  rowWord false (univ.filter fun i : Fin m => parity (i.val / w)) ++
    rowWord true univ ++ colWord false univ

private theorem row_phase {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : State m) (j : Coord m) :
    execute ((JointRouting.phaseWord w k codes).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, false) then !(q none j) else q none j := by
  simp [JointRouting.phaseWord, List.map_append, execute_append, lift_rowWord, four_choice_phase_centralRow]

private theorem col_phase {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : State m) (i : Fin m) (b : Bool) :
    execute ((JointRouting.phaseWord w k codes).map liftMove) q (some (i, b)) none =
      if (JointRouting.stepAt (parity (i.val / w)) k).after.val.testBit b.toNat
      then !(q (some (i, b)) none) else q (some (i, b)) none := by
  cases b <;> simp [JointRouting.phaseWord, List.map_append, execute_append, lift_rowWord,
    four_choice_phase_centralCol, reflect_none]

private theorem row_route {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : State m) (j : Coord m) :
    execute ((JointRouting.routeWord w codes).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, false) then !(q none j) else q none j := by
  let turn (a : Bool) : Bool := if ∃ c : Fin m, j = some (c, false) then !a else a
  suffices ∀ (l : List ℕ) (q : State m),
      execute ((l.flatMap fun k => JointRouting.phaseWord w k codes).map liftMove) q none j =
        l.foldl (fun a _ => turn a) (q none j) by
    rw [JointRouting.routeWord, this]
    by_cases hj : ∃ c : Fin m, j = some (c, false) <;> cases q none j <;> simp [turn, hj] <;> rfl
  intro l q
  induction l generalizing q with
  | nil => rfl
  | cons k l ih =>
    simp [List.flatMap_cons, execute_append, ih, row_phase, turn]

private theorem col_route {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : State m) (i : Fin m) (b : Bool) :
    execute ((JointRouting.routeWord w codes).map liftMove) q (some (i, b)) none =
      if b || parity (i.val / w) then !(q (some (i, b)) none) else q (some (i, b)) none := by
  let p := parity (i.val / w)
  let turn (a : Bool) (k : ℕ) : Bool :=
    if (JointRouting.stepAt p k).after.val.testBit b.toNat then !a else a
  suffices ∀ (l : List ℕ) (q : State m),
      execute ((l.flatMap fun k => JointRouting.phaseWord w k codes).map liftMove) q (some (i, b)) none =
        l.foldl turn (q (some (i, b)) none) by
    rw [JointRouting.routeWord, this]
    change _ = if b || p then _ else _
    unfold turn
    generalize p = par
    generalize q (some (i, b)) none = a
    cases par <;> cases a <;> cases b <;> rfl
  intro l q
  induction l generalizing q with
  | nil => rfl
  | cons k l ih =>
    simp [List.flatMap_cons, execute_append, ih, col_phase, turn, p]

private theorem joint_cross {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((JointRouting.routeWord w codes).map liftMove)
      (execute ((jointShift w).map liftMove) q) i j = q i j := by
  rcases h with rfl | rfl
  · rw [row_route]
    simp only [jointShift, List.map_append, execute_append, lift_rowWord, lift_colWord,
      mem_univ, true_and, reflect_none]
    split <;> simp_all
  · cases i with
    | none => simp [row_route, jointShift, lift_rowWord, lift_colWord]
    | some x =>
      obtain ⟨r, b⟩ := x
      rw [col_route]
      cases b <;> cases h : parity (r.val / w) <;>
        simp [jointShift, List.map_append, execute_append, lift_rowWord, lift_colWord, reflect_none, h]

noncomputable def jointInput {m : ℕ} (q : State m) (w : ℕ) : Board (Fin m) (Fin m) :=
  inner (execute ((jointShift w).map liftMove) (execute (crossPrep q) q))

theorem jointInput_valid {m : ℕ} (scramble : List (Move m)) (w : ℕ) :
    ∀ i j, valid (jointInput (execute scramble (fun _ _ => false)) w i j) = true := by
  let q := execute scramble (fun _ _ => false)
  let pre := scramble ++ crossPrep q ++ (jointShift w).map liftMove
  intro i j
  have h : jointInput q w = inner (execute pre (fun _ _ => false)) := by
    simp [jointInput, pre, q]
  rw [show execute scramble (fun _ _ => false) = q from rfl, h, inner_execute]
  exact Flat.execute_valid _ (fun _ _ => solved) (fun _ _ => rfl) i j

noncomputable def jointLift {m : ℕ} (q : State m) (w : ℕ) (body : Sparse.Word m) : List (Move m) :=
  crossPrep q ++ (jointShift w).map liftMove ++ body.map liftMove

theorem jointLift_length_le {m : ℕ} (q : State m) (w : ℕ) (body : Sparse.Word m) :
    (jointLift q w body).length ≤ 7 * m + 1 + body.length := by
  have hpr := (crossPrep_spec q).1
  have hrows : (univ.filter fun i : Fin m => parity (i.val / w)).card ≤ m := by
    simpa using card_le_univ (univ.filter fun i : Fin m => parity (i.val / w))
  simp only [jointLift, jointShift, rowWord, colWord, List.length_append, List.length_map,
    length_toList, card_univ, Fintype.card_fin]
  omega

theorem execute_jointLift {m : ℕ} (q : State m) (w : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (h : Flat.execute (JointRouting.routeWord w codes) (jointInput q w) = fun _ _ => solved) :
    execute (jointLift q w (JointRouting.routeWord w codes)) q = fun _ _ => false := by
  rw [jointLift, execute_append, execute_append]
  funext i j
  by_cases hc : i = none ∨ j = none
  · exact (joint_cross w codes (execute (crossPrep q) q) i j hc).trans
      ((crossPrep_spec q).2 i j hc)
  · cases i with
    | none => exact (hc (Or.inl rfl)).elim
    | some i =>
      cases j with
      | none => exact (hc (Or.inr rfl)).elim
      | some j =>
        have he : inner (execute ((JointRouting.routeWord w codes).map liftMove)
            (execute ((jointShift w).map liftMove) (execute (crossPrep q) q))) =
            fun _ _ => solved := by rw [execute_lift]; exact h
        have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) he
        rcases i with ⟨i, a⟩
        rcases j with ⟨j, b⟩
        cases a <;> cases b <;> exact point

end Rubik.Flat.Odd
