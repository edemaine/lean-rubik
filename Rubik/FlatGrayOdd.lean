module

public import Rubik.FlatGray
public import Rubik.FlatConjugatedOdd
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! The Gray traversal preserves the action of the conjugated-column
solver on the middle row and column as well as on the four-cell orbits. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset Conjugated
open scoped symmDiff

private theorem lift_rows_toggle {m : Nat} (a : Bool) (u v : Finset (Fin m)) (q : State m) :
    execute ((rowWord a (u ∆ v)).map liftMove) q =
      execute ((rowWord a v).map liftMove) (execute ((rowWord a u).map liftMove) q) := by
  funext i j
  cases i with
  | none => simp [lift_rowWord]
  | some i =>
    rcases i with ⟨i, side⟩
    by_cases h : side = a <;> by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
      simp [lift_rowWord, h, mem_symmDiff, hu, hv]

private theorem execute_lift_grayPass {m : Nat} (a b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (q : State m) :
    execute ((grayPass a b hit rows univ).map liftMove) q =
      execute ((pass a b hit rows univ).map liftMove) q := by
  let play := fun (word : List (Flat.Move (Fin m) (Fin m))) state => execute (word.map liftMove) state
  have h := execute_grayWalk play (fun u v q => by simp [play]) (rowWord a)
    (fun r => colWord b (columns hit rows univ r)) (lift_rows_toggle a) ∅
    (grayPatterns rows.toList) q
  have start : play (rowWord a ∅) q = q := by simp [play, rowWord, execute]
  rw [start] at h
  exact h.trans (conjugated_pass_lift_perm a b hit rows _ (gray_patterns_perm rows) q)

theorem execute_lift_graySolution {m : Nat} (base : Board (Fin m) (Fin m)) (w : Nat) (q : State m) :
    execute ((graySolution base w).map liftMove) q =
      execute ((Conjugated.solution base w).map liftMove) q := by
  let play := fun (word : List (Flat.Move (Fin m) (Fin m))) state => execute (word.map liftMove) state
  apply execute_flatMap_congr play (fun u v q => by simp [play])
  intro t _ state
  simp only [play, stripWord, stripWordUsing, List.map_append, execute_append, execute_lift_grayPass]

/-- The odd-board version adds only the turns required for the central cross. -/
theorem flat_odd_gray_solve {m w : Nat} (hw : 0 < w) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      word.length ≤ 4 * m + 1 + 3 * ((m / w + 2) * (m + 2 ^ w)) :=
  solve_conjugated_using w scramble (graySolution · w) _
    (fun q => graySolution_length q w hw) (fun base q => execute_lift_graySolution base w q)

end Rubik.Flat.Odd
