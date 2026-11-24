module

public import Rubik.WingSolve
public import Rubik.WingTurns
import Mathlib.Tactic

/-! Solve the physical wing stickers within the bound of Equation (4). -/

@[expose] public section

namespace Rubik.Cube

private theorem wingSticker_position {m : ℕ} (d : Fin (m + 1)) (p : WingPosition) (b : Bool) :
    (wingSticker d p b).val.1 = wingPosition d p := by
  unfold wingSticker
  generalize (b ^^ p.2.1 ^^ p.2.2.1 ^^ p.2.2.2) = side
  rcases p with ⟨a, x, y, z⟩
  cases a <;> cases side <;> rfl

private theorem wingSticker_interior {m : ℕ} (d : Fin (m + 1)) (p : WingPosition) (b : Bool) :
    (coordinate p.1 (wingSticker d p b).val.1).1 = d := by
  rw [wingSticker_position]
  rcases p with ⟨a, x, y, z⟩
  cases a <;> rfl

/-- Every even-side scramble admits a wing solve with the six-piece bound
of Equation (4), including parity correction and preserving all corners. -/
theorem solve_wings {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ m + wingCycleBudget m ∧
      (∀ (i : Fin m) (k : Fin 24) (b : Bool),
        execute word (execute scramble solved) (wingSticker i.succ (wingWire k) b) =
          solved (wingSticker i.succ (wingWire k) b)) ∧
      ∀ s : Sticker m, DepthsIn (· = 0) s → eval permutation word s = s := by
  obtain ⟨pre, hpre, hparity, hcorner⟩ := correctWingParity scramble
  let p (i : Fin m) := (eval (wingMove i.succ) (scramble ++ pre))⁻¹
  have hp (i : Fin m) : Equiv.Perm.sign (p i) = 1 := by
    simp only [p, Equiv.Perm.sign_inv, hparity i]
  obtain ⟨core, hcore, haction, hfix⟩ := wing_parallel_solve p hp
  refine ⟨pre ++ core, by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro i k b
    let s := wingSticker i.succ (wingWire k) b
    have hcat (u v : List (Move m)) (q : State m) :
        execute (u ++ v) q = execute v (execute u q) :=
      (centerGrid m faceIndex).execute_append u v q
    have hsolved : eval permutation ((scramble ++ pre) ++ core) s = s := by
      unfold s
      rw [eval_append, Equiv.Perm.mul_apply, wingMove_word (Fin.succ_ne_zero i), haction]
      simp [p]
    change execute (pre ++ core) (execute scramble solved) s = solved s
    rw [← hcat, ← List.append_assoc]
    exact congrArg solved ((Equiv.symm_apply_eq _).mpr hsolved.symm)
  · intro s hs
    rw [eval_append, Equiv.Perm.mul_apply, hcorner s hs]
    apply hfix
    intro i k b he
    have h := hs (wingWire k).1
    rw [← he, wingSticker_interior] at h
    exact Fin.succ_ne_zero i h

end Rubik.Cube
