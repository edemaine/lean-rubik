module

public import Rubik.OddPreprocessLift
import Mathlib.Tactic

/-! The ordinary effects of odd preprocessing packets fit the existing
even-cube replay interface. -/

@[expose] public section

namespace Rubik.Cube.Odd

theorem includeSticker_injective (m : Nat) : Function.Injective (@includeSticker m) := by
  intro a b e
  have h := congrArg Subtype.val e
  rcases a with ⟨⟨⟨x, y, z⟩, f⟩, ha⟩
  rcases b with ⟨⟨⟨x', y', z'⟩, f'⟩, hb⟩
  simp only [includeSticker, includeSlot, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨⟨eqx, eqy, eqz⟩, eqf⟩ := h
  subst x'
  subst y'
  subst z'
  subst f'
  rfl

theorem project_eval_eq {m : Nat} (a b : List (Move m))
    (h : eval permutation a = eval permutation b) :
    eval Cube.permutation (a.flatMap projectMove) = eval Cube.permutation (b.flatMap projectMove) := by
  classical
  suffices he : (eval Cube.permutation (a.flatMap projectMove)).symm =
      (eval Cube.permutation (b.flatMap projectMove)).symm by
    exact congrArg (fun p : Equiv.Perm (Cube.Sticker m) => p.symm) he
  apply Equiv.ext
  intro s
  let x := (eval Cube.permutation (a.flatMap projectMove)).symm s
  let y := (eval Cube.permutation (b.flatMap projectMove)).symm s
  change x = y
  by_contra hn
  let mark : State m := fun p => if p = includeSticker x then (.x, false) else (.y, false)
  have lifted : Cube.execute (a.flatMap projectMove) (restrict mark) =
      Cube.execute (b.flatMap projectMove) (restrict mark) := by
    rw [← restrict_execute a mark, ← restrict_execute b mark, execute, execute, h]
  have color := congrFun lifted s
  change mark (includeSticker x) = mark (includeSticker y) at color
  have different : includeSticker y ≠ includeSticker x :=
    fun he => hn ((includeSticker_injective m) he).symm
  simp [mark, different] at color

def sharedTurns (w : List (Move 1)) : List (Move 1) :=
  w.filter fun t => scope t == none

theorem eval_sharedTurns (w : List (Move 1)) :
    eval permutation (sharedTurns w) = eval (localAction none) w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
    · simpa [sharedTurns, scope, localAction, eval_cons] using
        congrArg (fun p => p * permutation (a, none, θ)) ih
    · by_cases hd : d = 0
      · subst d
        simpa [sharedTurns, scope, localAction, eval_cons] using
          congrArg (fun p => p * permutation (a, some (0, b), θ)) ih
      · simpa [sharedTurns, scope, localAction, eval_cons, hd] using ih

theorem eval_shared_projection (w : List (Move 1)) :
    eval Cube.permutation ((sharedTurns w).flatMap projectMove) =
      eval (Cube.projectMove (0 : Fin 2)) (w.flatMap projectMove) := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
    · simpa [sharedTurns, scope, projectMove] using ih
    · by_cases hd : d = 0
      · subst d
        simpa [sharedTurns, scope, projectMove, Cube.projectMove, eval_cons, Cube.mapMove,
          Cube.mapCoord, Cube.tagOne] using
          congrArg (fun p => p * Cube.permutation (a, (0, b), θ)) ih
      · simpa [sharedTurns, scope, projectMove, Cube.projectMove, eval_cons, hd] using ih

theorem projected_packet_neutral (w : List (Move 1)) (h : eval (localAction none) w = 1) :
    eval (Cube.projectMove (0 : Fin 2)) (w.flatMap projectMove) = 1 := by
  rw [← eval_shared_projection]
  have he : eval permutation (sharedTurns w) = eval permutation [] :=
    (eval_sharedTurns w).trans h
  exact project_eval_eq _ [] he

theorem projected_common_scope (w : List (Move 1)) (h : ∀ t ∈ w, scope t = none) :
    ∀ t ∈ w.flatMap projectMove, t.2.1.1 = 0 := by
  intro t ht
  obtain ⟨u, hu, hproject⟩ := List.mem_flatMap.mp ht
  have hs := h u hu
  rcases u with ⟨a, _ | ⟨d, b⟩, θ⟩
  · simp [projectMove] at hproject
  · simp only [projectMove, List.mem_singleton] at hproject
    subst t
    simpa [scope] using hs

end Rubik.Cube.Odd
