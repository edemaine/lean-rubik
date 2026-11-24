module

public import Rubik.CornerSolve
public import Rubik.OddHTMCornerDiameter
public meta import Rubik.OddHTMCornerModel
public meta import Rubik.CornerModel
public meta import Rubik.CubeOdd
import Mathlib.Tactic

/-! Transfer the reference corner search to even cubes. -/

@[expose] public section

namespace Rubik.Cube

open Odd.HTM (Turn action cornerCode cornerSticker)

def cornerReferenceTurn (move : Move 0) : Turn := ((move.1, move.2.1.2), move.2.2)

def cornerReferenceMove (turn : Turn) : Move 0 := (turn.1.1, (0, turn.1.2), turn.2)

private theorem cornerReferenceMove_turn (t : Move 0) :
    cornerReferenceMove (cornerReferenceTurn t) = t := by
  obtain ⟨a, ⟨d, side⟩, angle⟩ := t
  have hd : d = 0 := Fin.ext (Nat.lt_one_iff.mp d.isLt)
  subst d
  rfl

private theorem include_corner (s : Sticker 0) :
    cornerSticker (cornerCode (Odd.includeSticker s)) = Odd.includeSticker s := by
  suffices h : ∀ p : Sticker 0,
      cornerSticker (cornerCode (Odd.includeSticker p)) = Odd.includeSticker p by exact h s
  decide +native

private theorem include_corner_turn (t : Turn) (s : Sticker 0) :
    action t (Odd.includeSticker s) = Odd.includeSticker (permutation (cornerReferenceMove t) s) := by
  suffices h : ∀ (v : Turn) (p : Sticker 0),
      action v (Odd.includeSticker p) = Odd.includeSticker (permutation (cornerReferenceMove v) p) by
    exact h t s
  decide +native

private theorem include_corner_word (w : List Turn) (s : Sticker 0) :
    eval action w (Odd.includeSticker s) =
      Odd.includeSticker (eval permutation (w.map cornerReferenceMove) s) := by
  induction w generalizing s with
  | nil => rfl
  | cons t rest ih =>
    rw [List.map_cons, eval_cons, eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      include_corner_turn, ih]

private theorem include_corner_injective : Function.Injective (Odd.includeSticker (m := 0)) := by
  intro s t h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  rcases s with ⟨⟨⟨x, y, z⟩, face⟩, _⟩
  rcases t with ⟨⟨⟨x', y', z'⟩, face'⟩, _⟩
  simp only [Odd.includeSticker, Odd.includeSlot, Prod.mk.injEq, Option.some.injEq] at h' ⊢
  exact h'

/-- The 2×2×2 reference cube is solvable with at most fourteen face turns. -/
theorem corner_reference_solve_fourteen (w : List (Move 0)) :
    ∃ u : List (Move 0), u.length ≤ 14 ∧ eval permutation (w ++ u) = 1 := by
  let source := w.map cornerReferenceTurn
  have hsource : source.map cornerReferenceMove = w := by
    simp [source, List.map_map, Function.comp_def, cornerReferenceMove_turn]
  obtain ⟨u, hu, hfix⟩ := Odd.HTM.corner_solve_fourteen source
  refine ⟨u.map cornerReferenceMove, by simpa only [List.length_map] using hu, ?_⟩
  apply Equiv.ext
  intro s
  apply include_corner_injective
  rw [Equiv.Perm.one_apply, ← hsource, ← List.map_append, ← include_corner_word]
  rw [← include_corner s, hfix]

private theorem project_lift_corner_word {m : Nat} (w : List (Move 0)) :
    ((w.map (liftCornerMove (m := m))).filterMap projectCorner) = w := by
  induction w with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨a, ⟨d, side⟩, angle⟩ := t
    have hd : d = 0 := Fin.ext (Nat.lt_one_iff.mp d.isLt)
    subst d
    simp [liftCornerMove, mapMove, mapCoord, projectCorner, ih]

/-- Fourteen outer turns suffice to position and orient the corners of an even cube. -/
theorem solve_corners_fourteen {m : Nat} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 14 ∧
      (∀ t ∈ word, t.2.1.1 = 0) ∧
      ∀ s : Sticker m, DepthsIn (· = 0) s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hu, hsolve⟩ := corner_reference_solve_fourteen (scramble.filterMap projectCorner)
  let word := u.map (liftCornerMove (m := m))
  refine ⟨word, by simpa [word] using hu, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    rfl
  · intro s hs
    obtain ⟨ref, rfl⟩ := liftCorner_surjective_on s hs
    have hfix : eval permutation (scramble ++ word) (liftCorner ref) = liftCorner ref := by
      rw [← liftCorner_word, List.filterMap_append, project_lift_corner_word, hsolve,
        Equiv.Perm.one_apply]
    have hcat (a b : List (Move m)) (q : State m) :
        execute (a ++ b) q = execute b (execute a q) :=
      (centerGrid m faceIndex).execute_append a b q
    rw [← hcat]
    exact congrArg solved ((Equiv.symm_apply_eq _).mpr hfix.symm)

end Rubik.Cube
