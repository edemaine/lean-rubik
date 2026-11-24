module

public import Rubik.CornerSearch
public import Rubik.WingWhole
import Mathlib.Tactic

/-! The reference corner solve lifts to every even cube. -/

@[expose] public section

namespace Rubik.Cube

def liftCorner {m : ℕ} (s : Sticker 0) : Sticker m :=
  mapSticker (fun _ => 0) rfl s

def liftCornerMove {m : ℕ} (t : Move 0) : Move m :=
  mapMove (fun _ => 0) t

def projectCorner {m : ℕ} (t : Move m) : Option (Move 0) :=
  if t.2.1.1 = 0 then some (t.1, (0, t.2.1.2), t.2.2) else none

theorem liftCorner_surjective_on {m : ℕ} (s : Sticker m) (hs : DepthsIn (· = 0) s) :
    ∃ t : Sticker 0, liftCorner t = s := by
  refine ⟨mapSticker (fun _ => 0) rfl s, Subtype.ext ?_⟩
  have hx := hs .x
  have hy := hs .y
  have hz := hs .z
  rcases s with ⟨⟨⟨⟨dx, x⟩, ⟨dy, y⟩, ⟨dz, z⟩⟩, normal⟩, hoff⟩
  change dx = 0 at hx
  change dy = 0 at hy
  change dz = 0 at hz
  subst dx
  subst dy
  subst dz
  rfl

theorem liftCorner_has_zero_depths {m : ℕ} (s : Sticker 0) :
    DepthsIn (· = 0) (liftCorner (m := m) s) := by
  intro a
  change (coordinate a (mapPosition (fun _ => 0) s.val.1)).1 = 0
  rw [coordinate_mapPosition]
  rfl

private theorem liftCorner_turn {m : ℕ} (t : Move m) (s : Sticker 0) :
    liftCorner (match projectCorner t with | none => s | some u => permutation u s) =
      permutation t (liftCorner s) := by
  rcases t with ⟨a, ⟨d, side⟩, angle⟩
  by_cases hd : d = 0
  · subst d
    simpa only [projectCorner, ite_true, liftCorner, mapMove, mapCoord] using
      (mapSticker_turn (fun _: Fin 1 => (0 : Fin (m + 1))) rfl (a, (0, side), angle)
        (fun i _ => Fin.ext (by have := i.isLt; change i.val = 0; omega)) s)
  · simp only [projectCorner, hd, ite_false]
    symm
    apply permutation_off_layer
    intro h
    have hz := liftCorner_has_zero_depths (m := m) s a
    exact hd ((congrArg Prod.fst h).symm.trans hz)

theorem liftCorner_word {m : ℕ} (w : List (Move m)) (s : Sticker 0) :
    liftCorner (eval permutation (w.filterMap projectCorner) s) =
      eval permutation w (liftCorner s) := by
  induction w generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [eval_cons, Equiv.Perm.mul_apply, ← liftCorner_turn]
    cases h : projectCorner t with
    | none => simpa only [List.filterMap_cons, h] using ih s
    | some u =>
      simp only [List.filterMap_cons, h, eval_cons, Equiv.Perm.mul_apply]
      exact ih (permutation u s)

private theorem projectCorner_lift {m : ℕ} (w : List (Move 0)) :
    ((w.map (liftCornerMove (m := m))).filterMap projectCorner) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨a, ⟨d, side⟩, angle⟩
    have hd : d = 0 := Fin.ext (by
      have := d.isLt
      change d.val < 1 at this
      change d.val = 0
      omega)
    subst d
    simpa [liftCornerMove, mapMove, mapCoord, projectCorner] using
      congrArg (fun tail => (a, (0, side), angle) :: tail) ih

/-- Corners on an even cube can be solved with at most nineteen outer turns. -/
theorem solve_corners {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 19 ∧
      (∀ t ∈ word, t.2.1.1 = 0) ∧
      ∀ s : Sticker m, DepthsIn (· = 0) s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hu, hsolve⟩ := corner_reference_solve (scramble.filterMap projectCorner)
  let w := u.map (liftCornerMove (m := m))
  refine ⟨w, by simpa [w] using hu, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    rfl
  · intro s hs
    obtain ⟨ref, rfl⟩ := liftCorner_surjective_on s hs
    have hfix : eval permutation (scramble ++ w) (liftCorner ref) = liftCorner ref := by
      rw [← liftCorner_word, List.filterMap_append, show w.filterMap projectCorner = u from projectCorner_lift u]
      obtain ⟨i, rfl⟩ := cornerWires.surjective ref
      rw [← eval_cornerTurn, hsolve, Equiv.Perm.one_apply]
    change execute w (execute scramble solved) (liftCorner ref) = solved (liftCorner ref)
    have hcat (a b : List (Move m)) (q : State m) :
        execute (a ++ b) q = execute b (execute a q) :=
      (centerGrid m faceIndex).execute_append a b q
    rw [← hcat]
    exact congrArg solved ((Equiv.symm_apply_eq _).mpr hfix.symm)

/-- The corner and wing contributions to the finite even-cube budget. -/
theorem solve_wings_and_corners {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 19 + m + wingCycleBudget m ∧
      (∀ (i : Fin m) (k : Fin 24) (b : Bool),
        execute word (execute scramble solved) (wingSticker i.succ (wingWire k) b) =
          solved (wingSticker i.succ (wingWire k) b)) ∧
      ∀ s : Sticker m, DepthsIn (· = 0) s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hu, _, hcores⟩ := solve_corners scramble
  obtain ⟨v, hv, hwings, hfix⟩ := solve_wings (scramble ++ u)
  have hcat (a b : List (Move m)) (q : State m) :
      execute (a ++ b) q = execute b (execute a q) :=
    (centerGrid m faceIndex).execute_append a b q
  refine ⟨u ++ v, by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro i k b
    rw [hcat, ← hcat scramble u]
    exact hwings i k b
  · intro s hs
    rw [hcat]
    change execute u (execute scramble solved) ((eval permutation v).symm s) = solved s
    rw [(Equiv.symm_apply_eq _).mpr (hfix s hs).symm, hcores s hs]

end Rubik.Cube
