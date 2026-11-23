module

public import Rubik.Speffz
public import Rubik.Greedy
import Mathlib.Tactic

/-! A physical center orbit has 24 positions and retains its color multiplicities. -/

@[expose] public section

namespace Rubik.Cube

theorem mapSpeffz {m : ℕ} (d e : Fin (m + 1)) (i : Fin 24) :
    mapSticker (instantiateDepth d e) rfl (speffz (m := 2) 1 2 i) = speffz d e i := by
  fin_cases i <;> rfl

private def signAndFace {m : ℕ} (s : Sticker m) : Bool × Bool × Bool × Face :=
  (s.val.1.1.2, s.val.1.2.1.2, s.val.1.2.2.2, s.val.2)

attribute [local instance] Fintype.decidableForallFintype

set_option maxHeartbeats 1000000 in
theorem speffz_injective {m : ℕ} (d e : Fin (m + 1)) :
    Function.Injective (speffz d e) := by
  have hsign : Function.Injective (fun i : Fin 24 => signAndFace (speffz (m := 2) 1 2 i)) := by
    change ∀ i j : Fin 24, signAndFace (speffz (m := 2) 1 2 i) =
      signAndFace (speffz (m := 2) 1 2 j) → i = j
    decide
  intro i j hij
  apply hsign
  rw [← mapSpeffz d e i, ← mapSpeffz d e j] at hij
  have h := congrArg (signAndFace (m := m)) hij
  exact h

/-- The orbit's solved color is the outward face of its slot. -/
def orbitColor {m : ℕ} (d e : Fin (m + 1)) (q : State m) : Fin 24 → Face :=
  q ∘ speffz d e

private def referenceQuarter (axis : Axis) (i : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? fun j =>
    rotateSlot axis (speffz (m := 2) 1 2 i).val == (speffz (m := 2) 1 2 j).val).getD 0

set_option maxHeartbeats 1000000 in
private theorem referenceQuarter_spec (axis : Axis) (i : Fin 24) :
    rotateSlot axis (speffz (m := 2) 1 2 i).val =
      (speffz 1 2 (referenceQuarter axis i)).val := by
  cases axis <;> fin_cases i <;> decide

theorem rotateLayer_preserves_orbit {m : ℕ} (d e : Fin (m + 1)) (axis : Axis)
    (layer : Coord m) (i : Fin 24) :
    ∃ j, rotateLayer axis layer (speffz d e i) = speffz d e j := by
  unfold rotateLayer
  split
  · refine ⟨referenceQuarter axis i, Subtype.ext ?_⟩
    have h := congrArg (mapSlot (instantiateDepth d e)) (referenceQuarter_spec axis i)
    rw [mapSlot_rotateSlot] at h
    rw [← mapSpeffz d e i, ← mapSpeffz d e (referenceQuarter axis i)]
    exact h
  · exact ⟨i, rfl⟩

theorem move_preserves_orbit {m : ℕ} (d e : Fin (m + 1)) (turn : Move m) (i : Fin 24) :
    ∃ j, permutation turn (speffz d e i) = speffz d e j := by
  rcases turn with ⟨axis, layer, angle⟩
  obtain ⟨j, hj⟩ := rotateLayer_preserves_orbit d e axis layer i
  cases angle with
  | positive => exact ⟨j, hj⟩
  | half =>
    obtain ⟨k, hk⟩ := rotateLayer_preserves_orbit d e axis layer j
    exact ⟨k, (congrArg (rotateLayer axis layer) hj).trans hk⟩
  | negative =>
    obtain ⟨k, hk⟩ := rotateLayer_preserves_orbit d e axis layer j
    obtain ⟨l, hl⟩ := rotateLayer_preserves_orbit d e axis layer k
    exact ⟨l, (congrArg (rotateLayer axis layer)
      ((congrArg (rotateLayer axis layer) hj).trans hk)).trans hl⟩

theorem word_preserves_orbit {m : ℕ} (d e : Fin (m + 1)) (word : List (Move m)) (i : Fin 24) :
    ∃ j, eval permutation word (speffz d e i) = speffz d e j := by
  induction word generalizing i with
  | nil => exact ⟨i, rfl⟩
  | cons turn word ih =>
    obtain ⟨j, hj⟩ := move_preserves_orbit d e turn i
    rw [eval_cons, Equiv.Perm.mul_apply, hj]
    exact ih j

/-- Scrambling merely permutes the 24 slots of each center orbit. -/
theorem orbitColor_reordered {m : ℕ} (d e : Fin (m + 1)) (word : List (Move m)) :
    ∃ p : Equiv.Perm (Fin 24), orbitColor d e (execute word solved) = orbitColor d e solved ∘ p := by
  classical
  choose j hj using word_preserves_orbit d e (undo inverse word)
  have hj' : ∀ i, (eval permutation word).symm (speffz d e i) = speffz d e (j i) := by
    intro i
    change (eval permutation word)⁻¹ (speffz d e i) = _
    simpa only [eval_undo _ _ inverse_perm] using hj i
  have hinj : Function.Injective j := by
    intro a b hab
    apply speffz_injective d e
    apply (eval permutation word).symm.injective
    rw [hj', hj', hab]
  let p : Equiv.Perm (Fin 24) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hinj)
  refine ⟨p, ?_⟩
  funext i
  exact congrArg solved (hj' i)

theorem orbitColor_balanced {m : ℕ} (d e : Fin (m + 1)) (word : List (Move m)) :
    Balanced (orbitColor d e solved) (orbitColor d e (execute word solved)) := by
  obtain ⟨p, hp⟩ := orbitColor_reordered d e word
  rw [hp]
  exact balanced_permute _ _ (fun _ => rfl) p.symm

end Rubik.Cube
