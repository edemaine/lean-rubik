module

public import Rubik.Permnet61Bound
public import Rubik.OrbitCounting
import Mathlib.Tactic

/-! Independent reachability of the off-diagonal center arrangements. -/

@[expose] public section

namespace Rubik.Cube

open Network RectangleStage

abbrev OffDiagonal (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}
abbrev CenterArray (m : ℕ) := OffDiagonal m → Arrangements orbitTarget
abbrev ReachableState (m : ℕ) := {q : State m // Reachable q}

/-- Project to the labeled arrangements on all off-diagonal center orbits. -/
def readCenterArray {m : ℕ} (q : ReachableState m) : CenterArray m := fun ij =>
  ⟨faceIndex ∘ orbitColor ij.val.1.succ ij.val.2.succ q.val, by
    obtain ⟨scramble, hq⟩ := q.property
    obtain ⟨p, hp⟩ := orbitColor_reordered ij.val.1.succ ij.val.2.succ scramble
    refine ⟨p, ?_⟩
    rw [← hq, hp, ← labeled_solved_orbit ij.val.1.succ ij.val.2.succ]
    rfl⟩

private theorem selected_injective {m : ℕ} (mask : ℕ → Bool) :
    Function.Injective (executeSelected (physical61Stages m) mask) := by
  unfold physical61Stages
  generalize physical61Templates.attach = l
  induction l generalizing mask with
  | nil => exact Function.injective_id
  | cons t l ih =>
    intro a b hab
    simp only [List.map_cons, executeSelected] at hab
    have he := ih _ hab
    cases h : mask 0
    · simpa [h] using he
    · simp only [h, ite_true, realize61_action] at he
      cases a <;> cases b
      · rfl
      · contradiction
      · contradiction
      · rename_i qa qb
        exact congrArg some ((eval (colorSwap (C := Color)) t.val.swaps).injective
          (Option.some.inj he))

/-- Every independent choice of an arrangement on each of the off-diagonal
orbits is realized by an actual move word. -/
theorem readCenterArray_surjective (m : ℕ) : Function.Surjective (readCenterArray (m := m)) := by
  classical
  intro target
  have hselect (i j : Fin m) (hij : i ≠ j) :
      ∃ mask, executeSelected (physical61Stages m) mask
        (some (target ⟨(i, j), hij⟩).val) = some orbitTarget :=
    selectReordered m _ (target ⟨(i, j), hij⟩).property
  let masks := fun t i j => if hij : i ≠ j then (hselect i j hij).choose t else false
  let word := plan 1 (physical61Stages m) masks
  let scramble := undo inverse word
  have hsolve : execute word (execute scramble solved) = solved := by
    funext s
    simp only [execute, Function.comp_apply, scramble, eval_undo _ _ inverse_perm]
    exact congrArg solved ((eval permutation word).apply_symm_apply s)
  refine ⟨⟨execute scramble solved, scramble, rfl⟩, ?_⟩
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hproof := (hselect i j hij).choose_spec
  apply Subtype.ext
  apply Option.some.inj
  apply selected_injective (m := m) (masks · i j)
  have hplan := execute_plan (physical61Stages m) 1 masks (execute scramble solved) i j
  change (centerGrid m faceIndex).cell (execute word (execute scramble solved)) i j = _ at hplan
  rw [hsolve] at hplan
  simp only [centerGrid, hij, ite_false, labeled_solved_orbit] at hplan
  change executeSelected (physical61Stages m) (masks · i j)
    (some (faceIndex ∘ orbitColor i.succ j.succ (execute scramble solved))) = _
  exact hplan.symm.trans (by simpa [masks, hij] using hproof.symm)

theorem card_offDiagonal (m : ℕ) : Fintype.card (OffDiagonal m) = m ^ 2 - m := by
  let diagonal : {p : Fin m × Fin m // p.1 = p.2} ≃ Fin m :=
    { toFun := fun p => p.val.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := by rintro ⟨⟨i, j⟩, h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  have h : Fintype.card {p : Fin m × Fin m // p.1 = p.2} = m := by
    rw [Fintype.card_congr diagonal, Fintype.card_fin]
  rw [show Fintype.card (OffDiagonal m) = Fintype.card {p : Fin m × Fin m // ¬(p.1 = p.2)} from rfl,
    Fintype.card_subtype_compl, h, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- A lower bound on the size of the reachable state space in the physical model. -/
theorem card_reachable_ge (m : ℕ) :
    orbitColorCount ^ (m ^ 2 - m) ≤ Nat.card (ReachableState m) := by
  have h := Nat.card_le_card_of_surjective _ (readCenterArray_surjective m)
  change Nat.card (OffDiagonal m → Arrangements orbitTarget) ≤ _ at h
  rw [Nat.card_fun] at h
  have he : Nat.card (OffDiagonal m) = m ^ 2 - m := by
    rw [Nat.card_eq_fintype_card, card_offDiagonal]
  simpa only [card_orbit_arrangements, he] using h

end Rubik.Cube
