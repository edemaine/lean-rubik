module

public import Rubik.WholeCube
import Mathlib.Tactic
public import Mathlib.Combinatorics.Colex

/-! Use the executable routing choices in the verified permnet61 plan. -/

@[expose] public section

namespace Rubik.Cube

open Network RectangleStage

private theorem executeSelected_runMask {m : ℕ} {A : Type*}
    (templates : List A) (stage : A → RectangleStage (centerGrid m faceIndex))
    (p : A → Equiv.Perm (Fin 24 → Color))
    (hstage : ∀ a, (stage a).action = Option.map (fun q => p a q))
    (bits : List Bool) (q : Fin 24 → Color) :
    executeSelected (templates.map stage) (fun t => bits[t]?.getD false) (some q) =
      some (runMask (templates.map p) bits q) := by
  induction templates generalizing bits q with
  | nil => rfl
  | cons a rest ih =>
    have hhead : bits[0]?.getD false = bits.headD false := by cases bits <;> rfl
    have htail : (fun t => bits[t + 1]?.getD false) = fun t => (bits.drop 1)[t]?.getD false := by
      funext t
      rw [List.getElem?_drop, Nat.add_comm]
    simp only [List.map_cons, executeSelected, hhead, htail, runMask, hstage, Option.map_some]
    cases bits.headD false <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact ih _ _

def permnet61Mask {m : ℕ} (q : State m) (t : ℕ) (i j : Fin m) : Bool :=
  if i = j then false
  else (physical61Mask (faceIndex ∘ orbitColor i.succ j.succ q))[t]?.getD false

theorem permnet61Mask_correct {m : ℕ} (scramble : List (Move m)) (i j : Fin m) :
    executeSelected (certified61.stages m) (fun t => permnet61Mask (execute scramble solved) t i j)
      ((centerGrid m faceIndex).cell (execute scramble solved) i j) =
        (centerGrid m faceIndex).cell solved i j := by
  by_cases hij : i = j
  · simp only [centerGrid, permnet61Mask, hij, ite_true]
    generalize certified61.stages m = stages
    induction stages with
    | nil => rfl
    | cons stage stages ih => simpa [executeSelected] using ih
  · let q := faceIndex ∘ orbitColor i.succ j.succ (execute scramble solved)
    obtain ⟨p, hp⟩ := orbitColor_reordered i.succ j.succ scramble
    have hq : Reorders orbitTarget q := by
      refine ⟨p, ?_⟩
      dsimp [q]
      rw [hp, ← labeled_solved_orbit i.succ j.succ]
      rfl
    have hnet : certified61.templates.attach.map (fun t => eval (colorSwap (C := Color)) t.val.swaps) =
        colorNetwork physical61Swaps := by
      let f (t : StageTemplate) := eval (colorSwap (C := Color)) t.swaps
      change physical61Templates.attach.map (f ∘ Subtype.val) = _
      rw [← List.map_map, List.attach_map_subtype_val, ← physical61Swaps_eq]
      exact List.map_map.symm
    simp only [centerGrid, permnet61Mask, hij, ite_false, labeled_solved_orbit]
    change executeSelected (certified61.templates.attach.map (certified61.realize m))
      (fun t => (physical61Mask q)[t]?.getD false) (some q) = some orbitTarget
    rw [executeSelected_runMask _ _ _ (certified61.realize_action m), hnet,
      (physical61Mask_correct q hq).2]

def rowPatterns {m : ℕ} (rows : Finset (Fin m)) : List (Finset (Fin m)) :=
  ((rows.powerset.map toColex.toEmbedding).sort).map ofColex

theorem rowPatterns_perm {m : ℕ} (rows : Finset (Fin m)) :
    (rowPatterns rows).Perm rows.powerset.toList := by
  apply (List.perm_ext_iff_of_nodup ?_ rows.powerset.nodup_toList).mpr
  · intro r
    simp [rowPatterns, Finset.mem_sort]
  · exact (Finset.sort_nodup _ _).map ofColex.injective

/-- Compute each off-diagonal orbit's route once and share it across stages. -/
def cached61Mask {m : ℕ} (q : State m) : ℕ → Fin m → Fin m → Bool :=
  let table := Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin m =>
    if i = j then [] else physical61Mask (faceIndex ∘ orbitColor i.succ j.succ q)
  fun t i j => (((table[i.val]?.getD #[])[j.val]?.getD [])[t]?).getD false

theorem cached61Mask_eq {m : ℕ} (q : State m) : cached61Mask q = permnet61Mask q := by
  funext t i j
  simp only [cached61Mask, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true, Option.getD_some, Fin.eta]
  by_cases hij : i = j <;> simp [permnet61Mask, hij]

/-- The executable center-solving move plan using the per-orbit routing function. -/
def permnet61Plan {m : ℕ} (w : ℕ) (q : State m) : List (Move m) :=
  planUsing w rowPatterns (certified61.stages m) (cached61Mask q)

theorem permnet61Plan_eq {m : ℕ} (w : ℕ) (q : State m) :
    permnet61Plan w q = planUsing w rowPatterns (certified61.stages m) (permnet61Mask q) := by
  rw [permnet61Plan, cached61Mask_eq]

theorem permnet61Plan_length {m w : ℕ} (hw : 0 < w) (q : State m) :
    (permnet61Plan w q).length ≤ 61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) := by
  rw [permnet61Plan_eq]
  have h := planUsing_length_le (certified61.stages m) w hw (permnet61Mask q) 30 48 2
    (certified61.stages_cost m) rowPatterns rowPatterns_perm
  rw [certified61.stages_length] at h
  have hlen : certified61.templates.length = 61 := physical61Templates_length
  rwa [hlen] at h

/-- The plan solves all off-diagonal center orbits and preserves the
exceptional stickers from preprocessing. -/
theorem permnet61Plan_correct {m w : ℕ} (scramble : List (Move m)) (p : Sticker m) :
    ((∃ i : Fin m, OneDepth i.succ p) →
      execute (permnet61Plan w (execute scramble solved)) (execute scramble solved) p =
        execute scramble solved p) ∧
    ((∃ (i j : Fin m) (k : Fin 24), i ≠ j ∧ speffz i.succ j.succ k = p) →
      execute (permnet61Plan w (execute scramble solved)) (execute scramble solved) p = solved p) := by
  rw [permnet61Plan_eq]
  constructor
  · rintro ⟨i, hi⟩
    have h := correctedPlanUsing_fixes certified61 i w rowPatterns (permnet61Mask (execute scramble solved)) p hi
    have hf := (Equiv.symm_apply_eq (eval permutation
      (planUsing w rowPatterns (certified61.stages m) (permnet61Mask (execute scramble solved))))).mpr h.symm
    exact congrArg (execute scramble solved) hf
  · rintro ⟨i, j, k, hij, rfl⟩
    have h := execute_planUsing (certified61.stages m) w (permnet61Mask (execute scramble solved))
      (execute scramble solved) i j rowPatterns rowPatterns_perm
    rw [permnet61Mask_correct] at h
    simp only [centerGrid, hij, ite_false, Option.some.injEq] at h
    exact faceIndex_injective (congrFun h k)

end Rubik.Cube
