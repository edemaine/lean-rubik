module

public import Rubik.CornerTables
import Mathlib.Tactic

/-! Compose the checked orientation and permutation paths to solve the corners. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

theorem follow_cornerOrient (word : List (Move 0)) (s : BitVec 24) :
    follow cornerOrientStep word s = cornerOrient (eval cornerTurn word) s := by
  induction word generalizing s with
  | nil => simp [follow, cornerOrient_one]
  | cons t ts ih =>
    change follow cornerOrientStep ts (cornerOrientStep t s) = _
    rw [ih, eval_cons, cornerOrient_mul]
    rfl

theorem follow_cornerPerm (word : List (Move 0)) (ms : List (Fin 24)) :
    follow cornerPermStep word ms = ms.map (fun i => eval cornerTurn word i) := by
  induction word generalizing ms with
  | nil => simp [follow]
  | cons t ts ih =>
    change follow cornerPermStep ts (cornerPermStep t ms) = _
    rw [ih, eval_cons]
    simp only [cornerPermStep, List.map_map]
    rfl

private theorem mem_markers_of_oriented (p : Perm (Fin 24))
    (hp : cornerOrient p cornerMarkerMask = cornerMarkerMask) (i : Fin 24) :
    p i ∈ cornerMarkers ↔ i ∈ cornerMarkers := by
  have h := congrArg (fun s : BitVec 24 => s.getLsbD (p i).val) hp
  change (cornerOrient p cornerMarkerMask).getLsbD (p i).val =
    cornerMarkerMask.getLsbD (p i).val at h
  unfold cornerOrient at h
  rw [getLsbD_pack, Equiv.symm_apply_apply] at h
  unfold cornerMarkerMask at h
  rw [getLsbD_pack, getLsbD_pack] at h
  simp only [cornerMarkers_mem]
  constructor
  · intro hp'
    exact beq_iff_eq.mp (h.trans (beq_iff_eq.mpr hp'))
  · intro hi
    exact beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr hi))

/-- The corner orientation phase takes at most six turns, and the permutation
phase takes at most thirteen turns in the slice-turn metric. -/
theorem corner_reference_solve (word : List (Move 0)) :
    ∃ u : List (Move 0), u.length ≤ 19 ∧ eval cornerTurn (word ++ u) = 1 := by
  obtain ⟨orientFix, hlen, hfix⟩ := cornerOrientation_fix word
  let orientedWord := word ++ orientFix
  let p := eval cornerTurn orientedWord
  have hp : cornerOrient p cornerMarkerMask = cornerMarkerMask := hfix
  have hp' (i : Fin 24) := mem_markers_of_oriented p hp i
  obtain ⟨permFix, hpl, hpp⟩ := cornerPermutation_fix p hp'
  refine ⟨orientFix ++ permFix, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [← List.append_assoc]
    apply corner_fixed_of_markers
    intro i hi
    change eval cornerTurn (orientedWord ++ permFix) i = i
    rw [eval_append, Equiv.Perm.mul_apply]
    exact hpp i hi

end Rubik.Cube
