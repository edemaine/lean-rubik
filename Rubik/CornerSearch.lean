module

public import Rubik.CornerTables
import Mathlib.Tactic

/-! Compose the checked orientation and permutation paths to solve the corners. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

private theorem corner_path {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]
    (step : Move 0 → S → S) (root : S) (d : ℕ) (table : Std.HashMap S (List (Move 0)))
    (h : checkCornerPaths step root d table = true) (s : S) (hs : table[s]?.isSome = true) :
    ∃ w : List (Move 0), w.length ≤ d ∧ follow step w root = s := by
  cases hw : table[s]? with
  | none => simp [hw] at hs
  | some w =>
    have hm : (s, w) ∈ table.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hw
    have h' := List.all_eq_true.mp h (s, w) hm
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h'
    exact ⟨w, h'⟩

private theorem cornerOrient_one (s : BitVec 24) : cornerOrient 1 s = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (cornerOrient 1 s).getLsbD (⟨i, hi⟩ : Fin 24).val = _
  unfold cornerOrient
  rw [getLsbD_pack]
  rfl

private theorem cornerOrient_mul (p q : Perm (Fin 24)) (s : BitVec 24) :
    cornerOrient (p * q) s = cornerOrient p (cornerOrient q s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (cornerOrient (p * q) s).getLsbD (⟨i, hi⟩ : Fin 24).val =
    (cornerOrient p (cornerOrient q s)).getLsbD (⟨i, hi⟩ : Fin 24).val
  unfold cornerOrient
  rw [getLsbD_pack, getLsbD_pack, getLsbD_pack]
  rfl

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

theorem cornerTurn_inverse (t : Move 0) : cornerTurn (inverse t) = (cornerTurn t)⁻¹ := by
  apply Equiv.ext
  intro k
  change cornerTurn (inverse t) k = (cornerTurn t).symm k
  symm
  apply (Equiv.symm_apply_eq (cornerTurn t)).mpr
  symm
  apply cornerWires.injective
  rw [cornerTurn_action, cornerTurn_action, inverse_perm]
  exact (permutation t).apply_symm_apply _


private theorem orientation_path_exists (word : List (Move 0)) :
    ∃ u : List (Move 0), u.length ≤ 6 ∧
      cornerOrient (eval cornerTurn u) cornerMarkerMask =
        cornerOrient (eval cornerTurn word) cornerMarkerMask := by
  have hc := Bool.and_eq_true_iff.mp cornerOrientationPaths_closed
  have hnext (s : BitVec 24) (hs : cornerOrientationPaths[s]?.isSome = true) (t : Move 0) :
      cornerOrientationPaths[cornerOrientStep t s]?.isSome = true := by
    cases hw : cornerOrientationPaths[s]? with
    | none => simp [hw] at hs
    | some u =>
      have he : (s, u) ∈ cornerOrientationPaths.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hw
      exact List.all_eq_true.mp (List.all_eq_true.mp hc.2 _ he) t (cornerMoves_mem t)
  have hr (word : List (Move 0)) (s : BitVec 24) (hs : cornerOrientationPaths[s]?.isSome = true) :
      cornerOrientationPaths[follow cornerOrientStep word s]?.isSome = true := by
    induction word generalizing s with
    | nil => exact hs
    | cons t ts ih =>
      exact ih (cornerOrientStep t s) (hnext s hs t)
  let target := follow cornerOrientStep word cornerMarkerMask
  obtain ⟨u, hu, hu'⟩ := corner_path _ _ _ _ cornerOrientationPaths_valid target (hr word _ hc.1)
  exact ⟨u, hu, by simpa only [follow_cornerOrient, target] using hu'⟩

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
  obtain ⟨orientation, hlen, horient⟩ := orientation_path_exists word
  let orientFix := undo inverse orientation
  let orientedWord := word ++ orientFix
  let p := eval cornerTurn orientedWord
  have hp : cornerOrient p cornerMarkerMask = cornerMarkerMask := by
    unfold p orientedWord orientFix
    rw [eval_append, eval_undo _ _ cornerTurn_inverse, cornerOrient_mul, ← horient,
      ← cornerOrient_mul, inv_mul_cancel, cornerOrient_one]
  have hp' (i : Fin 24) := mem_markers_of_oriented p hp i
  let positions := cornerMarkers.map p
  have hperm : positions.Perm cornerMarkers := by
    apply (List.perm_ext_iff_of_nodup (cornerMarkers_nodup.map p.injective) cornerMarkers_nodup).mpr
    intro j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact (hp' i).mpr hi
    · intro hj
      refine List.mem_map.mpr ⟨p.symm j, ?_, p.apply_symm_apply j⟩
      exact (hp' (p.symm j)).mp (by simpa only [Equiv.apply_symm_apply] using hj)
  have hmem := List.mem_permutations.mpr hperm
  have hlookup := List.all_eq_true.mp cornerPermutationPaths_covers positions hmem
  obtain ⟨positionsWord, hpl, hpp⟩ :=
    corner_path _ _ _ _ cornerPermutationPaths_valid positions hlookup
  rw [follow_cornerPerm] at hpp
  let permFix := undo inverse positionsWord
  refine ⟨orientFix ++ permFix, ?_, ?_⟩
  · simp only [List.length_append, orientFix, permFix, undo_length]
    omega
  · rw [← List.append_assoc]
    apply corner_fixed_of_markers
    intro i hi
    change eval cornerTurn (orientedWord ++ permFix) i = i
    rw [eval_append, Equiv.Perm.mul_apply]
    have he : eval cornerTurn positionsWord i = p i := (List.map_inj_left.mp hpp) i hi
    rw [← he]
    dsimp only [permFix]
    rw [eval_undo _ _ cornerTurn_inverse]
    exact (eval cornerTurn positionsWord).symm_apply_apply i

end Rubik.Cube
