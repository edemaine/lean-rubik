module

public import Rubik.OddHTMKernelCosetRows
public import Rubik.OddHTMKernelPhase17Orbit
public import Rubik.OddHTMKernelPhase17ExceptionImages
import Mathlib.Tactic

/-! A symmetry that stabilizes a phase-one coset transports an entire certified row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

def routedPhaseWord (w : List (Fin 10)) : preservedPhase := (w.map recordedInverse).prod

def routedPhaseCodes (w : List (Fin 10)) : List (Fin 18) :=
  w.reverse.map fun i => inverseCode recordedTurnCodes[i.val]

private theorem routedCode_action (i : Fin 10) :
    action (turnAt (inverseCode recordedTurnCodes[i.val])) = (recordedInverse i).val := by
  have e : turnAt (inverseCode recordedTurnCodes[i.val]) = inverseTurn (recordedTurn i) := by
    fin_cases i <;> decide +kernel
  rw [e, inverseTurn_action]
  rfl

theorem routedPhaseCodes_eval (w : List (Fin 10)) :
    eval action ((routedPhaseCodes w).map turnAt) = (routedPhaseWord w).val := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have codes : routedPhaseCodes (i :: w) = routedPhaseCodes w ++ [inverseCode recordedTurnCodes[i.val]] := by
      simp only [routedPhaseCodes, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [codes, List.map_append, List.map_singleton, eval_append, eval_singleton, routedCode_action, ih]
    rfl

def packedEffect (w : List (Fin 18)) : Nat := routedWordImages w.length (encodeWord w)

theorem packedEffect_correct (w : List (Fin 18)) (i : Fin 54) :
    stickerAt (imageAt (packedEffect w) i) = eval action (w.map turnAt) (stickerAt i) := by
  have packed := routedWordImages_spec w.length (encodeWord w)
  rw [decodeWord_encode] at packed
  exact (congrArg stickerAt (packed.image_eq i)).trans (word_matches w i)

private theorem eval_eq_of_packedEffect_eq {u v : List (Fin 18)} (same : packedEffect u = packedEffect v) :
    eval action (u.map turnAt) = eval action (v.map turnAt) := by
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := stickerAt_surjective x
  rw [← packedEffect_correct, ← packedEffect_correct, same]

def checkRoutedEntry (base entry : List (Fin 18)) (shift : List (Fin 10)) : Bool :=
  packedEffect (base ++ entry) == packedEffect (routedPhaseCodes shift)

theorem checkRoutedEntry_sound {base entry : List (Fin 18)} {shift : List (Fin 10)}
    (checked : checkRoutedEntry base entry shift = true) :
    CosetHit (eval action (base.map turnAt)) entry.length (routedPhaseWord shift).val := by
  have h := eval_eq_of_packedEffect_eq (beq_iff_eq.mp checked)
  rw [List.map_append, eval_append, routedPhaseCodes_eval] at h
  apply cosetHit_iff.mpr
  exact ⟨(routedPhaseWord shift).property.2, entry.map turnAt, by simp, h⟩

def checkCosetAdjustment (base : List (Fin 18)) (symmetry : Nat) (adjustment : List (Fin 10)) : Bool :=
  checkConjugateImages (packedEffect base) (packedEffect (routedPhaseCodes adjustment ++ base)) symmetry

theorem checkCosetAdjustment_sound {base : List (Fin 18)} {code : Nat} {s : AxialSymmetry}
    {adjustment : List (Fin 10)} (hs : ∀ i : Fin 54, stickerAt (imageAt code i) = s.val (stickerAt i))
    (checked : checkCosetAdjustment base code adjustment = true) :
    eval action (base.map turnAt) * (routedPhaseWord adjustment).val =
      s.val⁻¹ * eval action (base.map turnAt) * s.val := by
  have commute : eval action (base.map turnAt) * s.val =
      s.val * eval action ((routedPhaseCodes adjustment ++ base).map turnAt) := by
    apply Equiv.ext
    intro x
    obtain ⟨i, rfl⟩ := stickerAt_surjective x
    have he := congrArg stickerAt (beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i)))
    simpa only [packedEffect_correct, hs, Equiv.Perm.mul_apply] using he
  rw [List.map_append, eval_append, routedPhaseCodes_eval] at commute
  rw [mul_assoc, commute, inv_mul_cancel_left]

def cosetCornerImage (s : AxialSymmetry) (adjustment : preservedPhase) (c : Fin 40320) : Fin 40320 :=
  (step adjustment (axialCornerPull s.val s.property c, 0, 0)).1

def routedCornerImage (shift : List (Fin 10)) (corner : Fin 40320) : Fin 40320 :=
  (RowPull.ofMoves shift).corner corner

theorem routedCornerImage_correct (shift : List (Fin 10)) (corner : Fin 40320) :
    routedCornerImage shift corner = (step (routedPhaseWord shift) (corner, 0, 0)).1 :=
  (RowPull.ofMoves_valid shift).corner (corner, 0, 0)

def checkCosetCornerImage (axis : Fin 16) (adjustment : List (Fin 10))
    (corner conjugated target : Fin 40320) : Bool :=
  checkOrbitCorner axis false corner conjugated && (routedCornerImage adjustment conjugated == target)

theorem checkCosetCornerImage_sound {axis : Fin 16} {adjustment : List (Fin 10)}
    {corner conjugated target : Fin 40320}
    (checked : checkCosetCornerImage axis adjustment corner conjugated target = true) :
    cosetCornerImage (axialSlot axis) (routedPhaseWord adjustment) corner = target := by
  obtain ⟨symmetry, shift⟩ := Bool.and_eq_true_iff.mp checked
  have orbit := checkOrbitCorner_sound symmetry
  have same : (axialSlot axis).val = axialAt axis := rfl
  have conj : axialCornerPull (axialSlot axis).val (axialSlot axis).property corner = conjugated := by
    simpa only [same, orbitCornerPull, Bool.false_eq_true, ite_false, indexedAxialPerm_correct, axialCornerPull] using orbit
  rw [cosetCornerImage, conj, ← routedCornerImage_correct]
  exact beq_iff_eq.mp shift

theorem CosetRowSound.of_corner_path {base : PositionPerm} {budget depth radius : Nat}
    {shift : List (Fin 10)} {c mapped representative seed : Fin 40320} {axis : Fin 16} {invert : Bool}
    {path : List (Fin 10 × Bool)}
    (entry : CosetHit base depth (routedPhaseWord shift).val)
    (translate : routedCornerImage shift c = mapped)
    (symmetry : checkOrbitCorner axis invert mapped representative = true)
    (route : pullCornerPath path representative = seed)
    (fit : depth + (radius + path.length) ≤ budget)
    (row : RowSound radius seed physicalBits) : CosetRowSound base budget c physicalBits := by
  have full := RowSound.full_corner_steps row path route
  have back := RowSound.full_orbit axis invert ((checkOrbitCorner_sound symmetry).symm ▸ full)
  rw [routedCornerImage_correct] at translate
  exact (RowSound.translated_full entry (translate.symm ▸ back)).mono fit

private theorem conjugateCorners (s : AxialSymmetry) (g : preservedPhase) :
    corners (axialConjugate s g) = (axialCornerPerm s.val s.property)⁻¹ * corners g *
      axialCornerPerm s.val s.property := by
  apply Equiv.ext
  intro i
  have inv (p : Equiv.Perm (Mark 3 .y)) (j : Fin 8) :
      (phaseCornerIndex.permCongr p)⁻¹ j =
        phaseCornerIndex (p.symm (phaseCornerIndex.symm j)) := rfl
  simp only [axialCornerPerm, Equiv.Perm.mul_apply, markedAction, MonoidHom.coe_mk,
    OneHom.coe_mk, inv, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem CosetRowSound.full_axial {base : PositionPerm} {budget : Nat} {c : Fin 40320}
    (s : AxialSymmetry) (adjustment : preservedPhase)
    (rel : base * adjustment.val = s.val⁻¹ * base * s.val)
    (row : CosetRowSound base budget (cosetCornerImage s adjustment c) physicalBits) :
    CosetRowSound base budget c physicalBits := by
  intro g corner _
  let target := adjustment * axialConjugate s g
  have hq : (PairedPhaseTwo.coords target).1 = cosetCornerImage s adjustment c := by
    change (PairedPhaseTwo.coords (adjustment * axialConjugate s g)).1 = _
    rw [← step_correct]
    have hcorner : (PairedPhaseTwo.coords (axialConjugate s g)).1 = axialCornerPull s.val s.property c := by
      change (permIndex 8) (corners (axialConjugate s g)) = _
      have hg : corners g = (permIndex 8).symm c := ((permIndex 8).symm_apply_eq.mpr corner.symm).symm
      rw [conjugateCorners, hg]
      rfl
    simp only [step, hcorner, cosetCornerImage]
    rfl
  have hit := row target hq (physicalBits_marked _ _)
  have solved : SolvedBy budget (base * target.val) := by
    simpa only [Subgroup.coe_inv, inv_inv] using hit.2
  have equation : base * target.val = s.val⁻¹ * (base * g.val) * s.val := by
    change base * (adjustment.val * (s.val⁻¹ * g.val * s.val)) = s.val⁻¹ * (base * g.val) * s.val
    rw [← mul_assoc, rel]
    group
  rw [equation] at solved
  have result := solvedBy_conjugate (List.mem_of_mem_filter s.property) solved
  rw [show s.val * (s.val⁻¹ * (base * g.val) * s.val) * s.val⁻¹ = base * g.val by group] at result
  exact ⟨(g⁻¹).property.2, by simpa only [Subgroup.coe_inv, inv_inv] using result⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
