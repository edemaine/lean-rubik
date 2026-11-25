module

public import Rubik.OddHTMKernelCosetCornerCover
import Mathlib.Tactic

/-! Check an adjusted axial corner route by comparing its eight images. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Only the corner action of a coset adjustment is needed in its corner routes. -/
def cornerAdjustmentImages (adjustment : List (Fin 10)) : Vector (Fin 8) 8 :=
  let images := unrankImages 8 (routedCornerImage adjustment 0).val
  Vector.ofFn fun j => Fin.ofNat 8 images[j.val]

private theorem homeCorner_one : (permIndex 8).symm (0 : Fin 40320) = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

theorem cornerAdjustmentImages_spec (adjustment : List (Fin 10)) (j : Fin 8) :
    (cornerAdjustmentImages adjustment)[j.val] = corners (routedPhaseWord adjustment) j := by
  simp only [cornerAdjustmentImages, Vector.getElem_ofFn, routedCornerImage_correct, step,
    homeCorner_one, mul_one, unrankImages_perm, Fin.eta, Fin.ofNat_val_eq_self]

/-- Compare the conjugated input followed by the adjustment with the saved target. -/
def checkDirectCornerRoute (axis : Fin 16) (adjustment : Vector (Fin 8) 8)
    (corner target : Fin 40320) : Bool :=
  let source := unrankImages 8 corner.val
  let destination := unrankImages 8 target.val
  (List.finRange 8).all fun j =>
    let input := axialImage axis false j
    let image := Fin.ofNat 8 source[input.val]
    let conjugated := axialImage axis true image
    adjustment[conjugated.val] == Fin.ofNat 8 destination[j.val]

theorem checkDirectCornerRoute_sound {axis : Fin 16} {shift : List (Fin 10)}
    {adjustment : Vector (Fin 8) 8} {corner target : Fin 40320}
    (correct : ∀ i : Fin 8, adjustment[i.val] = corners (routedPhaseWord shift) i)
    (checked : checkDirectCornerRoute axis adjustment corner target = true) :
    cosetCornerImage (axialSlot axis) (routedPhaseWord shift) corner = target := by
  let s := indexedAxialPerm axis
  let p := (permIndex 8).symm corner
  let q := (permIndex 8).symm target
  have images : corners (routedPhaseWord shift) * (s⁻¹ * p * s) = q := by
    apply Equiv.ext
    intro j
    have h := List.all_eq_true.mp checked j (List.mem_finRange j)
    simp only [unrankImages_correct 8 corner, unrankImages_correct 8 target, Vector.getElem_ofFn,
      Fin.eta, Fin.ofNat_val_eq_self] at h
    change (adjustment[(s.symm (p (s j))).val] == q j) = true at h
    rw [correct _] at h
    exact beq_iff_eq.mp h
  have same : axialCornerPull (axialSlot axis).val (axialSlot axis).property corner =
      (permIndex 8) (s⁻¹ * p * s) := by
    rw [show s = axialCornerPerm (axialAt axis) (axialAt_mem axis) from indexedAxialPerm_correct axis]
    rfl
  rw [cosetCornerImage, same]
  change (permIndex 8) (corners (routedPhaseWord shift) * (permIndex 8).symm ((permIndex 8) (s⁻¹ * p * s))) = target
  rw [Equiv.symm_apply_apply, images]
  exact (permIndex 8).apply_symm_apply target

/-- Use a checked direct corner route to reuse a full coset row. -/
theorem CosetRowSound.full_direct_corner_route {base : PositionPerm} {budget : Nat}
    {axis : Fin 16} {shift : List (Fin 10)} {adjustment : Vector (Fin 8) 8}
    {corner target : Fin 40320}
    (rel : base * (routedPhaseWord shift).val = (axialSlot axis).val⁻¹ * base * (axialSlot axis).val)
    (correct : ∀ i : Fin 8, adjustment[i.val] = corners (routedPhaseWord shift) i)
    (checked : checkDirectCornerRoute axis adjustment corner target = true)
    (row : CosetRowSound base budget target physicalBits) : CosetRowSound base budget corner physicalBits := by
  apply CosetRowSound.full_axial _ _ rel
  rwa [checkDirectCornerRoute_sound correct checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
