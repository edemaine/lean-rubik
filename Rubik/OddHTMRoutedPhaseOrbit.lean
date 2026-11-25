module

public import Rubik.OddHTMRoutedPhaseSymmetry
public import Rubik.OddHTMVectorRank
import Mathlib.Tactic

/-! Check the small corner action of each axial symmetry once, so the
orbit certificate can replay it using only the eight corner indices. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def axialAt (i : Fin 16) : PositionPerm :=
  axialSymmetries[i.val]'(by simpa only [axialSymmetries_length] using i.isLt)

theorem axialAt_mem (i : Fin 16) : axialAt i ∈ axialSymmetries :=
  List.getElem_mem _

def axialImages : Array (Array (Fin 8) × Array (Fin 8)) := #[
  (#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 6, 7]),
  (#[3, 2, 1, 0, 7, 6, 5, 4], #[3, 2, 1, 0, 7, 6, 5, 4]),
  (#[1, 5, 3, 7, 0, 4, 2, 6], #[4, 0, 6, 2, 5, 1, 7, 3]),
  (#[5, 4, 7, 6, 1, 0, 3, 2], #[5, 4, 7, 6, 1, 0, 3, 2]),
  (#[4, 0, 6, 2, 5, 1, 7, 3], #[1, 5, 3, 7, 0, 4, 2, 6]),
  (#[6, 7, 4, 5, 2, 3, 0, 1], #[6, 7, 4, 5, 2, 3, 0, 1]),
  (#[7, 3, 5, 1, 6, 2, 4, 0], #[7, 3, 5, 1, 6, 2, 4, 0]),
  (#[2, 6, 0, 4, 3, 7, 1, 5], #[2, 6, 0, 4, 3, 7, 1, 5]),
  (#[4, 5, 6, 7, 0, 1, 2, 3], #[4, 5, 6, 7, 0, 1, 2, 3]),
  (#[7, 6, 5, 4, 3, 2, 1, 0], #[7, 6, 5, 4, 3, 2, 1, 0]),
  (#[0, 4, 2, 6, 1, 5, 3, 7], #[0, 4, 2, 6, 1, 5, 3, 7]),
  (#[1, 0, 3, 2, 5, 4, 7, 6], #[1, 0, 3, 2, 5, 4, 7, 6]),
  (#[5, 1, 7, 3, 4, 0, 6, 2], #[5, 1, 7, 3, 4, 0, 6, 2]),
  (#[2, 3, 0, 1, 6, 7, 4, 5], #[2, 3, 0, 1, 6, 7, 4, 5]),
  (#[6, 2, 4, 0, 7, 3, 5, 1], #[3, 7, 1, 5, 2, 6, 0, 4]),
  (#[3, 7, 1, 5, 2, 6, 0, 4], #[6, 2, 4, 0, 7, 3, 5, 1])
]

def axialImage (a : Fin 16) (backward : Bool) (i : Fin 8) : Fin 8 :=
  let row := axialImages[a.val]!
  (if backward then row.2 else row.1)[i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem axialImages_checked :
    ((List.finRange 16).all fun a =>
      (List.finRange 8).all fun i =>
        let p := axialCornerPerm (axialAt a) (axialAt_mem a)
        (axialImage a false i == p i) && (axialImage a true i == p.symm i)) = true := by
  decide +kernel

theorem axialImage_correct (a : Fin 16) (i : Fin 8) :
    let p := axialCornerPerm (axialAt a) (axialAt_mem a)
    axialImage a false i = p i ∧ axialImage a true i = p.symm i := by
  have ha := List.all_eq_true.mp axialImages_checked a (List.mem_finRange a)
  have hi := List.all_eq_true.mp ha i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, beq_iff_eq] using hi

def indexedAxialPerm (a : Fin 16) : Equiv.Perm (Fin 8) where
  toFun := axialImage a false
  invFun := axialImage a true
  left_inv i := by rw [(axialImage_correct a i).1, (axialImage_correct a _).2,
    Equiv.symm_apply_apply]
  right_inv i := by rw [(axialImage_correct a i).2, (axialImage_correct a _).1,
    Equiv.apply_symm_apply]

theorem indexedAxialPerm_correct (a : Fin 16) :
    indexedAxialPerm a = axialCornerPerm (axialAt a) (axialAt_mem a) :=
  Equiv.ext fun i => (axialImage_correct a i).1

def orbitCornerPull (a : Fin 16) (invert : Bool) (c : Fin 40320) : Fin 40320 :=
  let p := (permIndex 8).symm c
  let s := indexedAxialPerm a
  (permIndex 8) (s⁻¹ * (if invert then p⁻¹ else p) * s)

theorem RowSound.full_orbit {r : Nat} {c : Fin 40320} (a : Fin 16) (invert : Bool)
    (row : RowSound r (orbitCornerPull a invert c) physicalBits) :
    RowSound r c physicalBits := by
  cases invert
  · apply RowSound.full_axial (axialAt_mem a)
    simpa only [orbitCornerPull, Bool.false_eq_true, ite_false, indexedAxialPerm_correct,
      axialCornerPull] using row
  · apply RowSound.full_inverse
    apply RowSound.full_axial (axialAt_mem a)
    simpa only [orbitCornerPull, ite_true, indexedAxialPerm_correct, axialCornerPull,
      inverseCornerPull, Equiv.symm_apply_apply] using row

/-- Check the equation between two corner permutations by their eight
images. In the inverse case the equivalent equation uses forward images
on both sides. -/
def checkOrbitCorner (a : Fin 16) (invert : Bool) (c target : Fin 40320) : Bool :=
  let source := unrankImages 8 c.val
  let dest := unrankImages 8 target.val
  (List.finRange 8).all fun j =>
    let image := axialImage a false j
    let out := axialImage a false (Fin.ofNat 8 dest[j.val])
    if invert then source[out.val] == image.val
    else source[image.val] == out.val

theorem checkOrbitCorner_sound {a : Fin 16} {invert : Bool} {c target : Fin 40320}
    (h : checkOrbitCorner a invert c target = true) :
    orbitCornerPull a invert c = target := by
  let s := indexedAxialPerm a
  let p := (permIndex 8).symm c
  let q := (permIndex 8).symm target
  have he (j : Fin 8) :
      (if invert then ((p * s * q) j).val == (s j).val
       else ((p * s) j).val == ((s * q) j).val) = true := by
    have hh := List.all_eq_true.mp h j (List.mem_finRange j)
    simp only [unrankImages_correct 8 c, unrankImages_correct 8 target,
      Vector.getElem_ofFn, Fin.eta, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at hh
    simpa only [Equiv.Perm.mul_apply, s, p, q, indexedAxialPerm, Equiv.coe_fn_mk] using hh
  have hp : (s⁻¹ * (if invert then p⁻¹ else p) * s) = q := by
    cases invert
    · have hmul : p * s = s * q := Equiv.ext fun j =>
        Fin.ext (beq_iff_eq.mp (he j))
      simp only [Bool.false_eq_true, ite_false, mul_assoc, hmul, inv_mul_cancel_left]
    · have hmul : p * s * q = s := Equiv.ext fun j =>
        Fin.ext (beq_iff_eq.mp (he j))
      simp only [ite_true]
      calc
        s⁻¹ * p⁻¹ * s = s⁻¹ * p⁻¹ * (p * s * q) := by rw [hmul]
        _ = q := by group
  change (permIndex 8) (s⁻¹ * (if invert then p⁻¹ else p) * s) = target
  rw [hp]
  exact (permIndex 8).apply_symm_apply target

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
