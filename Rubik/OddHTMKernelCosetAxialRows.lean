module

public import Rubik.OddHTMKernelCosetRows
public import Rubik.OddHTMKernelPackedCornerRankData
public import Rubik.OddHTMRoutedPhaseOrbitRows
import Mathlib.Tactic

/-! Transfer a complete corner row across an axial symmetry that fixes its coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

/-- The corner rank after conjugating a coset position and expressing it relative to the original base. -/
def cosetAxialCornerPull (a : Fin 16) (adjustment : preservedPhase) (corner : Fin 40320) : Fin 40320 :=
  (step adjustment (orbitCornerPull a false corner, 0, 0)).1

theorem CosetRowSound.full_coset_axial {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    (a : Fin 16) (adjustment : preservedPhase)
    (sameCoset : base * adjustment.val = (axialSlot a).val⁻¹ * base * (axialSlot a).val)
    (row : CosetRowSound base budget (cosetAxialCornerPull a adjustment corner) physicalBits) :
    CosetRowSound base budget corner physicalBits := by
  intro q hq _
  let image := adjustment * phaseRowOrbit a false q
  have hcorner : (PairedPhaseTwo.coords image).1 = cosetAxialCornerPull a adjustment corner := by
    have h := phaseRowOrbit_corner a false q
    rw [hq] at h
    change (PairedPhaseTwo.coords (adjustment * phaseRowOrbit a false q)).1 = _
    rw [← step_correct]
    change (permIndex 8) (corners adjustment * (permIndex 8).symm (PairedPhaseTwo.coords (phaseRowOrbit a false q)).1) = _
    rw [h]
    rfl
  have solved : SolvedBy budget (base * image.val) := by
    simpa only [inv_inv, Subgroup.coe_inv] using
      (row image hcorner (physicalBits_marked _ _)).2
  let s := (axialSlot a).val
  have imageEq : base * image.val = s⁻¹ * (base * q.val) * s := by
    change base * (adjustment.val * (s⁻¹ * q.val * s)) = _
    rw [← mul_assoc, sameCoset]
    change (s⁻¹ * base * s) * (s⁻¹ * q.val * s) = _
    group
  have hs : s ∈ symmetries := List.mem_of_mem_filter (axialSlot a).property
  rw [imageEq] at solved
  have original := solvedBy_conjugate hs solved
  rw [show s * (s⁻¹ * (base * q.val) * s) * s⁻¹ = base * q.val by group] at original
  exact ⟨(q⁻¹).property.2, by simpa only [inv_inv, Subgroup.coe_inv] using original⟩

/-- Check the corner image with the certified packed ranks. -/
def checkCosetAxialCorner (a : Fin 16) (adjustment : Vector (Fin 8) 8)
    (source target : Fin 40320) : Bool :=
  let start := packedCornerRank recordedCornerRankTable source
  let finish := packedCornerRank recordedCornerRankTable target
  (List.finRange 8).all fun i =>
    let j := axialImage a false i
    let k := Fin.ofNat 8 (packedCornerImageAt start j)
    let pulled := axialImage a true k
    adjustment[pulled.val].val == packedCornerImageAt finish i

private theorem packedCosetCornerImage (rank : Fin 40320) (i : Fin 8) :
    packedCornerImageAt (packedCornerRank recordedCornerRankTable rank) i =
      ((permIndex 8).symm rank i).val := by
  rw [packedCornerRank_image recordedCornerRankTable_checked, unrankImageAt_eq]
  let rank8 : Fin (Nat.factorial 8) := rank
  change (unrankImages 8 rank8.val)[i.val] = ((permIndex 8).symm rank8 i).val
  rw [unrankImages_correct 8 rank8]
  simp only [Vector.getElem_ofFn, Fin.eta]

theorem checkCosetAxialCorner_sound {a : Fin 16} {adjustment : preservedPhase} {images : Vector (Fin 8) 8}
    {source target : Fin 40320} (correct : ∀ i : Fin 8, images[i.val] = corners adjustment i)
    (checked : checkCosetAxialCorner a images source target = true) :
    cosetAxialCornerPull a adjustment source = target := by
  have hperm : corners adjustment * ((indexedAxialPerm a)⁻¹ * (permIndex 8).symm source * indexedAxialPerm a) =
      (permIndex 8).symm target := by
    apply Equiv.ext
    intro i
    change corners adjustment (axialImage a true ((permIndex 8).symm source (axialImage a false i))) =
      (permIndex 8).symm target i
    have h := List.all_eq_true.mp checked i (List.mem_finRange i)
    simp only [packedCosetCornerImage, Fin.ofNat_val_eq_self, correct] at h
    exact Fin.ext (beq_iff_eq.mp h)
  change (permIndex 8) (corners adjustment * (permIndex 8).symm (orbitCornerPull a false source)) = target
  rw [orbitCornerPull]
  simp only [Bool.false_eq_true, ite_false, Equiv.symm_apply_apply, hperm]
  exact (permIndex 8).apply_symm_apply target

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
