module

public import Rubik.OddHTMCoverView
import Mathlib.Tactic

/-! The symmetries that keep the vertical axis form a group. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem identity_mem_axialSymmetries : (1 : PositionPerm) ∈ axialSymmetries := by
  apply List.mem_filter.mpr
  refine ⟨?_, by decide +kernel⟩
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨[], by simp [orientations], by simp [rotation]⟩)

theorem axialSymmetries_ne_nil : axialSymmetries ≠ [] :=
  List.ne_nil_of_mem identity_mem_axialSymmetries

private def axialAt (i : Fin 16) : PositionPerm :=
  axialSymmetries[i.val]'(by simpa only [axialSymmetries_length] using i.isLt)

/-- The index of each product is recorded in a four-bit field. -/
private def axialProducts : Vector Nat 16 := #v[
  0xfedcba9876543210, 0xacbedf8924365701, 0x9df8cbea15704362, 0xef9a8cdb67120453,
  0xd9eba8fc51632074, 0xca8f9ebd42071635, 0xb8cdf9ae30457126, 0x8ba9edcf03216547,
  0x67523410efdabc98, 0x42375601cabfde89, 0x51734062d9fbc8ea, 0x76140253fe9c8adb,
  0x156023749de8abfc, 0x24061735ac8e9fbd, 0x034175268bc9fdae, 0x30256147b8ade9cf
]

private def axialProduct (i j : Fin 16) : Fin 16 :=
  Fin.ofNat 16 ((axialProducts[i.val] >>> (4 * j.val)) % 16)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem axialProduct_check (i : Fin 16) :
    ((List.finRange 16).all fun j =>
      stickerSignature (axialAt (axialProduct i j)) == stickerSignature (axialAt i * axialAt j)) = true := by
  fin_cases i <;> decide +kernel

private theorem axialAt_mul (i j : Fin 16) :
    axialAt (axialProduct i j) = axialAt i * axialAt j :=
  stickerSignature_inj
    (beq_iff_eq.mp (List.all_eq_true.mp (axialProduct_check i) j (List.mem_finRange j)))

theorem axialSymmetries_mul {a b : PositionPerm} (ha : a ∈ axialSymmetries)
    (hb : b ∈ axialSymmetries) : a * b ∈ axialSymmetries := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  let x : Fin 16 := ⟨i, axialSymmetries_length ▸ hi⟩
  let y : Fin 16 := ⟨j, axialSymmetries_length ▸ hj⟩
  change axialAt x * axialAt y ∈ axialSymmetries
  rw [← axialAt_mul]
  exact List.getElem_mem _

private theorem axialAt_zero : axialAt 0 = 1 := by
  apply stickerSignature_inj
  apply beq_iff_eq.mp
  decide +kernel

private theorem inverse_index (i : Fin 16) :
    ((List.finRange 16).any fun j => axialProduct i j == 0) = true := by
  fin_cases i <;> decide +kernel

theorem axialSymmetries_inv {s : PositionPerm} (hs : s ∈ axialSymmetries) :
    s⁻¹ ∈ axialSymmetries := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  let x : Fin 16 := ⟨i, axialSymmetries_length ▸ hi⟩
  change (axialAt x)⁻¹ ∈ axialSymmetries
  obtain ⟨j, _, h⟩ := List.any_eq_true.mp (inverse_index x)
  have he : axialAt x * axialAt j = 1 := by
    rw [← axialAt_mul, beq_iff_eq.mp h, axialAt_zero]
  rw [← eq_inv_of_mul_eq_one_right he]
  exact List.getElem_mem _

end Rubik.Cube.Odd.HTM
