module

public import Rubik.OddHTMRoutedPhaseImageRouteModel
import Mathlib.Tactic

/-! Check a single edge network for a complete axial and inversion route. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo Network

private theorem spreadSingleRow_lt {width : Nat} (positive : 0 < width) (mask : Nat) :
    spreadRows width 1 mask < 2 ^ width := by
  have power := Nat.one_lt_two_pow (Nat.ne_of_gt positive)
  rw [spreadRows, pow_one, Nat.div_self (by omega), Nat.mul_one]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem singleRowStage_above {width j : Nat} (positive : 0 < width) (above : width ≤ j)
    (stage : BitRouteStage) (bits : Nat) :
    (applyRowsStage width 1 stage bits).testBit j = bits.testBit j := by
  have clear (mask : Nat) : (spreadRows width 1 mask).testBit j = false :=
    Nat.testBit_eq_false_of_lt ((spreadSingleRow_lt positive mask).trans_le (Nat.pow_le_pow_right (by decide) above))
  simp only [applyRowsStage, Nat.testBit_xor, Nat.testBit_and, clear, Bool.and_false, Bool.xor_false]

private theorem singleRowRoute_above {width j : Nat} (positive : 0 < width) (above : width ≤ j)
    (stages : List BitRouteStage) (bits : Nat) :
    (applyRowsRoute width 1 stages bits).testBit j = bits.testBit j := by
  induction stages generalizing bits with
  | nil => rfl
  | cons stage rest ih =>
    simp only [applyRowsRoute, List.foldl_cons]
    rw [← applyRowsRoute, ih, singleRowStage_above positive above]

/-- Checking the same permutation suffices to replace a composed bitmap route. -/
theorem RawColumnRoute.apply_eq_of_valid {first second : RawColumnRoute}
    {pull : Fin 40320 → Fin 40320} (left : first.Valid pull) (right : second.Valid pull) (bits : Nat) :
    first.apply bits = second.apply bits := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < 40320
  · let e : Fin 40320 := ⟨j, inside⟩
    exact (first.apply_testBit left bits e).trans (second.apply_testBit right bits e).symm
  · unfold RawColumnRoute.apply
    rw [singleRowRoute_above (by decide) (Nat.le_of_not_gt inside),
      singleRowRoute_above (by decide) (Nat.le_of_not_gt inside)]

def orbitImageSource (forward : Vector (Fin 8) 8) (invert : Bool)
    (position label : Fin 8) : Fin 8 × Fin 8 :=
  if invert then conjugateImageSource forward label position
  else conjugateImageSource forward position label

theorem RawColumnRoute.valid_of_orbitImages {route : RawColumnRoute} {a : Fin 16}
    {invert : Bool} {forward : Vector (Fin 8) 8}
    (images : forward = Vector.ofFn (axialOuterEdgePerm a)) (stages : route.checkStages = true)
    (checked : route.checkImageAction edgeImagePlanes8 (orbitImageSource forward invert) = true) :
    route.Valid (orbitRawEdgePull a invert) := by
  cases invert
  · exact RawColumnRoute.valid_of_conjugateImages images stages checked
  · let s := axialOuterEdgePerm a
    apply RawColumnRoute.valid_of_imageAction (effect := fun p => s⁻¹ * p⁻¹ * s) edgeImagePlanes8_sound
      _ stages checked
    intro p j label
    simp only [orbitImageSource, ite_true, conjugateImageSource, images,
      Vector.getElem_ofFn, Fin.eta, Equiv.Perm.mul_apply]
    change s.symm (p.symm (s j)) = label ↔ p (s label) = s j
    rw [s.symm_apply_eq]
    exact p.symm_apply_eq.trans eq_comm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
