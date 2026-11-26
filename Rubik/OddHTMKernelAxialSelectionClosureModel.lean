module

public import Rubik.OddHTMKernelFastRosterHints
import Mathlib.Tactic

/-! Certify a bitmap containing every axial image of the selected edge cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def orbitGeneratorSlots : Vector (Fin 16) 3 := #v[1, 2, 10]

def orbitGeneratorSlot (i : Fin 3) : Fin 16 := orbitGeneratorSlots[i.val]

def orbitGeneratorWords : Vector (List (Fin 3)) 16 := #v[
  [], [0], [1], [1, 1], [0, 1, 0], [0, 1, 1], [1, 0], [0, 1],
  [2, 1], [0, 2, 1], [2], [1, 2], [0, 2, 0], [0, 1, 2], [2, 0], [0, 2]
]

def orbitGeneratorProduct (word : List (Fin 3)) : PositionPerm :=
  (word.map fun i => (axialSlot (orbitGeneratorSlot i)).val).prod

private theorem orbitGeneratorProduct_mem (word : List (Fin 3)) :
    orbitGeneratorProduct word ∈ axialSymmetries := by
  induction word with
  | nil => exact identity_mem_axialSymmetries
  | cons a tail ih => exact axialSymmetries_mul (axialSlot (orbitGeneratorSlot a)).property ih

private theorem orbitGeneratorProduct_eq (slot : Fin 16) :
    orbitGeneratorProduct orbitGeneratorWords[slot.val] = (axialSlot slot).val := by
  fin_cases slot <;> decide +kernel

def orbitRouteBounded (route : List BitRouteStage) : Bool :=
  route.all fun step => step.valid && decide (step.lower <<< step.distance < 2 ^ 4096)

def checkOrbitRouteSlice (routes : Fin 3 → List BitRouteStage) (i : Fin 3) (block : Fin 64) : Bool :=
  (List.finRange 64).all fun index =>
    let mask := 64 * block.val + index.val
    routeIndex (routes i) mask == (fastAxialShuffle (orbitGeneratorSlot i) (BitVec.ofNat 12 mask)).toNat

private theorem orbitRouteIndex_eq {routes : Fin 3 → List BitRouteStage}
    (checked : ∀ i block, checkOrbitRouteSlice routes i block = true) (i : Fin 3) (mask : EdgeMask) :
    routeIndex (routes i) mask.toNat = (fastAxialShuffle (orbitGeneratorSlot i) mask).toNat := by
  let block : Fin 64 := ⟨mask.toNat / 64, by have := mask.isLt; omega⟩
  let index : Fin 64 := ⟨mask.toNat % 64, Nat.mod_lt _ (by decide)⟩
  have decoded : 64 * block.val + index.val = mask.toNat := Nat.div_add_mod _ _
  have original : BitVec.ofNat 12 mask.toNat = mask := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask.isLt]
  have ok := beq_iff_eq.mp (List.all_eq_true.mp (checked i block) index (List.mem_finRange index))
  simpa only [decoded, original] using ok

def orbitAdjustment (i : Fin 3) (middle : EdgeMask) : EdgeMask :=
  let slot := orbitGeneratorSlot i
  let record := axialRecords[slot.val]
  (if record.flipY then fastAxialShuffle slot middle else 0) ^^^ record.slotFlip

def pullOrbitRow (rows : EdgeMask → Nat) (routes : Fin 3 → List BitRouteStage)
    (i : Fin 3) (middle : EdgeMask) : Nat :=
  applyRowsRoute 4096 1 (routes i) (pullXor (orbitAdjustment i middle).toNat
    (rows (fastAxialShuffle (orbitGeneratorSlot i) middle)))

def orbitClosureSelected (rows : EdgeMask → Nat) (key : CoverKey) : Bool :=
  (rows key.1).testBit key.2.toNat

def checkOrbitClosureRow (rows : EdgeMask → Nat) (routes : Fin 3 → List BitRouteStage) (middle : EdgeMask) : Bool :=
  (rowAt 0 middle &&& rows middle == rowAt 0 middle) &&
    (List.finRange 3).all fun i => rows middle == pullOrbitRow rows routes i middle

private theorem orbitClosure_contains {rows : EdgeMask → Nat} {routes : Fin 3 → List BitRouteStage}
    (checked : ∀ m ∈ middleMasks, checkOrbitClosureRow rows routes m = true)
    {key : CoverKey} (middle : key.1 ∈ middleMasks) (hit : selected key = true) :
    orbitClosureSelected rows key = true := by
  have contained := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked key.1 middle)).1
  have bit := congrArg (fun rows : Nat => rows.testBit key.2.toNat) contained
  rw [Nat.testBit_and] at bit
  change (selected key && orbitClosureSelected rows key) = selected key at bit
  simpa only [hit, Bool.true_and] using bit

private theorem orbitClosure_generator {rows : EdgeMask → Nat} {routes : Fin 3 → List BitRouteStage}
    (bounded : ∀ g, orbitRouteBounded (routes g) = true)
    (routeChecked : ∀ g block, checkOrbitRouteSlice routes g block = true)
    (checked : ∀ m ∈ middleMasks, checkOrbitClosureRow rows routes m = true)
    (g : Fin 3) {key : CoverKey × TwistKey} (middle : key.1.1 ∈ middleMasks) :
    orbitClosureSelected rows key.1 =
      orbitClosureSelected rows (recordedAxialKey (orbitGeneratorSlot g) key).1 := by
  have equality := beq_iff_eq.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (checked key.1.1 middle)).2 g (List.mem_finRange g))
  have bounds (step : BitRouteStage) (used : step ∈ routes g) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (bounded g) step used)
  rw [← fastRecordedAxialKey_eq]
  unfold orbitClosureSelected
  rw [equality]
  unfold pullOrbitRow
  have pulled := applyRowsRoute_testBit 4096 1 (routes g)
    (fun _ used => (bounds _ used).1) (fun _ used => of_decide_eq_true (bounds _ used).2)
    (pullXor (orbitAdjustment g key.1.1).toNat (rows (fastAxialShuffle (orbitGeneratorSlot g) key.1.1)))
    0 key.1.2.toNat (by decide) key.1.2.isLt
  simp only [Nat.mul_zero, Nat.zero_add] at pulled
  rw [pulled, orbitRouteIndex_eq routeChecked]
  rw [pullXor_testBit _ _ _ (orbitAdjustment g key.1.1).isLt (fastAxialShuffle (orbitGeneratorSlot g) key.1.2).isLt,
    ← BitVec.toNat_xor]
  simp only [orbitAdjustment, fastRecordedAxialKey, BitVec.xor_assoc]

private theorem word_middleMask (w : List Turn) : (jobKey w).1.1 ∈ middleMasks := by
  rw [← validWordKey_unpack w]
  exact List.mem_toFinset.mp (validWordKey w).1.property

set_option maxHeartbeats 1000000 in
private theorem orbitClosure_product {rows : EdgeMask → Nat} {routes : Fin 3 → List BitRouteStage}
    (bounded : ∀ g, orbitRouteBounded (routes g) = true)
    (routeChecked : ∀ g block, checkOrbitRouteSlice routes g block = true)
    (checked : ∀ m ∈ middleMasks, checkOrbitClosureRow rows routes m = true)
    (generators : List (Fin 3)) (w : List Turn) :
    orbitClosureSelected rows (axialJobKey (orbitGeneratorProduct generators) (jobKey w).1 (jobKey w).2).1 =
      orbitClosureSelected rows (jobKey w).1 := by
  induction generators generalizing w with
  | nil =>
    change orbitClosureSelected rows (axialJobKey 1 (jobKey w).1 (jobKey w).2).1 = _
    exact congrArg (fun key : CoverKey × TwistKey => orbitClosureSelected rows key.1) (axialWordKey_one w)
  | cons g gs ih =>
    let axis := orbitGeneratorSlot g
    have ha := (axialSlot axis).property
    have hb := orbitGeneratorProduct_mem gs
    obtain ⟨v, _, image⟩ := exists_axialWord ha w
    change orbitClosureSelected rows
      (axialJobKey ((axialSlot axis).val * orbitGeneratorProduct gs) (jobKey w).1 (jobKey w).2).1 = _
    rw [← axialWordKey_mul w ha hb, ← image, ih v, image, ← recordedAxialKey_eq]
    exact (orbitClosure_generator bounded routeChecked checked g (word_middleMask w)).symm

theorem selected_axial_false_of_orbitClosure {rows : EdgeMask → Nat} {routes : Fin 3 → List BitRouteStage}
    (bounded : ∀ g, orbitRouteBounded (routes g) = true)
    (routeChecked : ∀ g block, checkOrbitRouteSlice routes g block = true)
    (checked : ∀ m ∈ middleMasks, checkOrbitClosureRow rows routes m = true)
    (w : List (Fin 18)) (empty : orbitClosureSelected rows (recordedWordKey w).1 = false) (axis : Fin 16) :
    selected (recordedAxialKey axis (recordedWordKey w)).1 = false := by
  rw [recordedWordKey_eq] at empty ⊢
  rw [recordedAxialKey_eq]
  obtain ⟨v, _, image⟩ := exists_axialWord (axialSlot axis).property (w.map turnAt)
  apply Bool.eq_false_iff.mpr
  intro hit
  have contained := orbitClosure_contains checked (word_middleMask v) (by simpa only [image] using hit)
  rw [image, ← orbitGeneratorProduct_eq axis,
    orbitClosure_product bounded routeChecked checked, empty] at contained
  cases contained


end Rubik.Cube.Odd.HTM.KernelCover
