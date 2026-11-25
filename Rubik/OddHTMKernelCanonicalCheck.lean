module

public import Rubik.OddHTMKernelRoster
public import Rubik.OddHTMKernelAxialRecords
import Mathlib.Tactic

/-! Check canonical keys using the saved axial actions and middle-edge masks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

/-- Apply an axial symmetry using its recorded action on the two phase-one coordinates. -/
def recordedAxialKey (i : Fin 16) (key : CoverKey × TwistKey) : CoverKey × TwistKey :=
  let r := axialRecords[i.val]
  (r.edge key.1.1 key.1.2, r.twist key.2)

theorem recordedAxialKey_eq (i : Fin 16) (key : CoverKey × TwistKey) :
    recordedAxialKey i key = axialJobKey (axialSlot i).val key.1 key.2 :=
  Prod.ext (axialRecord_edge_eq i _ _) (axialRecord_twist_eq i _)

/-- Use the recorded middle masks and the low eleven flip bits to compute a packed address. -/
def recordedJobAddress (key : CoverKey × TwistKey) : Nat :=
  (twistRank key.2).val + 2187 * (key.1.2.toNat % 2048 + 2048 * coverMiddleMasks.toList.idxOf key.1.1)

private theorem flipMask_idxOf (f : EdgeMask) (hf : f ∈ flipMasks) :
    flipMasks.idxOf f = f.toNat % 2048 := by
  change f ∈ (List.range 2048).map completeFlips at hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  have h := List.mem_range.mp hi
  rw [completeFlips_low h]
  have hi' : i < flipMasks.length := by simpa only [flipMasks_length] using h
  have he : flipMasks[i] = completeFlips i := by simp [flipMasks]
  rw [← he]
  exact flipMasks_nodup.idxOf_getElem i hi'

set_option maxRecDepth 8192 in
theorem recordedJobAddress_eq (key : ValidJobKey) :
    recordedJobAddress key.unpack = packedJobAddress key.unpack := by
  rw [← key.rank_val]
  change _ = (twistRank key.2.2).val +
    2187 * ((coverFlipRank key.2.1).val + 2048 * (coverMiddleRank key.1).val)
  simp only [recordedJobAddress, ValidJobKey.unpack, coverMiddleMasks_eq, coverFlipRank, coverMiddleRank,
    flipMask_idxOf key.2.1.val (List.mem_toFinset.mp key.2.1.property)]

/-- Check the selected bit and compare the key with its selected axial images. -/
def checkCanonical (key : CoverKey × TwistKey) : Bool :=
  selected key.1 && (List.finRange 16).all fun i =>
    let image := recordedAxialKey i key
    !selected image.1 || decide (recordedJobAddress key ≤ recordedJobAddress image)

set_option maxRecDepth 8192 in
theorem checkCanonical_word (w : List Turn) : checkCanonical (jobKey w) = true ↔ IsCanonical (jobKey w) := by
  have address (i : Fin 16) :
      recordedJobAddress (recordedAxialKey i (jobKey w)) =
        packedJobAddress (recordedAxialKey i (jobKey w)) := by
    let s := axialSlot i
    have hs := List.mem_of_mem_filter s.property
    obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv hs) w
    rw [inv_inv] at hu
    have he := congrArg EdgePattern.coverKey (reorientEdgePattern_word s.val hs w u hu)
    have key : axialJobKey (axialSlot i).val (jobKey w).1 (jobKey w).2 = jobKey u :=
      axialJobKey_word s.val s.property w u he hu
    rw [recordedAxialKey_eq, key]
    simpa only [validWordKey_unpack] using recordedJobAddress_eq (validWordKey u)
  have self : recordedJobAddress (jobKey w) = packedJobAddress (jobKey w) := by
    simpa only [validWordKey_unpack] using recordedJobAddress_eq (validWordKey w)
  simp only [checkCanonical, IsCanonical, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨selectedBase, checked⟩
    refine ⟨selectedBase, ?_⟩
    intro s hs selectedImage
    obtain ⟨i, hi⟩ := axialSlot_surjective ⟨s, hs⟩
    have key : recordedAxialKey i (jobKey w) = axialJobKey s (jobKey w).1 (jobKey w).2 := by
      rw [recordedAxialKey_eq, hi]
    have test := checked i
    rw [self, address i, key, selectedImage] at test
    simpa only [Bool.true_eq_false, false_or] using test
  · rintro ⟨selectedBase, minimal⟩
    refine ⟨selectedBase, ?_⟩
    intro i
    rw [self, address, recordedAxialKey_eq]
    by_cases image : selected (axialJobKey (axialSlot i).val (jobKey w).1 (jobKey w).2).1 = true
    · exact Or.inr (minimal _ (axialSlot i).property image)
    · exact Or.inl (Bool.eq_false_iff.mpr image)

end Rubik.Cube.Odd.HTM.KernelCover
