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

/-- Inverse indices of the saved middle masks, with nine bits per index. -/
def recordedMiddleRanks : Vector Nat 32 := #v[
  0xf7fbfdfeff7fbfdf4af7fbfded2f79f88deff7fbfdfc4f7e8309eff7ca219ef5c7bfdfeff7fbfdfc3f7e7f07eff7c9e17ef5bfbfdfeff7fa3c1efde7bfdfefa27bfdfeff7fbfdfeff7fbfdfc2f7e7b05eff7c9a15ef5b7bfdfeff7f9fbfefddfbfdfefa1fbfdfeff7fbfdfeff7f9bbdefdd7bfdfefa17bfdfeff7fbfdfeff77bfdfeff7fbfdfeff7fbfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde00f7fbfdfeff7fbfdf4df7fbfded5f7a0493eff7fbfdfeff7fbfdf4cf7fbfded4f7a0091eff7fbfdfc7f7e8f0feff7cae1fef5dfbfdfeff7fbfdfeff7fbfdf4bf7fbfded3f79fc8feff7fbfdfc6f7e8b0deff7caa1def5d7bfdfeff7fbfdfc5f7e870beff7ca61bef5cfbfdfeff7fa7c3efdefbfdfefa2fbfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde01f7fbfdfeff7fbfdf50f7fbfded8f7a1099eff7fbfdfeff7fbfdf4ff7fbfded7f7a0c97eff7fbfdfcaf7e9b15eff7cba25ef5f7bfdfeff7fbfdfeff7fbfdf4ef7fbfded6f7a0895eff7fbfdfc9f7e9713eff7cb623ef5efbfdfeff7fbfdfc8f7e9311eff7cb221ef5e7bfdfeff7fabc5efdf7bfdfefa37bfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde04f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde03f7fbfdfeff7fbfdf53f7fbfdedbf7a1c9feff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde02f7fbfdfeff7fbfdf52f7fbfdedaf7a189deff7fbfdfeff7fbfdf51f7fbfded9f7a149beff7fbfdfcbf7e9f17eff7cbe27ef5ffbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde05f7fbfdfeff7fbfdf56f7fbfdedef7a28a5eff7fbfdfeff7fbfdf55f7fbfdeddf7a24a3eff7fbfdfcef7eab1deff7cca2def617bfdfeff7fbfdfeff7fbfdf54f7fbfdedcf7a20a1eff7fbfdfcdf7ea71beff7cc62bef60fbfdfeff7fbfdfccf7ea319eff7cc229ef607bfdfeff7fafc7efdffbfdfefa3fbfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde08f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde07f7fbfdfeff7fbfdf59f7fbfdee1f7a34abeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde06f7fbfdfeff7fbfdf58f7fbfdee0f7a30a9eff7fbfdfeff7fbfdf57f7fbfdedff7a2ca7eff7fbfdfcff7eaf1feff7cce2fef61fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0bf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0af7fbfdfeff7fbfdf5cf7fbfdee4f7a40b1eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde09f7fbfdfeff7fbfdf5bf7fbfdee3f7a3cafeff7fbfdfeff7fbfdf5af7fbfdee2f7a38adeff7fbfdfd0f7eb321eff7cd231ef627bfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0ef7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0df7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0cf7fbfdfeff7fbfdf5df7fbfdee5f7a44b3ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde0ff7fbfdfeff7fbfdf60f7fbfdee8f7a50b9eff7fbfdfeff7fbfdf5ff7fbfdee7f7a4cb7eff7fbfdfd3f7ebf27eff7cde37ef63fbfdfeff7fbfdfeff7fbfdf5ef7fbfdee6f7a48b5eff7fbfdfd2f7ebb25eff7cda35ef637bfdfeff7fbfdfd1f7eb723eff7cd633ef62fbfdfeff7fb3c9efe07bfdfefa47bfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde12f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde11f7fbfdfeff7fbfdf63f7fbfdeebf7a5cbfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde10f7fbfdfeff7fbfdf62f7fbfdeeaf7a58bdeff7fbfdfeff7fbfdf61f7fbfdee9f7a54bbeff7fbfdfd4f7ec329eff7ce239ef647bfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde15f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde14f7fbfdfeff7fbfdf66f7fbfdeeef7a68c5eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde13f7fbfdfeff7fbfdf65f7fbfdeedf7a64c3eff7fbfdfeff7fbfdf64f7fbfdeecf7a60c1eff7fbfdfd5f7ec72beff7ce63bef64fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde18f7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde17f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde16f7fbfdfeff7fbfdf67f7fbfdeeff7a6cc7ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1bf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1af7fbfdfeff7fbfdf6af7fbfdef2f7a78cdeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde19f7fbfdfeff7fbfdf69f7fbfdef1f7a74cbeff7fbfdfeff7fbfdf68f7fbfdef0f7a70c9eff7fbfdfd6f7ecb2deff7cea3def657bfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1ef7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1df7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1cf7fbfdfeff7fbfdf6bf7fbfdef3f7a7ccfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde21f7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde20f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde1ff7fbfdfeff7fbfdf6cf7fbfdef4f7a80d1ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde22,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde23f7fbfdfeff7fbfdf6ff7fbfdef7f7a8cd7eff7fbfdfeff7fbfdf6ef7fbfdef6f7a88d5eff7fbfdfd9f7ed733eff7cf643ef66fbfdfeff7fbfdfeff7fbfdf6df7fbfdef5f7a84d3eff7fbfdfd8f7ed331eff7cf241ef667bfdfeff7fbfdfd7f7ecf2feff7cee3fef65fbfdfeff7fb7cbefe0fbfdfefa4fbfdfeff7fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde26f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde25f7fbfdfeff7fbfdf72f7fbfdefaf7a98ddeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde24f7fbfdfeff7fbfdf71f7fbfdef9f7a94dbeff7fbfdfeff7fbfdf70f7fbfdef8f7a90d9eff7fbfdfdaf7edb35eff7cfa45ef677bfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde29f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde28f7fbfdfeff7fbfdf75f7fbfdefdf7aa4e3eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde27f7fbfdfeff7fbfdf74f7fbfdefcf7aa0e1eff7fbfdfeff7fbfdf73f7fbfdefbf7a9cdfeff7fbfdfdbf7edf37eff7cfe47ef67fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2cf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2bf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2af7fbfdfeff7fbfdf76f7fbfdefef7aa8e5ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2ff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2ef7fbfdfeff7fbfdf79f7fbfdf01f7ab4ebeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde2df7fbfdfeff7fbfdf78f7fbfdf00f7ab0e9eff7fbfdfeff7fbfdf77f7fbfdefff7aace7eff7fbfdfdcf7ee339eff7d0249ef687bfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde32f7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde31f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde30f7fbfdfeff7fbfdf7af7fbfdf02f7ab8edef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde35f7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde34f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde33f7fbfdfeff7fbfdf7bf7fbfdf03f7abcefef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde36,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde39f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde38f7fbfdfeff7fbfdf7ef7fbfdf06f7ac8f5eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde37f7fbfdfeff7fbfdf7df7fbfdf05f7ac4f3eff7fbfdfeff7fbfdf7cf7fbfdf04f7ac0f1eff7fbfdfddf7ee73beff7d064bef68fbfdfef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3cf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3bf7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3af7fbfdfeff7fbfdf7ff7fbfdf07f7accf7ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3ff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3ef7fbfdfeff7fbfdfeff7fbfdfeff7fbfde3df7fbfdfeff7fbfdf80f7fbfdf08f7ad0f9ef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde40,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde43f7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde42f7fbfdfeff7fbfdfeff7fbfdfeff7fbfde41f7fbfdfeff7fbfdf81f7fbfdf09f7ad4fbef,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde44,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfde45,
  0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfef
]

def recordedMiddleRank (m : EdgeMask) : Nat :=
  let start := m.toNat / 128
  (recordedMiddleRanks[start]'(by have := m.isLt; omega) >>> (9 * (m.toNat % 128))) % 512

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem recordedMiddleRanks_checked :
    ((List.finRange 495).all fun i => recordedMiddleRank coverMiddleMasks[i.val] == i.val) = true := by
  decide +kernel

private theorem recordedMiddleRank_eq {m : EdgeMask} (hm : m ∈ middleMasks) :
    recordedMiddleRank m = middleMasks.idxOf m := by
  rw [← coverMiddleMasks_eq] at hm ⊢
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hm
  have hlt : i < 495 := by simpa only [Vector.length_toList] using hi
  let j : Fin 495 := ⟨i, hlt⟩
  have checked := beq_iff_eq.mp (List.all_eq_true.mp recordedMiddleRanks_checked j (List.mem_finRange j))
  have nodup : coverMiddleMasks.toList.Nodup := coverMiddleMasks_eq.symm ▸ middleMasks_nodup
  rw [← eq, nodup.idxOf_getElem i hi]
  exact checked

/-- Use the recorded middle ranks and the low eleven flip bits to compute a packed address. -/
def recordedJobAddress (key : CoverKey × TwistKey) : Nat :=
  (twistRank key.2).val + 2187 * (key.1.2.toNat % 2048 + 2048 * recordedMiddleRank key.1.1)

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
  simp only [recordedJobAddress, ValidJobKey.unpack, coverFlipRank, coverMiddleRank,
    recordedMiddleRank_eq (List.mem_toFinset.mp key.1.property),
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
