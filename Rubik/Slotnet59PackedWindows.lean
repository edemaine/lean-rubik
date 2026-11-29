module

public import Rubik.Slotnet59PackedCertificate
import Mathlib.Tactic

/-! Verify a dense checkpoint in independent intervals of first-mask ranks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose

def fullBitmap : Nat := 2 ^ columnCount - 1

/-- A full successor row supplies every column regardless of its permutation. -/
def windowPull (picker : SwitchPicker) (after : BitVec 24 → Nat) (t : OneTurnStage)
    (choice : Bool) (a : BitVec 24) : Nat :=
  if after (binaryOption t choice a) == fullBitmap then fullBitmap
  else pullBitmap picker after t choice a

private theorem windowPull_sound (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (t : OneTurnStage) (choice : Bool) (a b : BitVec 24) (ha : a.cpop.toNat = 8)
    (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (marked : (windowPull picker after t choice a).testBit (columnOrdinal a ha b) = true) :
    (after (binaryOption t choice a)).testBit (columnOrdinal (binaryOption t choice a)
      ((binaryOption_cpop t choice a).trans ha) (binaryOption t choice b)) = true := by
  unfold windowPull at marked
  split at marked
  · rename_i h
    rw [beq_iff_eq.mp h, fullBitmap, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (columnOrdinal_lt _ _ _ ((binaryOption_cpop t choice b).trans hb)
      (binaryOption_disjoint t choice a b hab))
  · exact pullBitmap_sound picker after t choice a b ha hb hab marked

def checkWindowRow (picker : SwitchPicker) (claimed : Nat) (after : BitVec 24 → Nat)
    (t : OneTurnStage) (a : BitVec 24) : Bool :=
  claimed == 0 ||
    let off := windowPull picker after t false a
    claimed &&& off == claimed || claimed &&& (off ||| windowPull picker after t true a) == claimed

private theorem checkWindowRow_marked (picker : SwitchPicker) (claimed : Nat)
    (after : BitVec 24 → Nat) (t : OneTurnStage) (a : BitVec 24)
    (checked : checkWindowRow picker claimed after t a = true)
    (i : Nat) (marked : claimed.testBit i = true) :
    ∃ choice, (windowPull picker after t choice a).testBit i = true := by
  simp only [checkWindowRow, Bool.or_eq_true, beq_iff_eq] at checked
  rcases checked with zero | off | both
  · simp [zero] at marked
  · refine ⟨false, ?_⟩
    have h := congrArg (fun n : Nat => n.testBit i) off
    simpa only [Nat.testBit_and, marked, Bool.true_and] using h
  · have h := congrArg (fun n : Nat => n.testBit i) both
    simp only [Nat.testBit_and, Nat.testBit_or, marked, Bool.true_and, Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

/-- Check each proposed row against the previous checkpoint. The caller can
compile separate proofs for disjoint windows of the same stage. -/
def checkWindow (picker : SwitchPicker) (before : Nat → Nat) (after : BitVec 24 → Nat)
    (t : OneTurnStage) (start count : Nat) : Bool :=
  (List.range count).all fun offset =>
    let i := start + offset
    if i < rowCount then
      checkWindowRow picker (before i) after t (unrankBits 24 8 i)
    else true

theorem checkWindow_sound (picker : SwitchPicker) (before : Nat → Nat)
    (after : BitVec 24 → Nat) (t : OneTurnStage) (rest : List OneTurnStage) (start count : Nat)
    (sound : BitmapSound after rest)
    (checked : checkWindow picker before after t start count = true)
    (a b : BitVec 24) (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (lower : start ≤ rowOrdinal a) (upper : rowOrdinal a < start + count)
    (marked : (before (rowOrdinal a)).testBit (columnOrdinal a ha b) = true) :
    TwoOptionNetwork.Routes ((t :: rest).map ternaryOption) (a, b) groupTarget := by
  have offsetBound : rowOrdinal a - start < count := by omega
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr offsetBound)
  have index : start + (rowOrdinal a - start) = rowOrdinal a := by omega
  have mask : unrankBits 24 8 (rowOrdinal a) = a := unrankBits_rankBits a ha
  dsimp only at h
  rw [index, ite_eq_left (rowOrdinal_lt a ha), mask] at h
  obtain ⟨choice, bit⟩ := checkWindowRow_marked picker _ after t a h _ marked
  exact ⟨choice, sound _ _ _ ((binaryOption_cpop t choice b).trans hb)
    (binaryOption_disjoint t choice a b hab) (windowPull_sound picker _ t choice a b ha hb hab bit)⟩

/-- Assemble bounded checks without asking the kernel to reduce a concatenated
check for the whole bitmap table. -/
theorem checkWindows_sound (picker : SwitchPicker) (before : Nat → Nat)
    (after : BitVec 24 → Nat) (t : OneTurnStage) (rest : List OneTurnStage)
    (stride blocks : Nat) (enough : rowCount ≤ stride * blocks)
    (sound : BitmapSound after rest)
    (checked : ∀ block < blocks, checkWindow picker before after t (stride * block) stride = true) :
    BitmapSound (before ∘ rowOrdinal) (t :: rest) := by
  intro a b ha hb hab marked
  let i := rowOrdinal a
  have h : i < stride * blocks := (rowOrdinal_lt a ha).trans_le enough
  have hs : 0 < stride := by
    by_contra! hs
    simp [Nat.eq_zero_of_le_zero hs] at h
  have hk : i / stride < blocks := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm])
  have hlo : stride * (i / stride) ≤ i := Nat.mul_div_le i stride
  have hhi : i < stride * (i / stride) + stride := by
    have hm := Nat.mod_lt i hs
    have hdiv := Nat.div_add_mod i stride
    omega
  exact checkWindow_sound picker before after t rest _ _ sound (checked _ hk)
    a b ha hb hab hlo hhi marked

/-- A half-open interval of independently checked windows. -/
def WindowChecks (test : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i

theorem WindowChecks.single {test : Nat → Prop} {i : Nat} (h : test i) :
    WindowChecks test i (i + 1) := by
  intro j hlo hhi
  obtain rfl : j = i := by omega
  exact h

theorem WindowChecks.append {test : Nat → Prop} {lo mid hi : Nat}
    (hl : WindowChecks test lo mid) (hr : WindowChecks test mid hi) :
    WindowChecks test lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact hl i hlo h
  · exact hr i (by omega) hhi

/-- If the last checkpoint is the uniform full bitmap, its soundness gives
coverage directly. There is no final scan of the rows. -/
theorem firstCover_of_fullBitmap
    (sound : BitmapSound (fun _ => 2 ^ columnCount - 1) firstStages) : FirstCover := by
  intro a b ha hb hab
  apply sound a b ha hb hab
  simp only [Nat.testBit_two_pow_sub_one, columnOrdinal_lt a b ha hb hab, decide_true]

end Rubik.Cube.Slotnet59
