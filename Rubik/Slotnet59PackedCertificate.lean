module

public import Rubik.Slotnet59PackedReplay
public import Rubik.Slotnet59Exceptions
public import Rubik.PackedBitTile
import Mathlib.Tactic

/-! A successful packed replay certifies the suffix by checking that each
used column is either marked reachable or belongs to the exception set. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose

def columnCount : Nat := 12870

theorem columnCount_eq : columnCount = (16 : Nat).choose 8 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

theorem columnOrdinal_lt (a b : BitVec 24) (ha : a.cpop.toNat = 8)
    (hb : b.cpop.toNat = 8) (hab : a &&& b = 0) : columnOrdinal a ha b < columnCount :=
  columnCount_eq.symm ▸ rankBits_lt _ ((compactMask_cpop a ha b hab).trans hb)

/-- The row operation remains correct when several rows that share a diagram
are laid out contiguously in one bitmap. -/
theorem checked_group_pullback
    (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (layers : List PackedBitPerm.Layer)
    (checked : checkRewire 16 8 layers (relativeWire t choice a ha) = true)
    (width count row bitmap : Nat) (hr : row < count) (hw : columnCount ≤ width)
    (within : ∀ s ∈ layers, s.within width) :
    let a' := binaryOption t choice a
    let b' := binaryOption t choice b
    let ha' := (binaryOption_cpop t choice a).trans ha
    (PackedBitPerm.applyTiled width count layers bitmap).testBit
      (width * row + columnOrdinal a ha b) =
        bitmap.testBit (width * row + columnOrdinal a' ha' b') := by
  have hv : ∀ s ∈ layers, s.valid := by
    simp only [checkRewire, Bool.and_eq_true] at checked
    intro s hs
    exact beq_iff_eq.mp (List.all_eq_true.mp checked.1.1 s hs)
  rw [PackedBitPerm.testBit_applyTiled width count layers hv within _ _ _ hr
      ((columnOrdinal_lt a b ha hb hab).trans_le hw),
    checked_row_pullback t choice a b ha hb hab layers checked, Nat.testBit_shiftRight]


def setExceptionBit (buckets : Array (List (BitVec 48))) (rows : RowSet) (key : BitVec 48) :
    RowSet :=
  let pair := unpackGroups key
  if h : pair.1.cpop.toNat = 8 ∧ pair.2.cpop.toNat = 8 ∧ pair.1 &&& pair.2 = 0 ∧
      exceptionKey buckets (packGroups pair) = true then
    orRow rows (rowOrdinal pair.1) (2 ^ columnOrdinal pair.1 h.1 pair.2)
  else rows

private theorem columnOrdinal_congr (a a' b : BitVec 24) (ha : a.cpop.toNat = 8)
    (ha' : a'.cpop.toNat = 8) (h : a = a') :
    columnOrdinal a ha b = columnOrdinal a' ha' b := by
  subst a'
  rfl

private theorem setExceptionBit_sound (buckets : Array (List (BitVec 48))) (rows : RowSet)
    (key : BitVec 48) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (notException : exceptionKey buckets (packGroups (a, b)) = false)
    (h : readCell (setExceptionBit buckets rows key) a b ha = true) :
    readCell rows a b ha = true := by
  unfold setExceptionBit at h
  dsimp only at h
  split at h
  · rename_i he
    let a' := (unpackGroups key).1
    let b' := (unpackGroups key).2
    have ha' : a'.cpop.toNat = 8 := he.1
    have hb' : b'.cpop.toNat = 8 := he.2.1
    have hab' : a' &&& b' = 0 := he.2.2.1
    have hkey : exceptionKey buckets (packGroups (a', b')) = true := he.2.2.2
    change (getRow (orRow rows (rowOrdinal a') (2 ^ columnOrdinal a' ha' b')) (rowOrdinal a)).testBit
      (columnOrdinal a ha b) = true at h
    obtain h | ⟨hr, hc⟩ := orRow_sound _ _ _ _ _ h
    · exact h
    · have ea := rowOrdinal_injective a' a ha' ha hr
      have hab'' : a &&& b' = 0 := ea ▸ hab'
      have hq : columnOrdinal a' ha' b' = columnOrdinal a ha b :=
        of_decide_eq_true (Nat.testBit_two_pow ▸ hc)
      have hq' := (columnOrdinal_congr _ _ b' ha ha' ea.symm).trans hq
      have hbEq : b' = b := columnOrdinal_injective a b' b ha hb' hb hab'' hab hq'
      rw [ea, hbEq, notException] at hkey
      cases hkey
  · exact h

def exceptionRows (buckets : Array (List (BitVec 48))) : RowSet :=
  buckets.toList.flatten.foldl (setExceptionBit buckets) emptyRows

theorem exceptionRows_off (buckets : Array (List (BitVec 48))) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (off : exceptionKey buckets (packGroups (a, b)) = false) :
    readCell (exceptionRows buckets) a b ha = false := by
  have h (keys : List (BitVec 48)) (rows : RowSet)
      (initial : readCell rows a b ha = false) :
      readCell (keys.foldl (setExceptionBit buckets) rows) a b ha = false := by
    induction keys generalizing rows with
    | nil => exact initial
    | cons key rest ih =>
      apply ih
      apply Bool.eq_false_iff.mpr
      intro ht
      have hf := setExceptionBit_sound buckets rows key a b ha hb hab off ht
      simp [initial] at hf
  apply h
  simp [readCell, readRow, getRow_emptyRows _ (rowOrdinal_lt a ha)]

def checkSuffixBitmaps (reachable : Nat → Nat) (buckets : Array (List (BitVec 48))) : Bool :=
  let exceptions := exceptionRows buckets
  let used := 2 ^ columnCount - 1
  (List.range rowChunks).all fun chunk =>
    (List.range rowChunkSize).all fun localIndex =>
      let i := chunk * rowChunkSize + localIndex
      if i < rowCount then
        ((reachable i ||| getRow exceptions i) &&& used) == used
      else true

theorem suffixCover_of_bitmaps (reachable : Nat → Nat) (buckets : Array (List (BitVec 48)))
    (sound : BitmapSound (reachable ∘ rowOrdinal) (firstStages.drop 1))
    (checked : checkSuffixBitmaps reachable buckets = true) : SuffixCover buckets := by
  intro a b ha hb hab choice
  let a' := binaryOption firstStage choice a
  let b' := binaryOption firstStage choice b
  have ha' := (binaryOption_cpop firstStage choice a).trans ha
  have hb' := (binaryOption_cpop firstStage choice b).trans hb
  have hab' := binaryOption_disjoint firstStage choice a b hab
  change exceptionKey buckets (packGroups (a', b')) = false →
    TwoOptionNetwork.Routes ((firstStages.drop 1).map ternaryOption) (a', b') groupTarget
  intro off
  let rank := columnOrdinal a' ha' b'
  have hr := rowOrdinal_lt a' ha'
  have hc : rank < columnCount := columnOrdinal_lt a' b' ha' hb' hab'
  simp only [checkSuffixBitmaps] at checked
  let i := rowOrdinal a'
  have hi : i / rowChunkSize < rowChunks := by
    unfold i rowChunkSize rowChunks
    unfold rowCount at hr
    omega
  have hj := Nat.mod_lt i (by decide : 0 < rowChunkSize)
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr hi))
    _ (List.mem_range.mpr hj)
  rw [Nat.mul_comm (i / rowChunkSize) rowChunkSize, Nat.div_add_mod, ite_eq_left hr] at h
  have he := congrArg (fun x : Nat => x.testBit rank) (beq_iff_eq.mp h)
  have hoff := exceptionRows_off buckets a' b' ha' hb' hab' off
  change (readRow (exceptionRows buckets) a').testBit rank = false at hoff
  change ((reachable (rowOrdinal a') |||
      readRow (exceptionRows buckets) a') &&& (2 ^ columnCount - 1)).testBit rank =
      (2 ^ columnCount - 1).testBit rank at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hoff, hc, decide_true,
    Bool.or_false, Bool.and_true] at he
  exact sound a' b' ha' hb' hab' he

def checkPackedSuffix (picker : SwitchPicker) (buckets : Array (List (BitVec 48))) : Bool :=
  checkSuffixBitmaps (getRow (replayRows picker (firstStages.drop 1))) buckets

private theorem replayRows_bitmapSound (picker : SwitchPicker) (stages : List OneTurnStage) :
    BitmapSound (getRow (replayRows picker stages) ∘ rowOrdinal) stages := by
  intro a b ha hb hab h
  exact replayRows_sound picker stages a b ha hb hab h

theorem suffixCover_of_packed (picker : SwitchPicker) (buckets : Array (List (BitVec 48)))
    (checked : checkPackedSuffix picker buckets = true) : SuffixCover buckets := by
  exact suffixCover_of_bitmaps (getRow (replayRows picker (firstStages.drop 1))) buckets
    (replayRows_bitmapSound picker (firstStages.drop 1)) checked

end Rubik.Cube.Slotnet59
