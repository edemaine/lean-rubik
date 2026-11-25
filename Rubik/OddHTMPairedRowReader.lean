module

public import Rubik.OddHTMPairedBridge
public import Rubik.OddHTMRowMissing
import Mathlib.Tactic

/-! Read legacy masks directly from paired storage. The indexed reader also
supports the flattened source addresses used by the translation tables. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

@[inline] def pairedRowAt (bytes : @& ByteArray) (c e : Fin 40320) : UInt32 :=
  readRow bytes (rowIndex c ⟨e.val / 2, by have := e.isLt; omega⟩)

private theorem legacyRow_constant (bytes : ByteArray) (c e : Fin 40320) (filled : Bool)
    (h : pairedRowAt bytes c e = if filled then fullMask else 0) :
    legacyRow bytes c e = if filled then 4095 else 0 := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · let m : Fin 12 := ⟨i, hi⟩
    let lane := restoreMiddle (rankEven[c.val] == rankEven[e.val]) m
    have hm := legacyRow_bit bytes c e m
    change (legacyRow bytes c e).toNat.testBit i =
      (pairedRowAt bytes c e).toNat.testBit lane.val at hm
    rw [hm, h]
    cases filled
    · change (0 : Nat).testBit lane.val = (0 : Nat).testBit i
      simp only [Nat.zero_testBit]
    · change (2 ^ 24 - 1 : Nat).testBit lane.val = (2 ^ 12 - 1 : Nat).testBit i
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_true hi, decide_eq_true lane.isLt]
  · have hz : (legacyRow bytes c e).toNat.testBit i = false := by
      simp only [legacyRow, UInt16.toNat_and, Nat.testBit_and,
        show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_false hi, Bool.and_false]
    rw [hz]
    cases filled
    · change false = (0 : Nat).testBit i
      exact (Nat.zero_testBit i).symm
    · change false = (2 ^ 12 - 1 : Nat).testBit i
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_false hi]

/-- Most rows in an upper layer are saturated, so they need no parity lookup. -/
@[inline] def readLegacyRow (bytes : @& ByteArray) (c e : Fin 40320) : UInt16 :=
  let bits := pairedRowAt bytes c e
  if bits == fullMask then 4095
  else if bits == 0 then 0
  else legacyRow bytes c e

theorem readLegacyRow_eq (bytes : ByteArray) (c e : Fin 40320) :
    readLegacyRow bytes c e = legacyRow bytes c e := by
  unfold readLegacyRow
  dsimp only
  split
  · rename_i h
    exact (legacyRow_constant bytes c e true (beq_iff_eq.mp h)).symm
  · split
    · rename_i h
      exact (legacyRow_constant bytes c e false (beq_iff_eq.mp h)).symm
    · rfl

@[inline] def readLegacyIndex (bytes : @& ByteArray) (i : Nat) : UInt16 :=
  if i < CosetBitmap.rowCount then
    readLegacyRow bytes (Fin.ofNat 40320 (i / 40320)) (Fin.ofNat 40320 i)
  else 0

theorem toLegacy_size (bytes : ByteArray) : (toLegacy bytes).size = 2 * CosetBitmap.rowCount := by
  let f (r : Fin CosetBitmap.rowCount) :=
    legacyRow bytes (Fin.ofNat 40320 (r.val / 40320)) (Fin.ofNat 40320 r.val)
  have h := (CosetBitmap.appendRows_spec f 0
    (ByteArray.emptyWithCapacity (2 * CosetBitmap.rowCount)) rfl).1
  simpa only [Nat.zero_add, f, toLegacy] using h

theorem readLegacyIndex_eq (bytes : ByteArray) (i : Nat) :
    readLegacyIndex bytes i = CosetBitmap.readRow (toLegacy bytes) i := by
  unfold readLegacyIndex
  split
  · rename_i hi
    rw [readLegacyRow_eq]
    let f (r : Fin CosetBitmap.rowCount) :=
      legacyRow bytes (Fin.ofNat 40320 (r.val / 40320)) (Fin.ofNat 40320 r.val)
    have h := (CosetBitmap.appendRows_spec f 0
      (ByteArray.emptyWithCapacity (2 * CosetBitmap.rowCount)) rfl).2.2 ⟨i, hi⟩
    simpa only [Nat.zero_add, toLegacy, f] using h.symm
  · rename_i hi
    have h₀ : ¬ 2 * i < (toLegacy bytes).size := by rw [toLegacy_size]; omega
    have h₁ : ¬ 2 * i + 1 < (toLegacy bytes).size := by rw [toLegacy_size]; omega
    rw [CosetBitmap.readRow, getElem!_neg (toLegacy bytes) _ h₀,
      getElem!_neg (toLegacy bytes) _ h₁]
    rfl

@[inline] def missingLegacyRow (bytes : @& ByteArray) (c e : Fin 40320) : UInt16 :=
  (readLegacyRow bytes c e ^^^ 4095) &&& 4095

theorem missingLegacyRow_eq (bytes : ByteArray) (c e : Fin 40320) :
    missingLegacyRow bytes c e = CosetBitmap.missingRowMask (toLegacy bytes) c e := by
  simp only [missingLegacyRow, readLegacyRow_eq, CosetBitmap.missingRowMask, readRow_toLegacy]

end Rubik.Cube.Odd.HTM.PairedBitmap
