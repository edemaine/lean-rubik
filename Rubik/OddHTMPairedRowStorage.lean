module

public import Rubik.OddHTMPairedPhaseTwo
public import Rubik.OddHTMBitmap
import Init.Data.ByteArray.Lemmas
import Mathlib.Tactic

/-! Store the 24 middle-edge marks of each paired row in three bytes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

abbrev rowCount : Nat := 40320 * 20160
abbrev fullMask : UInt32 := 16777215

@[inline] def rowIndex (corner : Fin 40320) (edge : Fin 20160) : Nat :=
  corner.val * 20160 + edge.val

theorem rowIndex_lt (corner : Fin 40320) (edge : Fin 20160) :
    rowIndex corner edge < rowCount := by
  have hc := corner.isLt
  have he := edge.isLt
  unfold rowIndex rowCount
  omega

@[inline] def readRow (bytes : @& ByteArray) (row : Nat) : UInt32 :=
  let i := 3 * row
  bytes[i]!.toUInt32 ||| (bytes[i + 1]!.toUInt32 <<< 8) |||
    (bytes[i + 2]!.toUInt32 <<< 16)

@[inline] def pushRow (bytes : ByteArray) (bits : UInt32) : ByteArray :=
  ((bytes.push bits.toUInt8).push ((bits >>> 8).toUInt8)).push ((bits >>> 16).toUInt8)

@[inline] def appendRows (n : Nat) (f : Fin n → UInt32) (out : ByteArray) : ByteArray :=
  n.fold (fun i hi acc => pushRow acc (f ⟨i, hi⟩)) out

theorem pushRow_size (bytes : ByteArray) (bits : UInt32) :
    (pushRow bytes bits).size = bytes.size + 3 := by
  simp only [pushRow, ByteArray.size_push, Nat.add_assoc]

theorem readRow_pushRow_old (bytes : ByteArray) (bits : UInt32) (row : Nat)
    (h : 3 * row + 2 < bytes.size) : readRow (pushRow bytes bits) row = readRow bytes row := by
  have hb (j : Nat) (hj : j ≤ 2) : (pushRow bytes bits)[3 * row + j]! = bytes[3 * row + j]! := by
    let lo := bytes.push bits.toUInt8
    let mid := lo.push ((bits >>> 8).toUInt8)
    have h₀ : 3 * row + j < bytes.size := by omega
    have h₁ : 3 * row + j < lo.size := by simp only [lo, ByteArray.size_push]; omega
    have h₂ : 3 * row + j < mid.size := by simp only [mid, lo, ByteArray.size_push]; omega
    change (mid.push ((bits >>> 16).toUInt8))[3 * row + j]! = _
    rw [ByteArray.getElem!_push_lt _ _ _ h₂]
    change (lo.push ((bits >>> 8).toUInt8))[3 * row + j]! = _
    rw [ByteArray.getElem!_push_lt _ _ _ h₁]
    change (bytes.push bits.toUInt8)[3 * row + j]! = _
    rw [ByteArray.getElem!_push_lt _ _ _ h₀]
  have h₀ : (pushRow bytes bits)[3 * row]! = bytes[3 * row]! := by simpa using hb 0 (by decide)
  simp only [readRow, h₀, hb 1 (by decide), hb 2 (by decide)]

private theorem reconstruct24 (b : UInt32) :
    b.toUInt8.toUInt32 ||| ((b >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((b >>> 16).toUInt8.toUInt32 <<< 16) = b &&& 16777215 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : ((16777215 : UInt32).toBitVec).getLsbD i = decide (i < 24) := by
    exact Nat.testBit_two_pow_sub_one 24 i
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
    show (((8 : UInt32).toBitVec % 32).toNat) = 8 by decide,
    show (((16 : UInt32).toBitVec % 32).toNat) = 16 by decide,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hm]
  interval_cases i <;> simp

private theorem assemble24 (lo mid hi : UInt8) :
    (lo.toUInt32 ||| (mid.toUInt32 <<< 8) ||| (hi.toUInt32 <<< 16)).toBitVec =
    ((hi.toBitVec ++ mid.toBitVec) ++ lo.toBitVec).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    show (((8 : UInt32).toBitVec % 32).toNat) = 8 by decide,
    show (((16 : UInt32).toBitVec % 32).toNat) = 16 by decide, BitVec.shiftLeft_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem readRow_pushRow_new (bytes : ByteArray) (bits : UInt32) (row : Nat)
    (h : bytes.size = 3 * row) : readRow (pushRow bytes bits) row = bits &&& fullMask := by
  have h₁ : (bytes.push bits.toUInt8).size = 3 * row + 1 := by
    rw [ByteArray.size_push, h]
  have h₂ : ((bytes.push bits.toUInt8).push ((bits >>> 8).toUInt8)).size = 3 * row + 2 := by
    rw [ByteArray.size_push, h₁]
  have hn : (pushRow bytes bits)[3 * row]! = bits.toUInt8 := by
    unfold pushRow
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ByteArray.getElem!_push_lt _ _ _ (by omega), ← h, ByteArray.getElem!_push_eq]
  have hm : (pushRow bytes bits)[3 * row + 1]! = (bits >>> 8).toUInt8 := by
    unfold pushRow
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega), ← h₁, ByteArray.getElem!_push_eq]
  have hh : (pushRow bytes bits)[3 * row + 2]! = (bits >>> 16).toUInt8 := by
    unfold pushRow
    rw [← h₂, ByteArray.getElem!_push_eq]
  simp only [readRow, hn, hm, hh]
  clear h h₁ h₂ hn hm hh bytes row
  exact reconstruct24 bits

theorem appendRows_spec {n : Nat} (f : Fin n → UInt32) (start : Nat) (bytes : ByteArray)
    (hsize : bytes.size = 3 * start) :
    let out := appendRows n f bytes
    out.size = 3 * (start + n) ∧
      (∀ i < start, readRow out i = readRow bytes i) ∧
      ∀ i : Fin n, readRow out (start + i.val) = f i &&& fullMask := by
  induction n with
  | zero =>
    simp only [appendRows, Nat.fold_zero, Nat.add_zero]
    exact ⟨hsize, fun _ _ => True.intro, fun i => i.elim0⟩
  | succ n ih =>
    let prev := appendRows n (fun i => f i.castSucc) bytes
    obtain ⟨hs, hold, hnew⟩ := ih (fun i => f i.castSucc)
    change prev.size = 3 * (start + n) at hs
    simp only [appendRows, Nat.fold_succ]
    change (pushRow prev (f (Fin.last n))).size = _ ∧
      (∀ i < start, readRow (pushRow prev (f (Fin.last n))) i = _) ∧
      ∀ i : Fin (n + 1), readRow (pushRow prev (f (Fin.last n))) (start + i.val) = _
    refine ⟨by rw [pushRow_size, hs]; omega, ?_, ?_⟩
    · intro i hi
      rw [readRow_pushRow_old _ _ _ (by omega)]
      exact hold i hi
    · refine Fin.lastCases ?_ (fun i => ?_)
      · exact readRow_pushRow_new prev _ _ hs
      · have h : 3 * (start + i.val) + 2 < prev.size := by have := i.isLt; omega
        rw [show i.castSucc.val = i.val from rfl, readRow_pushRow_old _ _ _ h]
        exact hnew i

theorem readRow_bitVec (bytes : ByteArray) (r : Nat) :
    (readRow bytes r).toBitVec =
      ((bytes[3 * r + 2]!.toBitVec ++ bytes[3 * r + 1]!.toBitVec) ++ bytes[3 * r]!.toBitVec).setWidth 32 := by
  let lo := bytes[3 * r]!
  let mid := bytes[3 * r + 1]!
  let hi := bytes[3 * r + 2]!
  change (lo.toUInt32 ||| (mid.toUInt32 <<< 8) ||| (hi.toUInt32 <<< 16)).toBitVec =
    ((hi.toBitVec ++ mid.toBitVec) ++ lo.toBitVec).setWidth 32
  exact assemble24 lo mid hi

def bitIndex (q : PairedPhaseTwo.Coordinates) : Nat :=
  24 * rowIndex q.1 q.2.1 + q.2.2.val

theorem bitIndex_injective : Function.Injective bitIndex := by
  intro a b h
  have ha := a.2.1.isLt
  have hb := b.2.1.isLt
  have ha' := a.2.2.isLt
  have hb' := b.2.2.isLt
  unfold bitIndex rowIndex at h
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem readRow_marked (bytes : ByteArray) (q : PairedPhaseTwo.Coordinates) :
    (readRow bytes (rowIndex q.1 q.2.1)).toNat.testBit q.2.2.val =
      CosetBitmap.marked bytes (bitIndex q) := by
  let r := rowIndex q.1 q.2.1
  let b := q.2.2.val
  have hb : b < 24 := q.2.2.isLt
  change (readRow bytes r).toBitVec.getLsbD b = CosetBitmap.marked bytes (24 * r + b)
  rw [readRow_bitVec, BitVec.getLsbD_setWidth, CosetBitmap.marked]
  simp only [show b < 32 by omega, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h : b < 8
  · rw [ite_eq_left h, show (24 * r + b) / 8 = 3 * r by omega,
      show (24 * r + b) % 8 = b by omega]
    rfl
  · rw [ite_eq_right h]
    by_cases hm : b - 8 < 8
    · rw [ite_eq_left hm, show (24 * r + b) / 8 = 3 * r + 1 by omega,
        show (24 * r + b) % 8 = b - 8 by omega]
      rfl
    · rw [ite_eq_right hm, show (24 * r + b) / 8 = 3 * r + 2 by omega,
        show (24 * r + b) % 8 = b - 8 - 8 by omega]
      rfl

theorem mask_testBit (bits : UInt32) (b : Fin 24) :
    (bits &&& fullMask).toNat.testBit b.val = bits.toNat.testBit b.val := by
  rw [UInt32.toNat_and, Nat.testBit_and, show fullMask.toNat = 2 ^ 24 - 1 by decide,
    Nat.testBit_two_pow_sub_one, decide_eq_true b.isLt, Bool.and_true]

end Rubik.Cube.Odd.HTM.PairedBitmap
