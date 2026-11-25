module

public import RubikKernel.RowBitmap
import Init.Data.ByteArray.Lemmas
import Mathlib.Tactic

/-! Reading a packed row agrees with the value appended by the kernel. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

theorem pushRow_size (bytes : ByteArray) (bits : UInt16) :
    (pushRow bytes bits).size = bytes.size + 2 := by
  simp only [pushRow, ByteArray.size_push, Nat.add_assoc]

theorem readRow_pushRow_old (bytes : ByteArray) (bits : UInt16) (i : Nat)
    (hi : 2 * i + 1 < bytes.size) :
    readRow (pushRow bytes bits) i = readRow bytes i := by
  have h₀ : 2 * i < bytes.size := by omega
  have h₁ : 2 * i + 1 < (bytes.push bits.toUInt8).size := by
    rw [ByteArray.size_push]
    omega
  have h₂ : 2 * i < (bytes.push bits.toUInt8).size := by omega
  simp only [pushRow, readRow, ByteArray.getElem!_push_lt _ _ _ h₀,
    ByteArray.getElem!_push_lt _ _ _ hi, ByteArray.getElem!_push_lt _ _ _ h₁,
    ByteArray.getElem!_push_lt _ _ _ h₂]

private theorem reconstruct16 (b : UInt16) :
    b.toUInt8.toUInt16 ||| ((b >>> 8).toUInt8.toUInt16 <<< 8) = b := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8,
    show (((8 : UInt16).toBitVec % 16).toNat) = 8 by decide,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp

theorem readRow_pushRow_new (bytes : ByteArray) (bits : UInt16) (i : Nat)
    (hi : bytes.size = 2 * i) : readRow (pushRow bytes bits) i = bits := by
  have h₀ : 2 * i < (bytes.push bits.toUInt8).size := by
    rw [ByteArray.size_push, hi]
    omega
  have h₁ : (bytes.push bits.toUInt8).size = 2 * i + 1 :=
    (ByteArray.size_push).trans (congrArg (· + 1) hi)
  unfold readRow pushRow
  rw [ByteArray.getElem!_push_lt _ _ _ h₀, ← h₁, ByteArray.getElem!_push_eq,
    ← hi, ByteArray.getElem!_push_eq]
  clear hi h₀ h₁ bytes i
  exact reconstruct16 bits

theorem appendRows_spec {n : Nat} (f : Fin n → UInt16) (start : Nat) (bytes : ByteArray)
    (hsize : bytes.size = 2 * start) :
    let out := appendRows n f bytes
    out.size = 2 * (start + n) ∧
      (∀ i < start, readRow out i = readRow bytes i) ∧
      ∀ i : Fin n, readRow out (start + i.val) = f i := by
  induction n with
  | zero =>
    simp only [appendRows, Nat.fold_zero, Nat.add_zero]
    exact ⟨hsize, fun _ _ => True.intro, fun i => i.elim0⟩
  | succ n ih =>
    let prev := appendRows n (fun i => f i.castSucc) bytes
    obtain ⟨hs, hold, hnew⟩ := ih (fun i => f i.castSucc)
    change prev.size = 2 * (start + n) at hs
    simp only [appendRows, Nat.fold_succ]
    change (pushRow prev (f (Fin.last n))).size = _ ∧
      (∀ i < start, readRow (pushRow prev (f (Fin.last n))) i = _) ∧
      ∀ i : Fin (n + 1), readRow (pushRow prev (f (Fin.last n))) (start + i.val) = f i
    refine ⟨by rw [pushRow_size, hs]; omega, ?_, ?_⟩
    · intro i hi
      rw [readRow_pushRow_old _ _ _ (by omega)]
      exact hold i hi
    · refine Fin.lastCases ?_ (fun i => ?_)
      · exact readRow_pushRow_new prev _ _ hs
      · have h : 2 * (start + i.val) + 1 < prev.size := by have := i.isLt; omega
        rw [show i.castSucc.val = i.val from rfl, readRow_pushRow_old _ _ _ h]
        exact hnew i

/-- The packed pass is row-local and preserves the order of the two
outer coordinates. -/
theorem readRow_gatherRows (pulls : List RowPull) (bytes : ByteArray) (c e : Fin 40320) :
    readRow (gatherRows pulls bytes) (rowIndex c.val e.val) = gatherRow pulls bytes c e := by
  let build (n : Nat) (hn : n ≤ 40320) :=
    n.fold (fun i hi out => appendRows 40320 (gatherRow pulls bytes ⟨i, hi.trans_le hn⟩) out)
      (ByteArray.emptyWithCapacity (2 * rowCount))
  have hbuild (n : Nat) (hn : n ≤ 40320) :
      (build n hn).size = 2 * (n * 40320) ∧
      ∀ a : Fin 40320, a.val < n → ∀ b : Fin 40320,
        readRow (build n hn) (rowIndex a.val b.val) = gatherRow pulls bytes a b := by
    induction n with
    | zero =>
      simp only [build, Nat.fold_zero, Nat.zero_mul]
      exact ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      let prev := build n (Nat.le_of_succ_le hn)
      have h := ih (Nat.le_of_succ_le hn)
      let f := gatherRow pulls bytes ⟨n, hn⟩
      obtain ⟨hs, ho, hnew⟩ := appendRows_spec f (n * 40320) prev h.1
      simp only [build, Nat.fold_succ]
      change (appendRows 40320 f prev).size = _ ∧
        ∀ a : Fin 40320, a.val < n + 1 → ∀ b : Fin 40320,
          readRow (appendRows 40320 f prev) (rowIndex a.val b.val) = gatherRow pulls bytes a b
      refine ⟨hs.trans (by omega), ?_⟩
      intro a ha b
      by_cases hlt : a.val < n
      · rw [ho _ (by have := b.isLt; unfold rowIndex; omega)]
        exact h.2 a hlt b
      · have he : a = ⟨n, hn⟩ := Fin.ext (show a.val = n by omega)
        subst a
        exact hnew b
  exact (hbuild 40320 le_rfl).2 c c.isLt e

theorem readRow_singletonRows (row : Nat) (bits : UInt16) (i : Fin rowCount) :
    readRow (singletonRows row bits) i.val = if i.val = row then bits else 0 := by
  simpa only [Nat.zero_add, singletonRows] using (appendRows_spec (fun r : Fin rowCount => if r.val = row then bits else 0) 0
    (ByteArray.emptyWithCapacity (2 * rowCount)) rfl).2.2 i

theorem readRow_fullRows {bytes : ByteArray} (h : fullRows bytes = true)
    {i : Nat} (hi : i < rowCount) : readRow bytes i = 4095 := by
  let full (n : Nat) := n.fold (fun j _ ok => ok && readRow bytes j == (4095 : UInt16)) true
  have step (n : Nat) (hn : full n = true) (i : Nat) (hi : i < n) : readRow bytes i = 4095 := by
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [full, Nat.fold_succ, Bool.and_eq_true, beq_iff_eq] at hn
      by_cases he : i = n
      · exact he.symm ▸ hn.2
      · exact ih hn.1 (by omega)
  exact step rowCount h i hi

end Rubik.Cube.Odd.HTM.CosetBitmap
