module

public import Rubik.PackedChoosePlane
public import Rubik.Slotnet61LookaheadCoordinates
import Mathlib.Tactic

/-! Name each wire by its position within the marked or unmarked group.
The names agree with increasing source wire order. -/

@[expose] public section

namespace Rubik.PackedChoose

def Mask.groupIndex {n k : Nat} : Mask n k → Fin n → Bool × Nat
  | .zero => Fin.elim0
  | @Mask.skip n k t => Fin.lastCases (false, n - k) t.groupIndex
  | @Mask.take n k t => Fin.lastCases (true, k) t.groupIndex

theorem Mask.weight_le {n k : Nat} (m : Mask n k) : k ≤ n := by
  induction m <;> omega

theorem Mask.groupIndex_lt {n k : Nat} (m : Mask n k) (i : Fin n) :
    (m.groupIndex i).2 < if (m.groupIndex i).1 then k else n - k := by
  induction m with
  | zero => exact Fin.elim0 i
  | @skip n k t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Mask.groupIndex] using (show n - k < n + 1 - k by have := t.weight_le; omega)
    · simpa [Mask.groupIndex] using (ih j).trans_le (by split <;> omega)
  | @take n k t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Mask.groupIndex]
    · simpa [Mask.groupIndex] using (ih j).trans_le (by split <;> omega)

theorem Mask.groupIndex_injective {n k : Nat} (m : Mask n k) :
    Function.Injective m.groupIndex := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | @skip n k t ih =>
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · intro h
      have hj := t.groupIndex_lt j
      simp [Mask.groupIndex] at h
      rw [← h] at hj
      simp at hj
    · intro h
      have hi := t.groupIndex_lt i
      simp [Mask.groupIndex] at h
      rw [h] at hi
      simp at hi
    · intro h
      exact congrArg Fin.castSucc (ih (by simpa [Mask.groupIndex] using h))
  | @take n k t ih =>
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · intro h
      have hj := t.groupIndex_lt j
      simp [Mask.groupIndex] at h
      rw [← h] at hj
      simp at hj
    · intro h
      have hi := t.groupIndex_lt i
      simp [Mask.groupIndex] at h
      rw [h] at hi
      simp at hi
    · intro h
      exact congrArg Fin.castSucc (ih (by simpa [Mask.groupIndex] using h))

theorem Mask.groupIndex_flag {n k : Nat} (m : Mask n k) (i : Fin n) :
    (m.groupIndex i).1 = m.asBitVec.getLsbD i.val := by
  induction m with
  | zero => exact Fin.elim0 i
  | skip t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Mask.groupIndex, Mask.asBitVec, Fin.lastCases_last, Fin.val_last,
        BitVec.getLsbD_cons, ite_true]
    · simpa only [Mask.groupIndex, Mask.asBitVec, Fin.lastCases_castSucc, Fin.val_castSucc,
        BitVec.getLsbD_cons, j.isLt.ne, ite_false] using ih j
  | take t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Mask.groupIndex, Mask.asBitVec, Fin.lastCases_last, Fin.val_last,
        BitVec.getLsbD_cons, ite_true]
    · simpa only [Mask.groupIndex, Mask.asBitVec, Fin.lastCases_castSucc, Fin.val_castSucc,
        BitVec.getLsbD_cons, j.isLt.ne, ite_false] using ih j

def Mask.splitIndex {n k : Nat} (m : Mask n k) (i : Fin n) : Fin k ⊕ Fin (n - k) :=
  if h : (m.groupIndex i).1 then
    Sum.inl ⟨(m.groupIndex i).2, by simpa only [h, ite_true] using m.groupIndex_lt i⟩
  else
    Sum.inr ⟨(m.groupIndex i).2, by simpa [h] using m.groupIndex_lt i⟩

theorem Mask.splitIndex_injective {n k : Nat} (m : Mask n k) :
    Function.Injective m.splitIndex := by
  intro i j h
  apply m.groupIndex_injective
  unfold Mask.splitIndex at h
  split at h <;> split at h <;> simp_all [Prod.ext_iff]

noncomputable def Mask.wires {n k : Nat} (m : Mask n k) : Fin n ≃ Fin k ⊕ Fin (n - k) := by
  apply Equiv.ofBijective m.splitIndex
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨m.splitIndex_injective, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have := m.weight_le
  omega

def Mask.scatter {n k : Nat} {α : Type} (m : Mask n k) (left right : Nat → α)
    (i : Fin n) : α :=
  let j := m.groupIndex i
  if j.1 then left j.2 else right j.2

theorem Mask.scatter_eq {n k : Nat} {α : Type} (m : Mask n k) (left right : Nat → α)
    (i : Fin n) :
    m.scatter left right i =
      (m.wires i).elim (fun j => left j.val) (fun j => right j.val) := by
  change _ = (m.splitIndex i).elim _ _
  unfold Mask.scatter Mask.splitIndex
  split <;> rename_i h <;> simp [h]

open Network

/-- A packed plane for a fixed palette on the two groups, in coarse-mask rank order. -/
def scatterPlane (left right : Nat → Bool) : (n k wire : Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, 0, wire => (if right wire then 1 else 0)
  | n + 1, k + 1, wire =>
    let low := Nat.fast_choose n (k + 1)
    let high := Nat.fast_choose n k
    if wire = n then
      appendBitmap low (if right (n - (k + 1)) then 2 ^ low - 1 else 0)
        (if left k then 2 ^ high - 1 else 0)
    else
      appendBitmap low (scatterPlane left right n (k + 1) wire)
        (scatterPlane left right n k wire)

theorem stripe_bit {size i : Nat} (hi : i < size) (b : Bool) :
    (if b then 2 ^ size - 1 else 0 : Nat).testBit i = b := by
  cases b <;> simp [Nat.testBit_two_pow_sub_one, hi]

theorem Mask.scatter_zero {n : Nat} (m : Mask n 0) {α : Type} (left right : Nat → α)
    (i : Fin n) : m.scatter left right i = right i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | skip m =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Mask.scatter, Mask.groupIndex]
    · simpa only [Mask.scatter, Mask.groupIndex, Fin.lastCases_castSucc, Fin.val_castSucc] using
        Mask.scatter_zero m left right j

theorem scatterPlane_rank (left right : Nat → Bool) {n k : Nat} (m : Mask n k) (i : Fin n) :
    (scatterPlane left right n k i.val).testBit m.rank = m.scatter left right i := by
  induction m with
  | zero => exact Fin.elim0 i
  | @skip n k m ih =>
    cases k with
    | zero =>
      have hr : (Mask.skip m).rank = 0 := by
        have h := (Mask.skip m).rank_lt
        simp only [Nat.choose_zero_right] at h
        omega
      rw [hr, (Mask.skip m).scatter_zero, scatterPlane]
      cases right i.val <;> rfl
    | succ k =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [scatterPlane, ← Nat.choose_eq_fast_choose, Fin.val_last, ite_true,
          Mask.rank, Mask.scatter, Mask.groupIndex, Fin.lastCases_last, Bool.false_eq_true, ite_false]
        rw [appendBitmap_testBit_low _ _ _ _ m.rank_lt, stripe_bit m.rank_lt]
      · have hne := j.isLt.ne
        simp only [scatterPlane, ← Nat.choose_eq_fast_choose, Fin.val_castSucc, hne, ite_false,
          Mask.rank, Mask.scatter, Mask.groupIndex, Fin.lastCases_castSucc]
        rw [appendBitmap_testBit_low _ _ _ _ m.rank_lt]
        exact ih j
  | @take n k m ih =>
    let low := n.choose (k+1)
    have hlo : low ≤ low + m.rank := Nat.le_add_right _ _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [scatterPlane, ← Nat.choose_eq_fast_choose, Fin.val_last, ite_true, Mask.rank,
        Mask.scatter, Mask.groupIndex, Fin.lastCases_last]
      rw [appendBitmap_testBit_high _ _ _ _ hlo, Nat.add_sub_cancel_left, stripe_bit m.rank_lt]
    · simp only [scatterPlane, ← Nat.choose_eq_fast_choose, Fin.val_castSucc, j.isLt.ne, ite_false,
        Mask.rank, Mask.scatter, Mask.groupIndex, Fin.lastCases_castSucc]
      rw [appendBitmap_testBit_high _ _ _ _ hlo, Nat.add_sub_cancel_left]
      exact ih j

theorem scatterPlane_unrank (left right : Nat → Bool) {n k : Nat}
    (r : Fin (n.choose k)) (i : Fin n) :
    (scatterPlane left right n k i.val).testBit r.val = (unrank n k r).scatter left right i := by
  rw [← scatterPlane_rank]
  exact congrArg (fun j : Fin (n.choose k) => (scatterPlane left right n k i.val).testBit j.val)
    (rank_unrank r).symm

noncomputable def weightOrdinal (n k : Nat) : Fin (n.choose k) ≃ Cube.Slotnet61.WeightMask n k := by
  apply Equiv.ofBijective (fun r => ⟨unrankBits n k r.val, unrankBits_cpop r⟩)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    exact ⟨⟨rankBits n k x.val, rankBits_lt _ x.property⟩, Subtype.ext (unrankBits_rankBits _ x.property)⟩
  · rw [Cube.Slotnet61.weightMask_card, Fintype.card_fin]

end Rubik.PackedChoose
