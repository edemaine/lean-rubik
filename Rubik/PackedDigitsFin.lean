module

public import Rubik.PackedFieldPerm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Finite functions represented by consecutive digits of one natural number. -/

@[expose] public section

namespace Rubik.PackedDigits

def encodeFin {n : Nat} (width : Nat) (f : Fin n → Nat) : Nat :=
  encode width (List.ofFn f)

theorem digit_encodeFin {n : Nat} (width : Nat) (f : Fin n → Nat)
    (h : ∀ i, f i < 2 ^ width) (i : Fin n) :
    digit width i.val (encodeFin width f) = f i := by
  rw [encodeFin, digit_encode]
  · simp [i.isLt]
  · simpa only [List.mem_ofFn, forall_exists_index] using fun x i (he : f i = x) => he ▸ h i

theorem digit_encodeFin_of_le {n : Nat} (width : Nat) (f : Fin n → Nat)
    (h : ∀ i, f i < 2 ^ width) (i : Nat) (hi : n ≤ i) :
    digit width i (encodeFin width f) = 0 := by
  unfold encodeFin
  rw [digit_encode]
  · simp [Nat.not_lt.mpr hi]
  · simpa only [List.mem_ofFn, forall_exists_index] using fun x i (he : f i = x) => he ▸ h i

theorem encodeFin_add {n : Nat} (width : Nat) (f g : Fin n → Nat) :
    encodeFin width (fun i => f i + g i) = encodeFin width f + encodeFin width g := by
  unfold encodeFin
  rw [← encode_add _ _ _ (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

theorem encodeFin_mul {n : Nat} (width scale : Nat) (f : Fin n → Nat) :
    encodeFin width (fun i => scale * f i) = scale * encodeFin width f := by
  unfold encodeFin
  rw [← encode_mul]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

theorem encodeFin_zero (width n : Nat) : encodeFin width (fun _ : Fin n => 0) = 0 := by
  simpa only [Nat.zero_mul] using encodeFin_mul width 0 (fun _ : Fin n => 0)

theorem encodeFin_sum {n : Nat} {A : Type*} (width : Nat) (s : Finset A) (f : A → Fin n → Nat) :
    encodeFin width (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, encodeFin width (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [encodeFin_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, encodeFin_add, ih]

theorem eq_of_digit_eq {width : Nat} (hw : 0 < width) {a b : Nat}
    (h : ∀ i, digit width i a = digit width i b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have eq : width * (i / width) + i % width = i := by
    simpa [Nat.add_comm] using Nat.mod_add_div i width
  rw [← eq, ← digit_testBit _ _ _ _ (Nat.mod_lt _ hw),
    ← digit_testBit _ _ b _ (Nat.mod_lt _ hw), h]

theorem encodeFin_testBit {lanes : Nat} (width : Nat) (f : Fin lanes → Nat)
    (h : ∀ i, f i < 2 ^ width) (i j : Nat) (hj : j < width) :
    (encodeFin width f).testBit (width * i + j) =
      if hi : i < lanes then (f ⟨i, hi⟩).testBit j else false := by
  rw [← digit_testBit _ _ _ _ hj]
  split
  · rw [digit_encodeFin width f h ⟨i, by assumption⟩]
  · rw [digit_encodeFin_of_le width f h _ (by omega), Nat.zero_testBit]

theorem encodeFin_masked {lanes : Nat} (bits data : Nat) :
    data &&& Network.spreadRows (bits + 1) lanes (2 ^ bits) =
      encodeFin (bits + 1) (fun i : Fin lanes =>
        2 ^ bits * (data.testBit ((bits + 1) * i.val + bits)).toNat) := by
  have hb (i : Fin lanes) :
      2 ^ bits * (data.testBit ((bits + 1) * i.val + bits)).toNat < 2 ^ (bits + 1) := by
    cases data.testBit ((bits + 1) * i.val + bits) <;>
      simp [Bool.toNat, pow_succ]
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / (bits + 1)
  let j := k % (bits + 1)
  have hj : j < bits + 1 := Nat.mod_lt _ (by omega)
  have hk : k = (bits + 1) * i + j := by
    simpa only [i, j, Nat.add_comm] using (Nat.mod_add_div k (bits + 1)).symm
  rw [hk, Nat.testBit_and, encodeFin_testBit _ _ hb _ _ hj,
    Network.spreadRows_eq (by omega), Network.packRows_testBit _ _ _ _ hj]
  by_cases hi : i < lanes
  · simp only [List.getElem?_replicate, hi, dite_true, ite_true, Option.getD_some,
      Nat.testBit_two_pow]
    by_cases he : bits = j
    · rw [← he]
      cases data.testBit ((bits + 1) * i + bits) <;>
        simp [Bool.toNat]
    · simp only [he, decide_false, Bool.and_false]
      cases data.testBit ((bits + 1) * i + bits) <;>
        simp [Bool.toNat, he]
  · simp [hi]

theorem encodeFin_drop_guard {lanes : Nat} (bits data : Nat) :
    (data &&& Network.spreadRows (bits + 1) lanes (2 ^ bits)) >>> bits =
      encodeFin (bits + 1) (fun i : Fin lanes =>
        (data.testBit ((bits + 1) * i.val + bits)).toNat) := by
  rw [encodeFin_masked, encodeFin_mul, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

open Network

/-- Restrict the permutation to its entire finite lane space. -/
def permuteFields {n : Nat} (w : Nat) (s : List (Fin n × Fin n)) (data : Nat) : Nat :=
  preimageFields w s data % 2 ^ (2 ^ w * 2 ^ n)

theorem permuteFields_encodeFin {n : Nat} (w : Nat) (s : List (Fin n × Fin n))
    (f : Fin (2 ^ n) → Nat) (h : ∀ i, f i < 2 ^ (2 ^ w)) :
    permuteFields w s (encodeFin (2 ^ w) f) =
      encodeFin (2 ^ w) (fun i => f (Rubik.eval bitSwap s (BitVec.ofFin i)).toFin) := by
  apply eq_of_digit_eq (Nat.two_pow_pos _)
  intro i
  by_cases hi : i < 2 ^ n
  · let k : BitVec n := ⟨i, hi⟩
    have ht : digit (2 ^ w) i (permuteFields w s (encodeFin (2 ^ w) f)) =
        digit (2 ^ w) i (preimageFields w s (encodeFin (2 ^ w) f)) := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 2 ^ w
      · rw [digit_testBit _ _ _ _ hj, digit_testBit _ _ _ _ hj,
          permuteFields, Nat.testBit_mod_two_pow]
        have hk : 2 ^ w * i + j < 2 ^ w * 2 ^ n := by
          calc
            _ < 2 ^ w * (i + 1) := by rw [Nat.mul_succ]; omega
            _ ≤ _ := Nat.mul_le_mul_left _ hi
        simp [hk]
      · simp only [digit, Nat.testBit_mod_two_pow, hj, decide_false, Bool.false_and]
    rw [ht, show i = k.toNat from rfl, digit_preimageFields]
    exact (digit_encodeFin _ f h (Rubik.eval bitSwap s k).toFin).trans
      (digit_encodeFin _ (fun j => f (Rubik.eval bitSwap s (BitVec.ofFin j)).toFin)
        (fun j => h (Rubik.eval bitSwap s (BitVec.ofFin j)).toFin) k.toFin).symm
  · rw [digit_encodeFin_of_le _ _ (fun j => h (Rubik.eval bitSwap s (BitVec.ofFin j)).toFin) _ (by omega)]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 2 ^ w
    · rw [digit_testBit _ _ _ _ hj, permuteFields, Nat.testBit_mod_two_pow]
      have hn : ¬2 ^ w * i + j < 2 ^ w * 2 ^ n := by
        have := Nat.mul_le_mul_left (2 ^ w) (Nat.le_of_not_lt hi)
        omega
      simp [hn]
    · simp [digit, Nat.testBit_mod_two_pow, hj]

end Rubik.PackedDigits
