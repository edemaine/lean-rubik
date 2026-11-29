module

public import Rubik.PackedChoose
public import Rubik.PackedBitPerm
import Mathlib.Tactic

/-! The bit plane for one wire, indexed by fixed-popcount ordinals. The
recurrence concatenates the two contiguous ordinal intervals at each wire. -/

@[expose] public section

namespace Rubik.PackedChoose

def plane : (n k wire : Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, k + 1, wire =>
    let border := Nat.fast_choose n (k + 1)
    if wire = n then
      (2 ^ Nat.fast_choose n k - 1) <<< border
    else plane n (k + 1) wire ||| (plane n k wire <<< border)

private theorem bitAbove (n k wire i : Nat) (hi : n.choose k ≤ i) :
    (plane n k wire).testBit i = false := by
  induction n generalizing k i with
  | zero => simp [plane]
  | succ n ih =>
    cases k with
    | zero => simp [plane]
    | succ k =>
      have ht := Nat.choose_succ_succ' n k
      have hlo : n.choose (k + 1) ≤ i := by omega
      have hup : n.choose k ≤ i - n.choose (k + 1) := by omega
      rw [plane]
      simp only [← Nat.choose_eq_fast_choose]
      split
      · simp only [Nat.testBit_shiftLeft,
          Nat.testBit_two_pow_sub_one, hlo, decide_true, Bool.true_and,
          decide_eq_false (not_lt_of_ge hup)]
      · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, hlo, decide_true,
          Bool.true_and, ih _ _ hlo, ih _ _ hup, Bool.false_or]

theorem testBit_plane_rank {n k : Nat} (m : Mask n k) (wire : Nat) :
    (plane n k wire).testBit m.rank = m.asBitVec.getLsbD wire := by
  induction m with
  | zero => simp [plane, Mask.asBitVec]
  | @skip n k m ih =>
    cases k with
    | zero =>
      have he : plane n 0 wire = 0 := by cases n <;> rfl
      have ih' : m.asBitVec.getLsbD wire = false := by simpa only [he, Nat.zero_testBit] using ih.symm
      simp only [plane, Mask.asBitVec, BitVec.getLsbD_cons, Nat.zero_testBit, ih', ite_self]
    | succ k =>
      have hn : ¬ n.choose (k + 1) ≤ m.rank := Nat.not_le_of_lt m.rank_lt
      simp only [plane, ← Nat.choose_eq_fast_choose, Mask.rank, Mask.asBitVec, BitVec.getLsbD_cons]
      by_cases h : wire = n
      · simp only [h, ite_true, Nat.testBit_shiftLeft, hn, decide_false, Bool.false_and]
      · simp only [h, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft, hn,
          decide_false, Bool.false_and, Bool.or_false, ih]
  | @take n k m ih =>
    let l := n.choose (k + 1)
    have hlo : l ≤ l + m.rank := Nat.le_add_right _ _
    have hs : l + m.rank - l = m.rank := by omega
    have hzero := bitAbove n (k + 1) wire (l + m.rank) hlo
    simp only [plane, ← Nat.choose_eq_fast_choose, Mask.rank, Mask.asBitVec, BitVec.getLsbD_cons]
    change (if wire = n then (2 ^ n.choose k - 1) <<< l
      else plane n (k + 1) wire ||| (plane n k wire <<< l)).testBit (l + m.rank) = _
    by_cases h : wire = n
    · simp only [h, ite_true, Nat.testBit_shiftLeft, hlo, decide_true, Bool.true_and, hs,
        Nat.testBit_two_pow_sub_one, m.rank_lt]
    · simp only [h, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft, hlo,
        decide_true, Bool.true_and, hs, hzero, Bool.false_or, ih]

theorem testBit_plane_unrank {n k : Nat} (i : Fin (n.choose k)) (wire : Nat) :
    (plane n k wire).testBit i.val = (unrank n k i).asBitVec.getLsbD wire := by
  have h := congrArg (fun j : Fin (n.choose k) => j.val) (rank_unrank i)
  change (unrank n k i).rank = i.val at h
  rw [← h, testBit_plane_rank]

open PackedBitPerm

/-- Check a switch network on all fixed-popcount masks by comparing one bit
plane per wire. The interval check excludes routing a used lane to padding. -/
def checkRewire (n k : Nat) (ss : List Layer) (p : Fin n → Fin n) : Bool :=
  let used := 2 ^ Nat.fast_choose n k - 1
  ss.all (fun s => (s.lower &&& (s.lower <<< s.distance)) == 0) &&
  (PackedBitPerm.apply ss used == used) &&
  (List.finRange n).all (fun i =>
    PackedBitPerm.apply ss (plane n k i.val) == plane n k (p i).val)

theorem checkRewire_sound {n k : Nat} (ss : List Layer) (p : Fin n → Fin n)
    (verified : checkRewire n k ss p = true) (m out : Mask n k)
    (spec : ∀ i : Fin n, out.asBitVec.getLsbD i.val = m.asBitVec.getLsbD (p i).val)
    (bitmap : Nat) :
    (PackedBitPerm.apply ss bitmap).testBit m.rank = bitmap.testBit out.rank := by
  simp only [checkRewire, Bool.and_eq_true, beq_iff_eq,
    ← Nat.choose_eq_fast_choose] at verified
  have hv : ∀ s ∈ ss, s.valid := fun s hs => beq_iff_eq.mp (List.all_eq_true.mp verified.1.1 s hs)
  let fetched := source ss m.rank
  have hbound : fetched < n.choose k := by
    have H := congrArg (fun x => Nat.testBit x m.rank) verified.1.2
    rwa [testBit_apply ss hv, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true m.rank_lt, decide_eq_true_eq] at H
  let pos : Fin (n.choose k) := ⟨fetched, hbound⟩
  have hmatch : (unrank n k pos).asBitVec = out.asBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let w : Fin n := ⟨i, hi⟩
    have h := beq_iff_eq.mp (List.all_eq_true.mp verified.2 w (List.mem_finRange w))
    have hb := congrArg (fun x => Nat.testBit x m.rank) h
    rw [testBit_apply ss hv] at hb
    change (plane n k w.val).testBit pos.val = (plane n k (p w).val).testBit m.rank at hb
    rw [testBit_plane_unrank pos, testBit_plane_rank, ← spec w] at hb
    exact hb
  have h := congrArg (rankBits n k) hmatch
  rw [rankBits_asBitVec, rankBits_asBitVec] at h
  have hr := congrArg (fun j : Fin (n.choose k) => j.val) (rank_unrank pos)
  change (unrank n k pos).rank = fetched at hr
  rw [hr] at h
  rw [testBit_apply ss hv]
  exact congrArg bitmap.testBit h

end Rubik.PackedChoose
