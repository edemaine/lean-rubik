module

public import Rubik.Network
public meta import Rubik.Network
import Mathlib.Tactic

/-! The eight-stage two-face sorter of §4.6 and its six-use bound. -/

@[expose] public section

namespace Rubik.Network

def CanSolveWithin {S : Type*} (stages : List (Equiv.Perm S)) (target q : S) (budget : ℕ) :
    Prop :=
  ∃ selected : List (Equiv.Perm S),
    selected.Sublist stages ∧ selected.length ≤ budget ∧ eval id selected q = target

/-- Backward coverage with a limit on the number of stages taken. -/
def coverageWithin {S : Type*} [BEq S] [Hashable S] :
    List (Equiv.Perm S) → S → ℕ → Std.HashSet S
  | [], target, _ => (∅ : Std.HashSet S).insert target
  | _ :: ps, target, 0 => coverageWithin ps target 0
  | p :: ps, target, k + 1 =>
    (coverageWithin ps target (k + 1)).insertMany
      ((coverageWithin ps target k).toList.map p.symm)

theorem mem_coverageWithin {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]
    (stages : List (Equiv.Perm S)) (target q : S) (budget : ℕ) :
    q ∈ coverageWithin stages target budget ↔ CanSolveWithin stages target q budget := by
  induction stages generalizing q budget with
  | nil => simp [coverageWithin, CanSolveWithin, eq_comm (a := target) (b := q)]
  | cons p ps ih =>
    cases budget with
    | zero =>
      simp only [coverageWithin, ih]
      constructor
      · rintro ⟨steps, hs, hlen, hsolve⟩
        exact ⟨steps, hs.cons p, hlen, hsolve⟩
      · rintro ⟨steps, hs, hlen, hsolve⟩
        have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
        subst steps
        exact ⟨[], List.nil_sublist _, hlen, hsolve⟩
    | succ k =>
      simp only [coverageWithin, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
        List.mem_map, Std.HashSet.mem_toList, Equiv.symm_apply_eq, ih, CanSolveWithin]
      constructor
      · rintro (⟨steps, hs, hlen, hsolve⟩ | ⟨r, ⟨steps, hs, hlen, hsolve⟩, rfl⟩)
        · exact ⟨steps, hs.cons p, hlen, hsolve⟩
        · exact ⟨p :: steps, hs.cons_cons p, Nat.succ_le_succ hlen, by
            simpa only [eval_cons, Equiv.Perm.mul_apply, id_eq] using hsolve⟩
      · rintro ⟨steps, hs, hlen, hsolve⟩
        cases hs with
        | cons _ hs => exact Or.inl ⟨_, hs, hlen, hsolve⟩
        | cons_cons _ hs =>
          refine Or.inr ⟨p q, ⟨_, hs, Nat.le_of_succ_le_succ hlen, ?_⟩, rfl⟩
          simpa only [eval_cons, Equiv.Perm.mul_apply, id_eq] using hsolve

/-- A cycle `(a,b,c)` is represented as two transpositions in application order. -/
def twoFaceSwaps : List (List (Fin 8 × Fin 8)) :=
  [[(1, 2), (1, 4)], [(1, 4), (1, 7)], [(1, 4), (1, 2)], [(1, 2), (1, 7)],
   [(0, 7), (0, 4)], [(1, 2), (1, 6)], [(2, 4), (2, 5)], [(0, 3), (0, 4)]]

theorem twoFace_length : twoFaceSwaps.length = 8 := by decide

private theorem twoFace_check :
    (List.finRange 256).all (fun i =>
      let q := BitVec.ofNat 8 i.val
      if q.cpop.toNat = 4 then
        (coverageWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) 6).contains q
      else true) = true := by
  decide +native

/-- Every placement of four selected stickers among eight wires is routed
to the first face with at most six of the eight stages. -/
theorem twoFace_six (q : BitVec 8) (hq : q.cpop.toNat = 4) :
    CanSolveWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) q 6 := by
  apply (mem_coverageWithin _ _ _ _).mp
  let i : Fin 256 := ⟨q.toNat, q.isLt⟩
  have hc := List.all_eq_true.mp twoFace_check i (List.mem_finRange i)
  change (if (BitVec.ofNat 8 q.toNat).cpop.toNat = 4 then
    (coverageWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) 6).contains (BitVec.ofNat 8 q.toNat)
    else true) = true at hc
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hq, ite_true, Std.HashSet.contains_iff_mem] using hc


/-- Six applications are needed in the worst case for this eight-stage list. -/
theorem twoFace_six_sharp :
    ∃ q : BitVec 8, q.cpop.toNat = 4 ∧
      ¬ CanSolveWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) q 5 := by
  refine ⟨228, by decide, ?_⟩
  have hc : (coverageWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) 5).contains 228 =
      false := by decide +native
  intro h
  have ht : (coverageWithin (bitNetwork twoFaceSwaps) (15 : BitVec 8) 5).contains 228 = true :=
    Std.HashSet.contains_iff_mem.mpr ((mem_coverageWithin _ _ _ _).mpr h)
  have hf : false = true := hc.symm.trans ht
  cases hf

end Rubik.Network
