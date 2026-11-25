module

public import Rubik.OddHTMVectorRank
public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! A bitmap for one image of a permutation can be assembled from its
factorial-rank blocks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network

abbrev ImagePlanes (n : Nat) := Fin n → Fin n → Nat

def ImagePlanes.Sound {n : Nat} (planes : ImagePlanes n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (position label : Fin n),
    (planes position label).testBit ((permIndex n) p).val = decide (p position = label)

def ImagePlanes.block {n : Nat} (lower : ImagePlanes n) (position label head : Fin (n + 1)) : Nat :=
  Fin.cases (if head = label then 2 ^ n.factorial - 1 else 0)
    (fun j => Fin.cases 0 (lower j) (Equiv.swap 0 head label)) position

def ImagePlanes.lift {n : Nat} (lower : ImagePlanes n) : ImagePlanes (n + 1) :=
  fun position label => packRows n.factorial (List.ofFn (lower.block position label))

theorem ImagePlanes.Sound.lift {n : Nat} {lower : ImagePlanes n} (prev : lower.Sound) :
    lower.lift.Sound := by
  intro p position label
  obtain ⟨⟨head, tail⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
  rw [ImagePlanes.lift, permIndex_decomposed,
    Nat.add_comm ((permIndex n) tail).val (n.factorial * head.val)]
  rw [packRows_testBit n.factorial _ _ _ ((permIndex n) tail).isLt]
  have headIndex : head.val < (List.ofFn (lower.block position label)).length := by
    simpa only [List.length_ofFn] using head.isLt
  rw [List.getElem?_eq_getElem headIndex, Option.getD_some, List.getElem_ofFn]
  by_cases hzero : position.val = 0
  · have atZero : position = 0 := Fin.ext hzero
    subst position
    simp only [ImagePlanes.block, Fin.cases_zero, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.eta]
    by_cases same : head = label
    · simp only [same, ite_true, Nat.testBit_two_pow_sub_one, decide_eq_true ((permIndex n) tail).isLt,
        decide_true]
    · simp only [same, ite_false, Nat.zero_testBit, decide_false]
  · obtain ⟨index, idx⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    let j : Fin n := ⟨index, by have := position.isLt; omega⟩
    have atSucc : position = j.succ := Fin.ext idx
    simp only [atSucc, ImagePlanes.block, Fin.cases_succ, Equiv.Perm.decomposeFin_symm_apply_succ, Fin.eta]
    have comparison :
        (Equiv.swap (0 : Fin (n+1)) head (tail j).succ = label) ↔
          ((tail j).succ = Equiv.swap 0 head label) := by
      exact (Equiv.swap (0 : Fin (n+1)) head).symm_apply_eq
    simp only [comparison]
    generalize Equiv.swap (0 : Fin (n+1)) head label = target
    by_cases htarget : target.val = 0
    · have targetZero : target = 0 := Fin.ext htarget
      simp only [targetZero, Fin.cases_zero, Nat.zero_testBit, Fin.succ_ne_zero, decide_false]
    · obtain ⟨value, hv⟩ := Nat.exists_eq_succ_of_ne_zero htarget
      let k : Fin n := ⟨value, by have := target.isLt; omega⟩
      have targetSucc : target = k.succ := Fin.ext hv
      simp only [targetSucc, Fin.cases_succ, Fin.succ_inj]
      exact prev tail j k

theorem ImagePlanes.Sound.of_lift {n : Nat} {lower : ImagePlanes n} {planes : ImagePlanes (n+1)}
    (prev : lower.Sound) (checked : (List.finRange (n+1)).all (fun pos =>
      (List.finRange (n+1)).all fun out => planes pos out == lower.lift pos out) = true) :
    planes.Sound := by
  intro p pos out
  have mask := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked pos (List.mem_finRange pos)) out (List.mem_finRange out))
  rw [mask]
  exact prev.lift p pos out

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
