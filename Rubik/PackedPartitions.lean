module
public import Rubik.PackedFieldPerm
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Network

open Finset Rubik.PackedDigits

/-- Check the disjointness and coverage of a list of packed sets. -/
def checkPackedPartition (target : Nat) : List Nat → Nat → Bool
  | [], seen => seen == target
  | mask :: rest, seen =>
    (seen &&& mask) == 0 && forceNat (seen ||| mask) (checkPackedPartition target rest)

private theorem checkPackedPartition_count (target : Nat) (sets : List Nat) (seen i : Nat)
    (checked : checkPackedPartition target sets seen = true) :
    (seen.testBit i).toNat + (sets.map fun s => (s.testBit i).toNat).sum =
      (target.testBit i).toNat := by
  induction sets generalizing seen with
  | nil =>
    have same : seen = target := beq_iff_eq.mp checked
    simp [same]
  | cons s rest ih =>
    simp only [checkPackedPartition, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at checked
    have empty := congrArg (fun a : Nat => a.testBit i) checked.1
    simp only [Nat.testBit_and, Nat.zero_testBit] at empty
    have count := ih (seen ||| s) checked.2
    simp only [Nat.testBit_or] at count
    simp only [List.map_cons, List.sum_cons]
    cases a : seen.testBit i <;> cases b : s.testBit i <;> simp [a, b] at empty count ⊢ <;> omega

/-- Decode a packed set on the tail index domain. -/
def lanesOf {n : Nat} (mask : Nat) : Finset (Fin n) :=
  univ.filter fun y => mask.testBit y.val

theorem checkPackedPartition_sound {n : Nat} (target : Nat) (sets : List Nat)
    (checked : checkPackedPartition target sets 0 = true) :
    ((univ : Finset (Fin sets.length)).biUnion (fun idx => lanesOf (n := n) sets[idx.val]) =
      lanesOf target) ∧
      (↑(univ : Finset (Fin sets.length)) : Set (Fin sets.length)).PairwiseDisjoint
        (fun idx => lanesOf (n := n) sets[idx.val]) := by
  have count (y : Fin n) :
      (univ.filter (fun idx : Fin sets.length => sets[idx.val].testBit y.val)).card =
        (target.testBit y.val).toNat := by
    have got := checkPackedPartition_count target sets 0 y.val checked
    simp only [Nat.zero_testBit, Bool.toNat_false, zero_add] at got
    rw [card_filter]
    have h : (List.ofFn (fun idx : Fin sets.length => (sets[idx.val].testBit y.val).toNat)) =
        sets.map (fun s => (s.testBit y.val).toNat) := by
      calc
        _ = (List.ofFn (fun idx : Fin sets.length => sets[idx.val])).map
            (fun s => (s.testBit y.val).toNat) := by rw [List.map_ofFn]; rfl
        _ = _ := by rw [List.ofFn_getElem]
    rw [← h, List.sum_ofFn] at got
    exact (sum_congr rfl fun j _ => by cases sets[j.val].testBit y.val <;> rfl).trans got
  constructor
  · ext y
    simp only [mem_biUnion, mem_univ, true_and, lanesOf, mem_filter]
    have relevant : ((univ.filter fun idx : Fin sets.length => sets[idx.val].testBit y.val).Nonempty) ↔
        ∃ idx : Fin sets.length, sets[idx.val].testBit y.val = true := by
      simp [Finset.Nonempty]
    rw [← relevant, ← card_pos, count]
    cases target.testBit y.val <;> decide
  · intro a _ b _ diff
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have hasA : sets[a.val].testBit y.val = true := (mem_filter.mp hy).2
    have hasB : sets[b.val].testBit y.val = true := (mem_filter.mp hy').2
    have includePair : ({a,b} : Finset (Fin sets.length)) ⊆
        univ.filter (fun idx : Fin sets.length => sets[idx.val].testBit y.val) := by
      intro idx h
      simp only [mem_insert, mem_singleton] at h
      obtain rfl | rfl := h
      · exact mem_filter.mpr ⟨mem_univ _, hasA⟩
      · exact mem_filter.mpr ⟨mem_univ _, hasB⟩
    have bound := card_le_card includePair
    rw [card_pair diff, count] at bound
    cases h : target.testBit y.val <;>
      simp only [h, Bool.toNat_false, Bool.toNat_true] at bound <;> omega


end Rubik.Network
