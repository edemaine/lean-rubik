module

public import Rubik.OddHTMCanonicalSelection
public import Rubik.OddHTMJobCount
import Mathlib.Data.List.Enum
import Mathlib.Tactic

/-! Interpret the corner-twist contribution for each canonical edge key
using the axial symmetries that fix the edge key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem testBit_foldr {A : Type} (p : A → Bool) (xs : List A) (i : Nat)
    (hi : i < xs.length) :
    (xs.foldr (fun x n => 2 * n + (p x).toNat) 0).testBit i = p xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.foldr_cons]
    let n := xs.foldr (fun x n => 2 * n + (p x).toNat) 0
    have he : 2 * n + (p x).toNat = Nat.bit (p x) n := by
      cases p x <;> simp [Nat.bit]
    change (2 * n + (p x).toNat).testBit i = _
    rw [he]
    cases i with
    | zero => rw [Nat.testBit_bit_zero, List.getElem_cons_zero]
    | succ i =>
      rw [Nat.testBit_bit_succ, List.getElem_cons_succ, ih]

private theorem axialJobKey_edge (a : PositionPerm) (edge : CoverKey) (b : TwistKey) :
    (axialJobKey a edge b).1 = (axialPrepare (coverView a) edge.1).key edge.2 := rfl

private theorem axialJobKey_twist (a : PositionPerm) (edge : CoverKey) (b : TwistKey) :
    (axialJobKey a edge b).2 = (axialJobView a).twist (extendTwists b) := rfl

theorem countCanonicalTwists_eq (edge : CoverKey) :
    countCanonicalTwists (axialSymmetries.map axialJobView)
      (stabilizerMask (preparedAxialViews[edge.1.toNat]?.getD []) edge) =
    (twistVectors 7).countP (fun b => (axialSymmetries.filter fun a =>
      (axialJobKey a edge b).1 == edge).all fun a =>
        twistCode b ≤ twistCode (axialJobKey a edge b).2) := by
  unfold countCanonicalTwists
  simp only [preparedAxialViews_lookup, stabilizerMask, axialJobKey_edge, axialJobKey_twist]
  generalize axialSymmetries = axes
  apply List.countP_congr
  intro b _
  simp only [List.all_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq,
    forall_exists_index, and_imp, Prod.forall]
  constructor
  · intro h a ha hfixed
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm : (axialJobView axes[i], i) ∈ (axes.map axialJobView).zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hi, ?_⟩
      simp
    refine decide_eq_true (h _ _ i hm ?_ rfl)
    rw [testBit_foldr _ _ i (by simpa using hi), List.getElem_map]
    exact hfixed
  · intro h result view i hm hbit hv
    subst result
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_zipIdx, List.length_map] at hj
    simp only [List.getElem_zipIdx, List.getElem_map, Nat.zero_add, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [testBit_foldr _ _ j (by simpa using hj), List.getElem_map] at hbit
    exact of_decide_eq_true (h _ (List.getElem_mem hj) hbit)

theorem twistVectors_nodup (n : ℕ) : (twistVectors n).Nodup := by
  induction n with
  | zero => simp [twistVectors]
  | succ n ih =>
    rw [twistVectors, List.nodup_flatMap]
    constructor
    · intro b _
      apply ih.map
      intro f g h
      exact congrArg Fin.tail h
    · have hd : ([0, 1, 2] : List CornerTwist).Nodup := by decide
      exact hd.imp fun {a b} hab f hfa hfb => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hfa
        obtain ⟨v, _, he⟩ := List.mem_map.mp hfb
        exact hab ((by simpa only [Fin.cons_zero] using congrFun he 0 : b = a).symm)

end Rubik.Cube.Odd.HTM
