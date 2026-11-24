module

public import Rubik.OddHTMCanonicalCount
import Mathlib.Tactic

/-! The prepared edge table computes the least edge code in an axial orbit. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem le_foldl_min {A : Type} (f : A → ℕ) (xs : List A) (base bound : ℕ) :
    bound ≤ xs.foldl (fun n x => min n (f x)) base ↔
      bound ≤ base ∧ ∀ x ∈ xs, bound ≤ f x := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih => simp [ih, le_min_iff, and_assoc]

private theorem lookup_maskTable {n : ℕ} {A : Type} (f : BitVec n → A) (m : BitVec n)
    (base : A) : (maskTable f)[m.toNat]?.getD base = f m := by
  unfold maskTable
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact m.isLt),
    Array.getElem_ofFn, Option.getD_some]
  rfl

theorem preparedAxialViews_lookup (m : EdgeMask) :
    preparedAxialViews[m.toNat]?.getD [] =
      axialSymmetries.map (fun a => axialPrepare (coverView a) m) := by
  simp only [preparedAxialViews, lookup_maskTable, axialViews, List.map_map, Function.comp_def]

theorem le_canonicalCode_iff (k : CoverKey × TwistKey) (bound : ℕ) :
    bound ≤ canonicalCode preparedAxialViews k.1 ↔
      bound ≤ k.1.code ∧
        ∀ a ∈ axialSymmetries, bound ≤ (axialJobKey a k.1 k.2).1.code := by
  simp only [canonicalCode, preparedAxialViews_lookup, List.foldl_map]
  exact le_foldl_min (fun a => (axialJobKey a k.1 k.2).1.code) axialSymmetries k.1.code bound

private theorem canonicalCode_le_of_axial (w : List Turn) {a : PositionPerm}
    (ha : a ∈ axialSymmetries) :
    canonicalCode preparedAxialViews (jobKey w).1 ≤
      canonicalCode preparedAxialViews (axialJobKey a (jobKey w).1 (jobKey w).2).1 := by
  have h := (le_canonicalCode_iff (jobKey w) _).mp le_rfl
  apply (le_canonicalCode_iff (axialJobKey a (jobKey w).1 (jobKey w).2) _).mpr
  refine ⟨h.2 a ha, ?_⟩
  intro b hb
  have he := congrArg (fun k : CoverKey × TwistKey => k.1.code) (axialJobKey_mul_word w ha hb)
  rw [he]
  exact h.2 (a * b) (axialSymmetries_mul ha hb)

theorem canonicalCode_axial (w : List Turn) {a : PositionPerm} (ha : a ∈ axialSymmetries) :
    canonicalCode preparedAxialViews (axialJobKey a (jobKey w).1 (jobKey w).2).1 =
      canonicalCode preparedAxialViews (jobKey w).1 := by
  apply le_antisymm _ (canonicalCode_le_of_axial w ha)
  obtain ⟨v, _, hkey⟩ := exists_axialWord ha w
  have h := canonicalCode_le_of_axial v (axialSymmetries_inv ha)
  rw [hkey, axialJobKey_inv_word w ha] at h
  exact h

end Rubik.Cube.Odd.HTM
