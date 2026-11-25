module

public import Rubik.OddHTMKernelCanonicalCheck
public import Rubik.OddHTMKernelPhaseFacts
public import Rubik.OddHTMKernelAxialSolves
import Mathlib.Tactic

/-! Reduce short phase-one words to an empty word or one beginning with the same side quarter turn. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def firstTurnAxialSlots : Vector (Option (Fin 16)) 18 := #v[
  some 0, none, some 11, some 8, none, some 3,
  none, none, none, none, none, none,
  some 4, none, some 10, some 12, none, some 2
]

private theorem conjugatedFirstTurn_of_checked {t : Fin 18} {i : Fin 16}
    (checked : (List.finRange 54).all (fun j =>
      decide (((axialSlot i).val⁻¹ * action (turnAt t) * (axialSlot i).val) (stickerAt j) =
        action (turnAt 0) (stickerAt j))) = true) :
    (axialSlot i).val⁻¹ * action (turnAt t) * (axialSlot i).val = action (turnAt 0) := by
  apply Equiv.ext
  intro p
  obtain ⟨j, rfl⟩ := stickerAt_surjective p
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_finRange j))

private theorem firstTurnAxialSlots_checked (t : Fin 18) :
    match firstTurnAxialSlots[t.val] with
    | none => turnAt t ∈ phaseTwoMoves
    | some i => (axialSlot i).val⁻¹ * action (turnAt t) * (axialSlot i).val = action (turnAt 0) := by
  fin_cases t <;> first
  | apply conjugatedFirstTurn_of_checked
    decide +kernel
  | change turnAt _ ∈ phaseTwoMoves
    decide +kernel

private theorem wordKey_eq_of_eval {u v : List Turn} (eq : eval action u = eval action v) :
    jobKey u = jobKey v := by
  simpa only [decodeJobKey_word] using congrArg (fun g => decodeJobKey (phaseOne g)) eq

theorem axialWordKey_one (w : List Turn) :
    axialJobKey 1 (jobKey w).1 (jobKey w).2 = jobKey w := by
  obtain ⟨v, hv, key⟩ := exists_axialWord identity_mem_axialSymmetries w
  exact key.symm.trans (wordKey_eq_of_eval (by simpa using hv))

theorem axialWordKey_mul (w : List Turn) {a b : PositionPerm}
    (ha : a ∈ axialSymmetries) (hb : b ∈ axialSymmetries) :
    let key := axialJobKey a (jobKey w).1 (jobKey w).2
    axialJobKey b key.1 key.2 = axialJobKey (a * b) (jobKey w).1 (jobKey w).2 := by
  obtain ⟨u, hu, hku⟩ := exists_axialWord ha w
  obtain ⟨v, hv, hkv⟩ := exists_axialWord hb u
  obtain ⟨uv, huv, hkuv⟩ := exists_axialWord (axialSymmetries_mul ha hb) w
  have eq : eval action v = eval action uv := by
    rw [hv, hu, huv]
    group
  dsimp only
  rw [← hku, ← hkv, ← hkuv]
  exact wordKey_eq_of_eval eq

theorem axialWordKey_inv (w : List Turn) {a : PositionPerm} (ha : a ∈ axialSymmetries) :
    let key := axialJobKey a (jobKey w).1 (jobKey w).2
    axialJobKey a⁻¹ key.1 key.2 = jobKey w := by
  simpa only [mul_inv_cancel, axialWordKey_one] using axialWordKey_mul w ha (axialSymmetries_inv ha)

/-- Dropping phase-two turns at the start leaves the phase-one key fixed.
An axial symmetry can send any other first turn to turn zero. -/
theorem exists_normalized_first_turn (w : List Turn) :
    ∃ v : List Turn, (v = [] ∨ ∃ tail, v = turnAt 0 :: tail) ∧ v.length ≤ w.length ∧
      ∃ s ∈ axialSymmetries, jobKey v = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  induction w with
  | nil =>
    refine ⟨[], Or.inl rfl, Nat.le_refl _, 1, identity_mem_axialSymmetries, ?_⟩
    exact (axialWordKey_one []).symm
  | cons t rest ih =>
    obtain ⟨j, rfl⟩ := turnAt_surjective t
    have h := firstTurnAxialSlots_checked j
    cases eq : firstTurnAxialSlots[j.val] with
    | none =>
      rw [eq] at h
      obtain ⟨v, normal, shorter, s, hs, key⟩ := ih
      have phase : phaseOne (eval action (turnAt j :: rest)) = phaseOne (eval action rest) := by
        apply phaseOne_eq_iff.mpr
        rw [eval_cons, inv_mul_cancel_left]
        exact phaseTwo_preserves h
      have same : jobKey (turnAt j :: rest) = jobKey rest := by
        simpa only [decodeJobKey_word] using congrArg decodeJobKey phase
      exact ⟨v, normal, shorter.trans (Nat.le_succ _), s, hs, by rwa [same]⟩
    | some i =>
      rw [eq] at h
      let s := (axialSlot i).val
      have hs := (axialSlot i).property
      obtain ⟨v, len, result⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter hs)) rest
      rw [inv_inv] at result
      have aligned : eval action (turnAt 0 :: v) = s⁻¹ * eval action (turnAt j :: rest) * s := by
        rw [eval_cons, eval_cons, result, ← h]
        dsimp only [s]
        group
      refine ⟨turnAt 0 :: v, Or.inr ⟨v, rfl⟩, by simp only [List.length_cons, len, le_refl], s, hs, ?_⟩
      have edge := reorientEdgePattern_word s (List.mem_of_mem_filter hs) (turnAt j :: rest)
        (turnAt 0 :: v) aligned
      exact (axialJobKey_word s hs _ _ (congrArg EdgePattern.coverKey edge) aligned).symm

end Rubik.Cube.Odd.HTM.KernelCover
