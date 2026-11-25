module

public import Rubik.OddHTMKernelShallowRoster
import Mathlib.Tactic

/-! Verify the axial orbit of a prefix whether or not the orbit has a selected key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 8192

def checkAxialPrefixHint (ranks : List Nat) (w : List (Fin 18)) (code : Nat) : Bool :=
  let i : Fin 16 := ⟨code % 16, Nat.mod_lt _ (by decide)⟩
  match ranks[code / 16]? with
  | none => false
  | some rank => recordedJobAddress (recordedAxialKey i (recordedWordKey w)) == rank

private theorem recordedWordAddress_eq (w : List Turn) :
    recordedJobAddress (jobKey w) = (validWordKey w).rank.val := by
  rw [← validWordKey_unpack, recordedJobAddress_eq, ← ValidJobKey.rank_val]

theorem checkAxialPrefixHint_sound {w : List Turn} {u : List (Fin 18)} {a : PositionPerm}
    {ranks : List Nat} {reps : List (List (Fin 18))} {code : Nat}
    (known : ∀ r ∈ ranks, ∃ v ∈ reps, recordedJobAddress (recordedWordKey v) = r)
    (ha : a ∈ axialSymmetries) (normalized : jobKey (u.map turnAt) = axialJobKey a (jobKey w).1 (jobKey w).2)
    (checked : checkAxialPrefixHint ranks u code = true) :
    ∃ v ∈ reps, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  let i : Fin 16 := ⟨code % 16, Nat.mod_lt _ (by decide)⟩
  cases rank : ranks[code / 16]? with
  | none => simp only [checkAxialPrefixHint, rank, Bool.false_eq_true] at checked
  | some r =>
    have address : recordedJobAddress (recordedAxialKey i (recordedWordKey u)) = r := by
      apply beq_iff_eq.mp
      simpa only [checkAxialPrefixHint, rank, i] using checked
    obtain ⟨v, hv, stored⟩ := known r (List.mem_of_getElem? rank)
    let b := (axialSlot i).val
    have hb := (axialSlot i).property
    obtain ⟨m, _, key⟩ := exists_axialWord hb (u.map turnAt)
    rw [recordedAxialKey_eq, recordedWordKey_eq, ← key, recordedWordAddress_eq] at address
    rw [recordedWordKey_eq, recordedWordAddress_eq] at stored
    have same : validWordKey (v.map turnAt) = validWordKey m :=
      ValidJobKey.rank_injective (Fin.ext (stored.trans address.symm))
    have sameKey : jobKey (v.map turnAt) = jobKey m := by
      simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack same
    refine ⟨v, hv, a * b, axialSymmetries_mul ha hb, ?_⟩
    rw [sameKey, key, normalized]
    exact axialWordKey_mul w ha hb

theorem axialPrefixes_of_normalized_hints {ranks : List Nat} {reps : List (List (Fin 18))}
    {depth : Nat}
    (known : ∀ r ∈ ranks, ∃ v ∈ reps, recordedJobAddress (recordedWordKey v) = r)
    (empty : ∃ code, checkAxialPrefixHint ranks [] code = true)
    (started : ∀ tail : List (Fin 18), tail.length < depth →
      ∃ code, checkAxialPrefixHint ranks (0 :: tail) code = true)
    (w : List Turn) (length : w.length ≤ depth) :
    ∃ v ∈ reps, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  have digits (w : List Turn) : ∃ codes : List (Fin 18), codes.map turnAt = w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons head rest ih =>
      obtain ⟨i, rfl⟩ := turnAt_surjective head
      obtain ⟨codes, rfl⟩ := ih
      exact ⟨i :: codes, rfl⟩
  obtain ⟨u, shape, shorter, s, hs, image⟩ := exists_normalized_first_turn w
  rcases shape with rfl | ⟨tail, rfl⟩
  · obtain ⟨code, checked⟩ := empty
    exact checkAxialPrefixHint_sound (u := []) known hs image checked
  · obtain ⟨codes, rfl⟩ := digits tail
    have bound : codes.length < depth := by
      have h := shorter.trans length
      simp only [List.length_cons, List.length_map] at h
      omega
    obtain ⟨code, checked⟩ := started codes bound
    exact checkAxialPrefixHint_sound (u := 0 :: codes) known hs image checked

end Rubik.Cube.Odd.HTM.KernelCover
