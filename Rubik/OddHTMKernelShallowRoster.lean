module

public import Rubik.OddHTMKernelShortWordNormal
public import Rubik.OddHTMKernelPhaseJobRecords
import Mathlib.Tactic

/-! Certify a shallow roster using one recorded axial image for each normalized word. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem canonicalKey_eq_of_axial {u v : List Turn} {s : PositionPerm}
    (hs : s ∈ axialSymmetries) (key : axialJobKey s (jobKey u).1 (jobKey u).2 = jobKey v)
    (hu : IsCanonical (jobKey u)) (hv : IsCanonical (jobKey v)) :
    validWordKey u = validWordKey v := by
  have back : axialJobKey s⁻¹ (jobKey v).1 (jobKey v).2 = jobKey u := by
    rw [← key]
    exact axialWordKey_inv u hs
  have selectedV : selected (axialJobKey s (jobKey u).1 (jobKey u).2).1 = true := by
    rw [key]
    exact hv.1
  have selectedU : selected (axialJobKey s⁻¹ (jobKey v).1 (jobKey v).2).1 = true := by
    rw [back]
    exact hu.1
  have upper := hu.2 s hs selectedV
  have lower := hv.2 s⁻¹ (axialSymmetries_inv hs) selectedU
  rw [key] at upper
  rw [back] at lower
  apply ValidJobKey.rank_injective
  apply Fin.ext
  simpa only [ValidJobKey.rank_val, validWordKey_unpack] using Nat.le_antisymm upper lower

/-- Zero certifies that the orbit has no selected image. A positive code
records one axial index in its low four bits and an address-list index above it,
after subtracting one. -/
def checkShallowRosterHint (ranks : List Nat) (w : List (Fin 18)) (code : Nat) : Bool :=
  let key := recordedWordKey w
  match code with
  | 0 => (List.finRange 16).all fun i => !selected (recordedAxialKey i key).1
  | code + 1 =>
    let image := recordedAxialKey ⟨code % 16, Nat.mod_lt _ (by decide)⟩ key
    match ranks[code / 16]? with
    | none => false
    | some rank => recordedJobAddress image == rank

theorem checkShallowRosterHint_sound {ranks : List Nat} {P : ValidJobKey → Prop}
    (known : ∀ rank ∈ ranks, ∃ t : List Turn,
      IsCanonical (jobKey t) ∧ (validWordKey t).rank.val = rank ∧ P (validWordKey t))
    {w : List Turn} {u : List (Fin 18)} {s : PositionPerm} {code : Nat}
    (canonical : IsCanonical (jobKey w)) (hs : s ∈ axialSymmetries)
    (normalized : jobKey (u.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2)
    (checked : checkShallowRosterHint ranks u code = true) : P (validWordKey w) := by
  cases code with
  | zero =>
    obtain ⟨i, hi⟩ := axialSlot_surjective ⟨s⁻¹, axialSymmetries_inv hs⟩
    have back : recordedAxialKey i (recordedWordKey u) = jobKey w := by
      rw [recordedAxialKey_eq, hi, recordedWordKey_eq, normalized]
      exact axialWordKey_inv w hs
    have absent := List.all_eq_true.mp checked i (List.mem_finRange i)
    change (!selected (recordedAxialKey i (recordedWordKey u)).1) = true at absent
    rw [back, canonical.1] at absent
    cases absent
  | succ code =>
    let i : Fin 16 := ⟨code % 16, Nat.mod_lt _ (by decide)⟩
    change (match ranks[code / 16]? with
      | none => false
      | some rank => recordedJobAddress (recordedAxialKey i (recordedWordKey u)) == rank) = true at checked
    cases hr : ranks[code / 16]? with
    | none => rw [hr] at checked; cases checked
    | some rank =>
      rw [hr] at checked
      have address := beq_iff_eq.mp checked
      obtain ⟨t, ht, rankOfT, inRoster⟩ := known rank (List.mem_of_getElem? hr)
      let axis := (axialSlot i).val
      have ha := (axialSlot i).property
      obtain ⟨v, _, image⟩ := exists_axialWord ha (u.map turnAt)
      have imageOfW : axialJobKey (s * axis) (jobKey w).1 (jobKey w).2 = jobKey v := by
        rw [image, normalized]
        exact (axialWordKey_mul w hs ha).symm
      have addressOfV : (validWordKey v).rank.val = rank := by
        rw [recordedAxialKey_eq, recordedWordKey_eq, ← image, ← validWordKey_unpack,
          recordedJobAddress_eq, ← ValidJobKey.rank_val] at address
        exact address
      have same : validWordKey v = validWordKey t :=
        ValidJobKey.rank_injective (Fin.ext (addressOfV.trans rankOfT.symm))
      have sameJob : jobKey v = jobKey t := by
        simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack same
      have solved := canonicalKey_eq_of_axial (axialSymmetries_mul hs ha)
        (imageOfW.trans sameJob) canonical ht
      exact solved.symm ▸ inRoster

private theorem exists_turnDigits (w : List Turn) : ∃ digits : List (Fin 18), digits.map turnAt = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons t w ih =>
    obtain ⟨i, rfl⟩ := turnAt_surjective t
    obtain ⟨digits, rfl⟩ := ih
    exact ⟨i :: digits, rfl⟩

theorem shallowRoster_of_normalized_hints {ranks : List Nat} {P : ValidJobKey → Prop}
    (known : ∀ rank ∈ ranks, ∃ t : List Turn,
      IsCanonical (jobKey t) ∧ (validWordKey t).rank.val = rank ∧ P (validWordKey t))
    {depth : Nat} (empty : ∃ code, checkShallowRosterHint ranks [] code = true)
    (started : ∀ tail : List (Fin 18), tail.length < depth →
      ∃ code, checkShallowRosterHint ranks (0 :: tail) code = true)
    (w : List Turn) (length : w.length ≤ depth) (canonical : IsCanonical (jobKey w)) :
    P (validWordKey w) := by
  obtain ⟨v, shape, len, s, hs, key⟩ := exists_normalized_first_turn w
  rcases shape with nil | ⟨tail, eq⟩
  · subst v
    obtain ⟨code, checked⟩ := empty
    exact checkShallowRosterHint_sound (ranks := ranks) (P := P) (w := w) (u := []) known canonical hs key checked
  · subst v
    obtain ⟨digits, rfl⟩ := exists_turnDigits tail
    have hlen : 1 + digits.length ≤ depth := by
      simpa only [List.length_cons, List.length_map, Nat.add_comm 1] using len.trans length
    obtain ⟨code, checked⟩ := started digits (by omega)
    exact checkShallowRosterHint_sound (ranks := ranks) (P := P) (w := w) (u := 0 :: digits) known canonical hs key checked

end Rubik.Cube.Odd.HTM.KernelCover
