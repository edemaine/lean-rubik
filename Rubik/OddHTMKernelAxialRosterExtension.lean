module

public import Rubik.OddHTMKernelAxialPrefixHints
public import Rubik.OddHTMKernelRosterExtension

/-! Extend a checked axial prefix roster by one move, before applying the selection criterion. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

theorem axialRoster_of_one_turn_extensions {prefixes representatives : List (List (Fin 18))}
    {depth : Nat}
    (coversPrefixes : ∀ u : List Turn, u.length ≤ depth →
      ∃ v ∈ prefixes, ∃ s ∈ axialSymmetries,
        jobKey (v.map turnAt) = axialJobKey s (jobKey u).1 (jobKey u).2)
    (empty : [] ∈ representatives)
    (coversExtensions : ∀ v ∈ prefixes, ∀ a : Fin 18,
      ∃ u ∈ representatives, ∃ s ∈ axialSymmetries,
        jobKey (u.map turnAt) = axialJobKey s (jobKey ((v ++ [a]).map turnAt)).1
          (jobKey ((v ++ [a]).map turnAt)).2)
    (w : List Turn) (length : w.length ≤ depth + 1) :
    ∃ v ∈ representatives, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], empty, 1, identity_mem_axialSymmetries, (axialWordKey_one []).symm⟩
  | append_singleton u t _ =>
    have short : u.length ≤ depth := by
      simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using length
    obtain ⟨v, hv, a, ha, h⟩ := coversPrefixes u short
    obtain ⟨digit, image⟩ := axial_append_turn ha h t
    obtain ⟨q, hq, b, hb, hit⟩ := coversExtensions v hv digit
    have mapped : jobKey ((v ++ [digit]).map turnAt) =
        axialJobKey a (jobKey (u ++ [t])).1 (jobKey (u ++ [t])).2 := by
      simpa only [List.map_append, List.map_singleton] using image
    refine ⟨q, hq, a * b, axialSymmetries_mul ha hb, ?_⟩
    rw [hit, mapped]
    exact axialWordKey_mul (u ++ [t]) ha hb

end Rubik.Cube.Odd.HTM.KernelCover
