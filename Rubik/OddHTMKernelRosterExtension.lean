module

public import Rubik.OddHTMKernelShallowRoster
import Mathlib.Tactic

/-! A roster of axial representatives can be extended by one face turn per representative. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

private theorem wordKey_of_eval_eq {u v : List Turn} (same : eval action u = eval action v) :
    jobKey u = jobKey v := by
  simpa only [decodeJobKey_word] using congrArg (fun g => decodeJobKey (phaseOne g)) same

theorem jobKey_append_turn_congr {u v : List Turn} (same : jobKey u = jobKey v) (t : Turn) :
    jobKey (u ++ [t]) = jobKey (v ++ [t]) := by
  have phase := phaseOne_eq_iff.mp (phaseOne_of_jobKey_eq same)
  have appended : phaseOne (eval action (u ++ [t])) = phaseOne (eval action (v ++ [t])) := by
    apply phaseOne_eq_iff.mpr
    simp only [eval_append, eval_singleton]
    convert phase using 1
    group
  simpa only [decodeJobKey_word] using congrArg decodeJobKey appended

theorem axial_append_turn {s : PositionPerm} (hs : s ∈ axialSymmetries)
    {u v : List Turn} (image : jobKey v = axialJobKey s (jobKey u).1 (jobKey u).2) (t : Turn) :
    ∃ a : Fin 18, jobKey (v ++ [turnAt a]) =
      axialJobKey s (jobKey (u ++ [t])).1 (jobKey (u ++ [t])).2 := by
  obtain ⟨u', evalU, keyU⟩ := exists_axialWord hs u
  have same : jobKey v = jobKey u' := image.trans keyU.symm
  obtain ⟨single, length, evalSingle⟩ :=
    word_conjugate (symmetries_inv (List.mem_of_mem_filter hs)) [t]
  rcases single with _ | ⟨t', _ | ⟨next, rest⟩⟩
  · simp at length
  case cons.cons =>
    simp only [List.length_cons, List.length_nil] at length
    omega
  obtain ⟨a, rfl⟩ := turnAt_surjective t'
  refine ⟨a, (jobKey_append_turn_congr same (turnAt a)).trans ?_⟩
  obtain ⟨w, evalW, keyW⟩ := exists_axialWord hs (u ++ [t])
  refine (wordKey_of_eval_eq (v := w) ?_).trans keyW
  rw [evalW, eval_append, eval_append, evalU, evalSingle, inv_inv]
  group

/-- The prefix roster includes orbits with no selected axial image. A final turn
can reach a selected key from any prefix orbit. -/
theorem roster_of_one_turn_extensions {representatives : List (List (Fin 18))} {ranks : List Nat}
    {P : ValidJobKey → Prop} {depth : Nat}
    (prefixes : ∀ u : List Turn, u.length ≤ depth →
      ∃ v ∈ representatives, ∃ s ∈ axialSymmetries,
        jobKey (v.map turnAt) = axialJobKey s (jobKey u).1 (jobKey u).2)
    (known : ∀ rank ∈ ranks, ∃ t : List Turn,
      IsCanonical (jobKey t) ∧ (validWordKey t).rank.val = rank ∧ P (validWordKey t))
    (empty : P (validWordKey []))
    (extensions : ∀ v ∈ representatives, ∀ a : Fin 18,
      ∃ code, checkShallowRosterHint ranks (v ++ [a]) code = true)
    (w : List Turn) (length : w.length ≤ depth + 1) (canonical : IsCanonical (jobKey w)) :
    P (validWordKey w) := by
  induction w using List.reverseRecOn with
  | nil => exact empty
  | append_singleton u t _ =>
    have shorter : u.length ≤ depth := by simpa only [List.length_append, List.length_singleton,
      Nat.add_le_add_iff_right] using length
    obtain ⟨v, hv, s, hs, image⟩ := prefixes u shorter
    obtain ⟨a, ha⟩ := axial_append_turn hs image t
    obtain ⟨code, checked⟩ := extensions v hv a
    apply checkShallowRosterHint_sound known canonical hs (u := v ++ [a]) _ checked
    simpa only [List.map_append, List.map_singleton] using ha

end Rubik.Cube.Odd.HTM.KernelCover
