module

public import Rubik.OddHTMShallowCoverage
import Mathlib.Tactic

/-! It suffices to solve the least selected key of each axial orbit. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem axialKey_of_word {s : PositionPerm} (hs : s ∈ axialSymmetries)
    {w v : List Turn} (hv : eval action v = s⁻¹ * eval action w * s) :
    axialJobKey s (jobKey w).1 (jobKey w).2 = jobKey v :=
  axialJobKey_word s hs w v
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word s (List.mem_of_mem_filter hs) w v hv)) hv

theorem exists_selected_canonical_jobKey (w : List Turn)
    (hselected : publishedCover.selected (jobKey w).1 = true) :
    ∃ s ∈ axialSymmetries, ∃ v : List Turn,
      eval action v = s⁻¹ * eval action w * s ∧ publishedCover.selected (jobKey v).1 = true ∧
        ∀ a ∈ axialSymmetries,
          publishedCover.selected (axialJobKey a (jobKey v).1 (jobKey v).2).1 = true →
          jobOrder (jobKey v) ≤ jobOrder (axialJobKey a (jobKey v).1 (jobKey v).2) := by
  let key (a : PositionPerm) := axialJobKey a (jobKey w).1 (jobKey w).2
  let order (a : PositionPerm) := jobOrder (key a)
  let chosen (k : CoverKey × TwistKey) := publishedCover.selected k.1
  let selected := axialSymmetries.filter (fun a => chosen (key a))
  have hidentity : (1 : PositionPerm) ∈ selected := by
    refine List.mem_filter.mpr ⟨identity_mem_axialSymmetries, ?_⟩
    have hk : key 1 = jobKey w := axialKey_of_word identity_mem_axialSymmetries (by simp)
    exact (congrArg chosen hk).trans hselected
  let s := selected.minOn order (List.ne_nil_of_mem hidentity)
  have hmem : s ∈ selected := List.minOn_mem
  have hs : s ∈ axialSymmetries := List.mem_of_mem_filter hmem
  obtain ⟨v, hv, hkey⟩ := exists_axialWord hs w
  have hsel : chosen (jobKey v) = true :=
    (congrArg chosen hkey).trans (List.mem_filter.mp hmem).2
  refine ⟨s, hs, v, hv, hsel, ?_⟩
  intro a ha hselected'
  obtain ⟨u, hu, huKey⟩ := exists_axialWord ha v
  have hcomp : eval action u = (s * a)⁻¹ * eval action w * (s * a) := by
    rw [hu, hv]
    group
  have hsa := axialSymmetries_mul hs ha
  have hcompKey : key (s * a) = jobKey u := axialKey_of_word hsa hcomp
  have hsamem : s * a ∈ selected := by
    refine List.mem_filter.mpr ⟨hsa, ?_⟩
    exact (congrArg chosen (hcompKey.trans huKey)).trans hselected'
  calc
    jobOrder (jobKey v) = order s := congrArg jobOrder hkey
    _ ≤ order (s * a) := List.apply_minOn_le_of_mem (f := order) hsamem
    _ = _ := congrArg jobOrder (hcompKey.trans huKey)

/-- Each selected axial orbit outside the shallow table needs only its least
selected key checked. -/
theorem diameter20_of_remaining_canonical_published_cosets
    (hremaining : ∀ w : List Turn, publishedCover.selected (jobKey w).1 = true →
      verifiedShallowKeys.contains (jobIndex (jobKey w)) = false →
      (∀ a ∈ axialSymmetries,
        publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 = true →
        jobOrder (jobKey w) ≤ jobOrder (axialJobKey a (jobKey w).1 (jobKey w).2)) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter20_of_remaining_published_cosets
  intro w hsel _
  obtain ⟨s, hs, v, hv, hselected, hleast⟩ := exists_selected_canonical_jobKey w hsel
  have hsolve : SolvedBy 20 (eval action v) := by
    cases h : verifiedShallowKeys.contains (jobIndex (jobKey v)) with
    | false => exact hremaining v hselected h hleast
    | true => exact solvedBy_of_verifiedShallowKeys v h
  have h := solvedBy_conjugate (List.mem_of_mem_filter hs) hsolve
  rwa [hv, show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at h

end Rubik.Cube.Odd.HTM
