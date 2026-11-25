module

public import Rubik.OddHTMAxialGroup
public import Rubik.OddHTMJobCover
public import Rubik.OddHTMPublishedCover
import Mathlib.Tactic

/-! Select the least eligible job in an axial orbit. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem axialKey_of_word {s : PositionPerm} (hs : s ∈ axialSymmetries)
    {w v : List Turn} (hv : eval action v = s⁻¹ * eval action w * s) :
    axialJobKey s (jobKey w).1 (jobKey w).2 = jobKey v :=
  axialJobKey_word s hs w v
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word s (List.mem_of_mem_filter hs) w v hv)) hv

theorem exists_selected_job_minimum (choose : CoverKey → Bool)
    (cost : CoverKey × TwistKey → Nat) (w : List Turn)
    (hselected : choose (jobKey w).1 = true) :
    ∃ s ∈ axialSymmetries, ∃ v : List Turn,
      eval action v = s⁻¹ * eval action w * s ∧ choose (jobKey v).1 = true ∧
        ∀ a ∈ axialSymmetries,
          choose (axialJobKey a (jobKey v).1 (jobKey v).2).1 = true →
          cost (jobKey v) ≤ cost (axialJobKey a (jobKey v).1 (jobKey v).2) := by
  let key (a : PositionPerm) := axialJobKey a (jobKey w).1 (jobKey w).2
  let order (a : PositionPerm) := cost (key a)
  let chosen (k : CoverKey × TwistKey) := choose k.1
  let selected := axialSymmetries.filter (fun a => chosen (key a))
  have hidentity : (1 : PositionPerm) ∈ selected := by
    refine List.mem_filter.mpr ⟨identity_mem_axialSymmetries, ?_⟩
    have hk : key 1 = jobKey w := axialKey_of_word identity_mem_axialSymmetries (by simp)
    exact (congrArg chosen hk).trans hselected
  let s := selected.minOn order (List.ne_nil_of_mem hidentity)
  have hmem : s ∈ selected := List.minOn_mem
  have hs : s ∈ axialSymmetries := List.mem_of_mem_filter hmem
  obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter hs)) w
  rw [inv_inv] at hv
  have hkey := (axialKey_of_word hs hv).symm
  have hsel : chosen (jobKey v) = true :=
    (congrArg chosen hkey).trans (List.mem_filter.mp hmem).2
  refine ⟨s, hs, v, hv, hsel, ?_⟩
  intro a ha hselected'
  obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter ha)) v
  rw [inv_inv] at hu
  have huKey := (axialKey_of_word ha hu).symm
  have hcomp : eval action u = (s * a)⁻¹ * eval action w * (s * a) := by
    rw [hu, hv]
    group
  have hsa := axialSymmetries_mul hs ha
  have hcompKey : key (s * a) = jobKey u := axialKey_of_word hsa hcomp
  have hsamem : s * a ∈ selected := by
    refine List.mem_filter.mpr ⟨hsa, ?_⟩
    exact (congrArg chosen (hcompKey.trans huKey)).trans hselected'
  calc
    cost (jobKey v) = order s := congrArg cost hkey
    _ ≤ order (s * a) := List.apply_minOn_le_of_mem (f := order) hsamem
    _ = _ := congrArg cost (hcompKey.trans huKey)

end Rubik.Cube.Odd.HTM
