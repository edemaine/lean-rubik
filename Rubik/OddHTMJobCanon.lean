module

public import Rubik.OddHTMJobCount
public import Rubik.OddHTMPublishedCover
public meta import Rubik.OddHTMCoverView
import Init.Data.List.MinMaxOn
import Mathlib.Tactic

/-! The least job key in an axial orbit is itself a valid reorientation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 8192 in
private theorem axialIdentity_check : (sourceFamily (1 : PositionPerm) == .y) = true := by
  decide +native

theorem identity_mem_axialSymmetries : (1 : PositionPerm) ∈ axialSymmetries :=
  List.mem_filter.mpr ⟨identity_mem_symmetries, axialIdentity_check⟩

theorem axialSymmetries_ne_nil : axialSymmetries ≠ [] :=
  List.ne_nil_of_mem identity_mem_axialSymmetries

set_option maxRecDepth 8192 in
private theorem axialMul_check :
    (let signatures := axialSymmetries.map stickerSignature
     axialSymmetries.all fun a => axialSymmetries.all fun b =>
       signatures.contains (stickerSignature (a * b))) = true := by
  decide +native

theorem axialSymmetries_mul {a b : PositionPerm} (ha : a ∈ axialSymmetries)
    (hb : b ∈ axialSymmetries) : a * b ∈ axialSymmetries := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp axialMul_check a ha) b hb
  obtain ⟨s, hs, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  exact stickerSignature_inj he ▸ hs

def jobOrder (key : CoverKey × TwistKey) : ℕ :=
  key.1.code * 2187 + twistCode key.2

def leastAxialSymmetry (key : CoverKey × TwistKey) : PositionPerm :=
  axialSymmetries.minOn (fun a => jobOrder (axialJobKey a key.1 key.2)) axialSymmetries_ne_nil

theorem leastAxialSymmetry_mem (key : CoverKey × TwistKey) :
    leastAxialSymmetry key ∈ axialSymmetries :=
  axialSymmetries.minOn_mem

theorem leastAxialSymmetry_le (key : CoverKey × TwistKey) {s : PositionPerm}
    (hs : s ∈ axialSymmetries) :
    jobOrder (axialJobKey (leastAxialSymmetry key) key.1 key.2) ≤
      jobOrder (axialJobKey s key.1 key.2) := by
  unfold leastAxialSymmetry
  exact List.apply_minOn_le_of_mem (f := fun a => jobOrder (axialJobKey a key.1 key.2)) hs

theorem exists_canonical_jobKey (w : List Turn) :
    ∃ s ∈ axialSymmetries, ∃ v : List Turn, eval action v = s⁻¹ * eval action w * s ∧
      ∀ a ∈ axialSymmetries, jobOrder (jobKey v) ≤ jobOrder (axialJobKey a (jobKey v).1 (jobKey v).2) := by
  let s := leastAxialSymmetry (jobKey w)
  have hs := leastAxialSymmetry_mem (jobKey w)
  have hs' := List.mem_of_mem_filter hs
  obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv hs') w
  rw [inv_inv] at hv
  change eval action v = s⁻¹ * eval action w * s at hv
  have hvk := axialJobKey_word s hs w v
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word s hs' w v hv)) hv
  refine ⟨s, hs, v, hv, ?_⟩
  intro a ha
  have ha' := List.mem_of_mem_filter ha
  obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv ha') v
  rw [inv_inv] at hu
  have huk := axialJobKey_word a ha v u
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word a ha' v u hu)) hu
  have hsa : s * a ∈ axialSymmetries := axialSymmetries_mul hs ha
  have hsa' := List.mem_of_mem_filter hsa
  have he : eval action u = (s * a)⁻¹ * eval action w * (s * a) := by
    rw [hu, hv]
    group
  have huk' := axialJobKey_word (s * a) hsa w u
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word (s * a) hsa' w u he)) he
  change _ ≤ jobOrder (axialJobKey a (wordEdgePattern v).coverKey (cornerTwistKey v))
  rw [huk, ← huk', ← hvk]
  exact leastAxialSymmetry_le (jobKey w) hsa

end Rubik.Cube.Odd.HTM
