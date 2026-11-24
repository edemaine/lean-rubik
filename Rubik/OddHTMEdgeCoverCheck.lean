module

public import Rubik.OddHTMCoverTable
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! Exhaustively check the edge cover on the three choices of vertical axis. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def coverOrientations : List PositionPerm := [1, axisCycle, axisCycle⁻¹]

private theorem identitySymmetry_check :
    (symmetries.any fun s => stickerSignature s == stickerSignature 1) = true := by
  decide +native

theorem identity_mem_symmetries : (1 : PositionPerm) ∈ symmetries := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp identitySymmetry_check
  exact (stickerSignature_inj (beq_iff_eq.mp he)) ▸ hs

theorem coverOrientations_mem {s : PositionPerm} (hs : s ∈ coverOrientations) : s ∈ symmetries := by
  simp only [coverOrientations, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact identity_mem_symmetries
  · exact axisCycle_mem
  · exact symmetries_inv axisCycle_mem

def edgeCoverCheck (t : CoverTable) : Bool :=
  let views := coverOrientations.map coverView
  middleMasks.all fun x => middleMasks.all fun y =>
    if x &&& y == 0 then
      let p : PackedEdges := ⟨x, y, ~~~(x ||| y), 0⟩
      let prepared := views.map fun v => v.prepare p
      flipMasks.all fun f => prepared.any fun v => t.selected (v.key f)
    else true

/-- The checker visits every reachable edge pattern. The only constraints used
are four pieces per family and even orientation parity. -/
theorem edgeCoverCheck_sound (t : CoverTable) (hc : edgeCoverCheck t = true)
    (p : EdgePattern) (hp : p.Valid) :
    ∃ (s : PositionPerm) (hs : s ∈ symmetries), t.selected (reorientEdgePattern s hs p).coverKey = true := by
  let x := packFamily p .x
  let y := packFamily p .y
  let f := packFlips p
  have hx := mem_middleMasks x (packFamily_four p hp .x)
  have hy := mem_middleMasks y (packFamily_four p hp .y)
  have hf := mem_flipMasks f (packFlips_even p hp)
  have hxy : x &&& y = 0 := packFamilies_disjoint p
  have hz : packFamily p .z = ~~~(x ||| y) := packFamilies_z p
  unfold edgeCoverCheck at hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
  simp only [hxy, beq_self_eq_true, ite_true] at h
  obtain ⟨v, hv, hsel⟩ := List.any_eq_true.mp (List.all_eq_true.mp h f hf)
  obtain ⟨view, hview, rfl⟩ := List.mem_map.mp hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hview
  let hsym := coverOrientations_mem hs
  refine ⟨s, hsym, ?_⟩
  rw [← coverView_correct s hsym p]
  have hv : (coverView s).prepare (packEdges p) =
      (coverView s).prepare ⟨x, y, ~~~(x ||| y), 0⟩ := by
    unfold packEdges
    change (coverView s).prepare ⟨x, y, packFamily p .z, packFlips p⟩ = _
    rw [hz]
    rfl
  rw [hv]
  exact hsel

def publishedCoverCheck : Bool :=
  let t := publishedCover
  t.representatives == publishedTrits.size && edgeCoverCheck t

set_option maxRecDepth 16384 in
theorem publishedCover_check : publishedCoverCheck = true := by
  decide +native

end Rubik.Cube.Odd.HTM
