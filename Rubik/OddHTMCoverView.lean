module

public import Rubik.OddHTMPackedEdges
public meta import Rubik.OddHTMEdgeProjection
public meta import Rubik.OddHTMPackedEdges
import Mathlib.Tactic

/-! Cache the edge reorientations used to check all cover cases. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def sourceFamily (s : PositionPerm) : Axis :=
  if edgeFamily (imagePiece s⁻¹ (familyRepresentative .x)) = .y then .x
  else if edgeFamily (imagePiece s⁻¹ (familyRepresentative .y)) = .y then .y else .z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem sourceFamily_check :
    (symmetries.all fun s => [Axis.x, .y, .z].all fun a =>
      (edgeFamily (imagePiece s⁻¹ (familyRepresentative a)) == .y) == (a == sourceFamily s)) = true := by
  decide +kernel

theorem sourceFamily_spec (s : PositionPerm) (hs : s ∈ symmetries) (a : Axis) :
    (edgeFamily (imagePiece s⁻¹ (familyRepresentative a)) == .y) = (a == sourceFamily s) :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp sourceFamily_check s hs) a
    (by cases a <;> simp))

def familyFlipMask (a : Axis → Bool) (p : PackedEdges) : EdgeMask :=
  (if a .x then p.x else 0) ||| (if a .y then p.y else 0) ||| (if a .z then p.z else 0)

theorem familyFlipMask_bit (a : Axis → Bool) (p : EdgePattern) (i : EdgeIndex) :
    (familyFlipMask a (packEdges p)).getLsbD i.val = a (p i).1 := by
  have bx := packFamily_bit p .x i
  have by' := packFamily_bit p .y i
  have bz := packFamily_bit p .z i
  have hzero : (0 : EdgeMask).getLsbD i.val = false := BitVec.getLsbD_zero
  change (((if a .x then packFamily p .x else 0) |||
    (if a .y then packFamily p .y else 0) |||
    (if a .z then packFamily p .z else 0))).getLsbD i.val = _
  cases hx : a .x <;> cases hy : a .y <;> cases hz : a .z <;> cases hc : (p i).1 <;>
    simp only [hx, hy, hz, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_or,
      hzero, bx, by', bz, hc] <;> decide

structure CoverView where
  shuffle : Array EdgeMask
  middle : Axis
  sourceFlip : Axis → Bool
  slotFlip : EdgeMask

def coverView (s : PositionPerm) : CoverView :=
  ⟨maskTable (shuffleMask (imagePiece s)), sourceFamily s,
    fun a => orientationBit (imageFlip s⁻¹ (familyRepresentative a)),
    Network.pack fun i => orientationBit (imageFlip s i)⟩

structure PreparedCoverView where
  shuffle : Array EdgeMask
  middle : EdgeMask
  correction : EdgeMask

/-- Fix the edge-family assignment once for all of its possible flips. -/
def CoverView.prepare (v : CoverView) (p : PackedEdges) : PreparedCoverView :=
  ⟨v.shuffle, maskLookup v.shuffle (p.family v.middle),
    maskLookup v.shuffle (familyFlipMask v.sourceFlip p) ^^^ v.slotFlip⟩

def PreparedCoverView.key (v : PreparedCoverView) (flips : EdgeMask) : CoverKey :=
  (v.middle, maskLookup v.shuffle flips ^^^ v.correction)

private theorem coverView_middle (s : PositionPerm) (p : PackedEdges) :
    ((coverView s).prepare p).middle = shuffleMask (imagePiece s) (p.family (sourceFamily s)) := by
  simp only [CoverView.prepare, coverView, maskLookup_table]

private theorem coverView_flip (s : PositionPerm) (p : PackedEdges) (m : EdgeMask) :
    (((coverView s).prepare p).key m).2 =
      shuffleMask (imagePiece s) m ^^^
        (shuffleMask (imagePiece s)
          (familyFlipMask (fun a => orientationBit (imageFlip s⁻¹ (familyRepresentative a))) p) ^^^
          Network.pack (fun i => orientationBit (imageFlip s i))) := by
  simp only [PreparedCoverView.key, CoverView.prepare, coverView, maskLookup_table]

theorem coverView_correct (s : PositionPerm) (hs : s ∈ symmetries) (p : EdgePattern) :
    ((coverView s).prepare (packEdges p)).key (packFlips p) =
      (reorientEdgePattern s hs p).coverKey := by
  have hm : ((coverView s).prepare (packEdges p)).middle = packFamily (reorientEdgePattern s hs p) .y := by
    refine (coverView_middle s (packEdges p)).trans ?_
    rw [packEdges_family]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let i' : EdgeIndex := ⟨i, hi⟩
    let j : EdgeIndex := imagePiece s i'
    change (shuffleMask (imagePiece s) (packFamily p (sourceFamily s))).getLsbD i'.val = _
    rw [shuffleMask_bit (i := i'), packFamily_bit (i := j)]
    change _ = (packFamily (reorientEdgePattern s hs p) .y).getLsbD i'.val
    rw [packFamily_bit]
    exact (sourceFamily_spec s hs (p j).1).symm
  have hf : (((coverView s).prepare (packEdges p)).key (packFlips p)).2 =
      packFlips (reorientEdgePattern s hs p) := by
    rw [coverView_flip]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let i' : EdgeIndex := ⟨i, hi⟩
    let j := imagePiece s i'
    let a := (p j).1
    change _ = (packFlips (reorientEdgePattern s hs p)).getLsbD i'.val
    rw [← show i'.val = i from rfl, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      shuffleMask_bit (i := i'), shuffleMask_bit (i := i'),
      familyFlipMask_bit (i := j), Network.getLsbD_pack (i := i'),
      packFlips_bit (i := j), packFlips_bit (i := i')]
    change (orientationBit (p j).2 ^^
      (orientationBit (imageFlip s⁻¹ (familyRepresentative a)) ^^ orientationBit (imageFlip s i'))) =
      orientationBit (imageFlip s i' + (p j).2 + imageFlip s⁻¹ (familyRepresentative a))
    rw [orientationBit_add, orientationBit_add]
    cases orientationBit (p j).2 <;>
      cases orientationBit (imageFlip s⁻¹ (familyRepresentative a)) <;>
      cases orientationBit (imageFlip s i') <;> decide
  simp only [PreparedCoverView.key, EdgePattern.coverKey, Prod.mk.injEq] at hf ⊢
  exact ⟨hm, hf⟩

def axialSymmetries : List PositionPerm :=
  symmetries.filter fun s => sourceFamily s == .y

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem axialSymmetries_length : axialSymmetries.length = 16 := by decide +kernel

def axialKeepsFlip (s : PositionPerm) : Bool :=
  orientationBit (imageFlip s⁻¹ (familyRepresentative .x)) ==
    orientationBit (imageFlip s⁻¹ (familyRepresentative .z))

private theorem axialKeepsFlip_check : axialSymmetries.all axialKeepsFlip = true := by
  decide +kernel

/-- For an axial symmetry the two non-equatorial families can be merged. -/
def axialPrepare (v : CoverView) (middle : EdgeMask) : PreparedCoverView :=
  v.prepare ⟨~~~middle, middle, 0, 0⟩

theorem axialPrepare_correct (s : PositionPerm) (hs : s ∈ axialSymmetries) (p : EdgePattern) :
    (axialPrepare (coverView s) (packFamily p .y)).key (packFlips p) =
      (reorientEdgePattern s (List.mem_of_mem_filter hs) p).coverKey := by
  have haxis : sourceFamily s = .y := beq_iff_eq.mp (List.mem_filter.mp hs).2
  have hflip := List.all_eq_true.mp axialKeepsFlip_check s hs
  let a := (coverView s).sourceFlip
  have hf : a .x = a .z := beq_iff_eq.mp hflip
  let q : PackedEdges := ⟨~~~(packFamily p .y), packFamily p .y, 0, 0⟩
  have hm : q.family (coverView s).middle = (packEdges p).family (coverView s).middle := by
    simp only [coverView, haxis, PackedEdges.family, packEdges, q]
  have hfm : familyFlipMask a q = familyFlipMask a (packEdges p) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : EdgeIndex := ⟨i, hi⟩
    have hb := packFamily_bit p .y j
    have hzero : (0 : EdgeMask).getLsbD j.val = false := BitVec.getLsbD_zero
    rw [familyFlipMask_bit (i := j)]
    change (((if a .x then ~~~(packFamily p .y) else 0) |||
      (if a .y then packFamily p .y else 0) ||| (if a .z then 0 else 0))).getLsbD j.val = _
    cases h₁ : a .x <;> cases h₂ : a .y <;> cases hc : (p j).1 <;>
      simp only [← hf, h₁, h₂, Bool.false_eq_true, ite_true, ite_false, ite_self, BitVec.getLsbD_or,
        BitVec.getLsbD_not, hzero, show j.val < 12 from hi, decide_true, hb, hc] <;> decide
  rw [← coverView_correct s (List.mem_of_mem_filter hs) p]
  change ((coverView s).prepare q).key (packFlips p) = _
  simp only [CoverView.prepare, hm, show familyFlipMask (coverView s).sourceFlip q =
    familyFlipMask (coverView s).sourceFlip (packEdges p) from hfm]

end Rubik.Cube.Odd.HTM
