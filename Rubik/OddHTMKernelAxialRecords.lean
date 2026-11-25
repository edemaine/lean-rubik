module

public import Rubik.OddHTMKernelAxialAction
import Mathlib.Tactic

/-! Recorded actions on the packed edge masks and the seven free corner twists. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

def axialSlot (i : Fin 16) : AxialSymmetry :=
  ⟨axialSymmetries[i.val]'(axialSymmetries_length.symm ▸ i.isLt), List.getElem_mem _⟩

theorem axialSlot_surjective : Function.Surjective axialSlot := by
  intro g
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem g.property
  exact ⟨⟨i, axialSymmetries_length ▸ hi⟩, Subtype.ext eq⟩

theorem axialSlot_bijective : Function.Bijective axialSlot :=
  (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨axialSlot_surjective, by rw [Fintype.card_fin, axialSymmetry_card]⟩

noncomputable def axialIndex : Fin 16 ≃ AxialSymmetry :=
  Equiv.ofBijective axialSlot axialSlot_bijective

structure AxialRecord where
  edgePull : Vector EdgeIndex 12
  flipX : Bool
  flipY : Bool
  slotFlip : EdgeMask
  scale : CornerTwist
  cornerPull : Vector CornerIndex 7
  deriving DecidableEq

def readAxial (s : PositionPerm) : AxialRecord :=
  ⟨Vector.ofFn (imagePiece s), orientationBit (imageFlip s⁻¹ (familyRepresentative .x)),
    orientationBit (imageFlip s⁻¹ (familyRepresentative .y)),
    Network.pack (fun i => orientationBit (imageFlip s i)), axialCornerScale s⁻¹,
    Vector.ofFn fun i : Fin 7 => (cornerImage s i.castSucc).1⟩

def axialRecords : Vector AxialRecord 16 := #v[
  ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], false, false, 0#12, 1, #v[0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨#v[11, 9, 10, 8, 6, 7, 4, 5, 3, 1, 2, 0], false, false, 0#12, 1, #v[6, 7, 4, 5, 2, 3, 0]⟩,
  ⟨#v[1, 3, 0, 2, 6, 4, 7, 5, 9, 11, 8, 10], false, true, 240#12, 1, #v[2, 0, 3, 1, 6, 4, 7]⟩,
  ⟨#v[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8], false, false, 0#12, 1, #v[3, 2, 1, 0, 7, 6, 5]⟩,
  ⟨#v[2, 0, 3, 1, 5, 7, 4, 6, 10, 8, 11, 9], false, true, 240#12, 1, #v[1, 3, 0, 2, 5, 7, 4]⟩,
  ⟨#v[8, 10, 9, 11, 5, 4, 7, 6, 0, 2, 1, 3], false, false, 0#12, 1, #v[5, 4, 7, 6, 1, 0, 3]⟩,
  ⟨#v[10, 11, 8, 9, 7, 5, 6, 4, 2, 3, 0, 1], false, true, 240#12, 1, #v[7, 5, 6, 4, 3, 1, 2]⟩,
  ⟨#v[9, 8, 11, 10, 4, 6, 5, 7, 1, 0, 3, 2], false, true, 240#12, 1, #v[4, 6, 5, 7, 0, 2, 1]⟩,
  ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11], false, false, 0#12, 2, #v[1, 0, 3, 2, 5, 4, 7]⟩,
  ⟨#v[11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0], false, false, 0#12, 2, #v[7, 6, 5, 4, 3, 2, 1]⟩,
  ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 9, 8, 11, 10], false, true, 240#12, 2, #v[0, 2, 1, 3, 4, 6, 5]⟩,
  ⟨#v[3, 1, 2, 0, 6, 7, 4, 5, 11, 9, 10, 8], false, false, 0#12, 2, #v[2, 3, 0, 1, 6, 7, 4]⟩,
  ⟨#v[2, 3, 0, 1, 7, 5, 6, 4, 10, 11, 8, 9], false, true, 240#12, 2, #v[3, 1, 2, 0, 7, 5, 6]⟩,
  ⟨#v[8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], false, false, 0#12, 2, #v[4, 5, 6, 7, 0, 1, 2]⟩,
  ⟨#v[10, 8, 11, 9, 5, 7, 4, 6, 2, 0, 3, 1], false, true, 240#12, 2, #v[5, 7, 4, 6, 1, 3, 0]⟩,
  ⟨#v[9, 11, 8, 10, 6, 4, 7, 5, 1, 3, 0, 2], false, true, 240#12, 2, #v[6, 4, 7, 5, 2, 0, 3]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem axialRecords_spec (i : Fin 16) : axialRecords[i.val] = readAxial (axialSlot i).val := by
  fin_cases i <;> decide +kernel

def AxialRecord.shuffle (r : AxialRecord) (mask : EdgeMask) : EdgeMask :=
  shuffleMask (fun i => r.edgePull[i.val]) mask

def AxialRecord.adjust (r : AxialRecord) (m : EdgeMask) : EdgeMask :=
  r.shuffle ((if r.flipX then ~~~m else 0) ||| (if r.flipY then m else 0)) ^^^ r.slotFlip

def AxialRecord.edge (r : AxialRecord) (m f : EdgeMask) : CoverKey :=
  (r.shuffle m, r.shuffle f ^^^ r.adjust m)

def AxialRecord.twist (r : AxialRecord) (t : TwistKey) : TwistKey :=
  fun i => r.scale * extendTwists t r.cornerPull[i.val]

theorem axialRecord_edge_eq (i : Fin 16) (m f : EdgeMask) :
    axialRecords[i.val].edge m f = (axialPrepare (coverView (axialSlot i).val) m).key f := by
  have hy : sourceFamily (axialSlot i).val = .y :=
    beq_iff_eq.mp (List.mem_filter.mp (axialSlot i).property).2
  rw [axialRecords_spec]
  simp [AxialRecord.edge, AxialRecord.shuffle, AxialRecord.adjust, readAxial, axialPrepare,
    PreparedCoverView.key, CoverView.prepare, coverView, hy, PackedEdges.family, familyFlipMask,
    maskLookup_table]
  rfl

theorem axialRecord_twist_eq (i : Fin 16) (b : TwistKey) :
    axialRecords[i.val].twist b = (axialJobView (axialSlot i).val).twist (extendTwists b) := by
  rw [axialRecords_spec]
  rfl

end Rubik.Cube.Odd.HTM.KernelCover
