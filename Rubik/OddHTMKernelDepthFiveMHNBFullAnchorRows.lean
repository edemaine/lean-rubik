module

public import Rubik.OddHTMKernelDepthFiveMHNBFamilyEntries
public import Rubik.OddHTMKernelCosetColumnRadii
public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMRoutedMDMLMFullAnchors15

/-! A single complete subgroup row certifies a corner row for both MHNB cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

theorem mhnbFamilyEntry_checked (m : Fin 2) (j : Fin 85) :
    (mhnbFamilyEntry m j).check (mhnbFamilyBase m) = true :=
  CosetEntryGeometry.entry_checked (mhnbFamilyGeometry_checked m j)

theorem mhnbSharedCorners_correct (m : Fin 2) (j : Fin 85) (k : Fin 8) :
    (mhnbSharedCorners j)[k.val] = corners (routedPhaseWord (mhnbFamilyEntry m j).shift) k :=
  CosetEntryGeometry.corner_correct (mhnbFamilyGeometry_checked m j) k

theorem mhnbSharedColumnRoute_valid (m : Fin 2) (j : Fin 85) :
    (mhnbSharedColumnRoute j).Valid (rawEdgeMul (routedPhaseWord (mhnbFamilyEntry m j).shift)) := by
  change (mhnbFamilyGeometry 0 j).edgeRoute.Valid
    (rawEdgeMul (routedPhaseWord (mhnbFamilyGeometry 0 j).entry.shift))
  exact CosetEntryGeometry.edgeRoute_valid (mhnbFamilyGeometry_checked 0 j)

theorem mhnbSharedLanePull_correct (m : Fin 2) (j : Fin 85) (lane : Fin 24) :
    mhnbSharedLanePull j lane = (step (routedPhaseWord (mhnbFamilyEntry m j).shift) (0, 0, lane)).2.2 :=
  CosetEntryGeometry.middlePull_correct (mhnbFamilyGeometry_checked m j) lane

def checkMHNBFullAnchorRow (corner : Fin 40320) (source : CosetColumnSource 85) (anchor : Fin 244) : Bool :=
  source.checkPacked recordedCornerRankTable mhnbSharedCorners corner &&
    (source.anchor == mdmlmFullAnchors15.get anchor) && (mhnbSharedRadius source.entry == 15)

set_option maxHeartbeats 1000000 in
theorem checkMHNBFullAnchorRow_sound (m : Fin 2) {corner : Fin 40320} {source : CosetColumnSource 85}
    {anchor : Fin 244} (checked : checkMHNBFullAnchorRow corner source anchor = true) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits := by
  simp only [checkMHNBFullAnchorRow, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨packed, anchorEq⟩, radiusEq⟩ := checked
  have geometry : source.check (mhnbFamilyEntry m) corner = true := by
    apply CosetColumnSource.check_of_recorded (mhnbSharedCorners_correct m)
    simpa only [CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked] using packed
  have full : (mdmlmPhaseLayer15 source.anchor).1 = rawFullColumns :=
    anchorEq ▸ mdmlmFullAnchors15_full anchor
  intro g hc _
  exact CosetColumnSource.sound_full (entries := mhnbFamilyEntry m) (routes := mhnbSharedColumnRoute)
    (source := source) (radius := 15) (base := mhnbFamilyBase m) (mhnbFamilyEntry_checked m source.entry)
    (by simpa only [radiusEq] using mhnbFamilyEntry_fit m source.entry)
    (mhnbSharedColumnRoute_valid m source.entry) (fun c => (mdmlmPhaseLayer15_sound c).1) geometry full g hc

structure MHNBFullAnchorRowRecord where
  corner : Fin 40320
  source : CosetColumnSource 85
  anchor : Fin 244

/-- Pack the corner, entry, image, orbit, and checked anchor index in one word. -/
def MHNBFullAnchorRowRecord.decode (bits : Nat) : MHNBFullAnchorRowRecord :=
  let anchor := Fin.ofNat 244 (bits >>> 44)
  ⟨Fin.ofNat 40320 (bits &&& 65535),
    ⟨Fin.ofNat 85 ((bits >>> 16) &&& 127), Fin.ofNat 40320 ((bits >>> 23) &&& 65535),
      Fin.ofNat 16 (bits >>> 39), bits.testBit 43, mdmlmFullAnchors15.get anchor⟩, anchor⟩

def MHNBFullAnchorRowRecord.check (record : MHNBFullAnchorRowRecord) : Bool :=
  checkMHNBFullAnchorRow record.corner record.source record.anchor

def mhnbFullAnchorBatchCorners (records : List Nat) : List (Fin 40320) :=
  records.map fun bits => (MHNBFullAnchorRowRecord.decode bits).corner

def checkMHNBFullAnchorBatch (records : List Nat) : Bool :=
  records.all fun bits => (MHNBFullAnchorRowRecord.decode bits).check

theorem mhnbFullAnchorBatch_sound (m : Fin 2) {records : List Nat} {corner : Fin 40320}
    (checked : checkMHNBFullAnchorBatch records = true) (member : corner ∈ mhnbFullAnchorBatchCorners records) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits := by
  obtain ⟨bits, used, rfl⟩ := List.mem_map.mp member
  exact checkMHNBFullAnchorRow_sound m (List.all_eq_true.mp checked bits used)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
