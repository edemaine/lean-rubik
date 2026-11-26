module

public import Rubik.OddHTMKernelDepthSixADMPGJAxialRepresentativeData
public import Rubik.OddHTMKernelDepthSixADMPGJEntries
public import Rubik.OddHTMKernelDepthSixADMPGJRepairModel
public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMKernelCosetHoleChecks
public import Rubik.OddHTMKernelCosetRawLanePoint
public import Rubik.OddHTMRoutedMDMLMLayer14
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Cover ADMPGJ by entire columns and individual lane checks at the remaining columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate CosetBitmap

set_option maxRecDepth 8192

def depthSixADMPGJPrior (j : Fin 651) (c : Fin 40320) : RawMixedRow :=
  if depthSixADMPGJRadius j = 14 then mdmlmPhaseLayer14 c else mdmlmPhaseLayer13 c

theorem depthSixADMPGJPrior_sound (j : Fin 651) (c : Fin 40320) :
    (depthSixADMPGJPrior j c).Sound (depthSixADMPGJRadius j) c := by
  rcases depthSixADMPGJRadius_cases j with radius | radius
  · simpa only [depthSixADMPGJPrior, radius, ite_true] using mdmlmPhaseLayer14_sound c
  · simpa only [depthSixADMPGJPrior, radius, show (13 : Nat) ≠ 14 by decide, ite_false] using
      mdmlmPhaseLayer13_sound c

def depthSixADMPGJSharedColumns (j : Fin 651) (c : Fin 40320) : Nat := (depthSixADMPGJPrior j c).1

def depthSixADMPGJSharedLanes (j : Fin 651) (c : Fin 40320) : RawLanes :=
  let row := depthSixADMPGJPrior j c
  mergeRawColumns row.1 row.2

private theorem depthSixADMPGJSharedLanes_sound (j : Fin 651) (c : Fin 40320) :
    RawLaneSound (depthSixADMPGJRadius j) c (depthSixADMPGJSharedLanes j c) :=
  (depthSixADMPGJPrior_sound j c).1.merge_lanes (depthSixADMPGJPrior_sound j c).2

/-- A row stores its source geometry, gaps in the column cover, and word repairs. -/
structure ADMPGJRowPacket where
  sourceCount : Nat
  sourceBits : Nat
  columnCount : Nat
  holeCount : Nat
  holeBits : Nat
  repairCount : Nat
  repairBits : Nat

def ADMPGJRowPacket.source (packet : ADMPGJRowPacket) (i : Fin packet.sourceCount) : CosetColumnSource 651 :=
  let record := packet.sourceBits >>> (47 * i.val)
  ⟨Fin.ofNat 651 (record &&& 1023), Fin.ofNat 40320 ((record >>> 10) &&& 65535),
    Fin.ofNat 16 (record >>> 26), record.testBit 30, Fin.ofNat 40320 ((record >>> 31) &&& 65535)⟩

def ADMPGJRowPacket.columnSources (packet : ADMPGJRowPacket) : List (CosetColumnSource 651) :=
  ((List.finRange packet.sourceCount).filter fun i => i.val < packet.columnCount).map packet.source

def ADMPGJRowPacket.holes (packet : ADMPGJRowPacket) : List (CosetColumnHole packet.sourceCount) :=
  (List.range packet.holeCount).map fun index =>
    let record := packet.holeBits >>> (136 * index)
    let edge := Fin.ofNat 40320 (record &&& 65535)
    let sources := Vector.ofFn fun lane : Fin 12 =>
      let i := (record >>> (16 + 10 * lane.val)) &&& 1023
      if fits : 0 < i ∧ i - 1 < packet.sourceCount then some ⟨i - 1, fits.2⟩ else none
    ⟨edge, sources⟩

def ADMPGJRowPacket.repairs (packet : ADMPGJRowPacket) : List Nat :=
  (List.range packet.repairCount).map fun i => (packet.repairBits >>> (125 * i)) &&& (2 ^ 125 - 1)

def ADMPGJRowPacket.marks (packet : ADMPGJRowPacket) (i : Fin packet.sourceCount) (q : DensePhaseTwo) : Bool :=
  (packet.source i).laneMarkedAt depthSixADMPGJColumnShift depthSixADMPGJEntryMiddle depthSixADMPGJSharedLanes q

def admpgjFastColumnUnion : List (CosetColumnSource 651) → Nat
  | [] => 0
  | source :: rest =>
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (depthSixADMPGJColumnShift source.entry).applyFast
      (orbit.applyFast (depthSixADMPGJSharedColumns source.entry source.anchor)) ||| admpgjFastColumnUnion rest

private theorem admpgjFastColumnUnion_eq (sources : List (CosetColumnSource 651)) :
    admpgjFastColumnUnion sources = cosetColumnUnionAt depthSixADMPGJColumnShift depthSixADMPGJSharedColumns sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [admpgjFastColumnUnion, cosetColumnUnionAt, CosetColumnSource.pullFused, ih,
      RawColumnRoute.applyFast_eq (depthSixADMPGJColumnShift_valid _),
      RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _)]

def checkADMPGJRow (corner : Fin 40320) (packet : ADMPGJRowPacket) : Bool :=
  let geometry := (List.finRange packet.sourceCount).all fun i =>
    (packet.source i).checkPacked recordedCornerRankTable depthSixADMPGJEntryCorners corner
  let columns := admpgjFastColumnUnion packet.columnSources
  let covered := (columns ||| rawColumnHoleMask (packet.holes.map CosetColumnHole.edge)) == rawFullColumns
  let repairs := checkADMPGJRepairRow corner packet.repairs
  let lanes := checkCosetColumnHoles (depthSixADMPGJRepairBits corner packet.repairs) packet.marks corner packet.holes
  geometry && covered && repairs && lanes

set_option maxHeartbeats 1000000 in
theorem checkADMPGJRow_sound {corner : Fin 40320} {packet : ADMPGJRowPacket}
    (checked : checkADMPGJRow corner packet = true) :
    CosetRowSound depthSixADMPGJPosition 20 corner physicalBits := by
  simp only [checkADMPGJRow, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨geometry, covered⟩, repairs⟩, lanes⟩ := checked
  have checkedSource (i : Fin packet.sourceCount) : (packet.source i).check depthSixADMPGJEntry corner = true := by
    apply CosetColumnSource.check_of_recorded depthSixADMPGJEntryCorners_correct
    simpa only [CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked] using
      List.all_eq_true.mp geometry i (List.mem_finRange i)
  have checkedColumns : packet.columnSources.all (fun s => s.check depthSixADMPGJEntry corner) = true := by
    apply List.all_eq_true.mpr
    intro source member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact checkedSource i
  have columnCover := cosetColumnUnionAt_sound depthSixADMPGJEntry_checked depthSixADMPGJEntry_fit
    depthSixADMPGJColumnShift_valid
    (fun j c => (depthSixADMPGJPrior_sound j c).1) checkedColumns
  apply RawCosetColumnSound.with_checked_holes (marks := packet.marks) (holes := packet.holes) columnCover
    (depthSixADMPGJRepairBits_sound repairs) ?_ ?_ lanes
  · intro i g hc hit
    let j := (packet.source i).entry
    exact CosetColumnSource.laneMarkedAt_sound
      (entries := depthSixADMPGJEntry) (base := depthSixADMPGJPosition)
      (radius := depthSixADMPGJRadius j) (routes := depthSixADMPGJColumnShift)
      (prior := depthSixADMPGJSharedLanes) (middle := depthSixADMPGJEntryMiddle)
      (source := packet.source i) ((depthSixADMPGJEntry j).hit (depthSixADMPGJEntry_checked j))
      (depthSixADMPGJEntry_fit j) (depthSixADMPGJColumnShift_valid j) (depthSixADMPGJEntryMiddle_correct j)
      (depthSixADMPGJSharedLanes_sound j) (checkedSource i) g hc hit
  · have same : depthSixADMPGJSharedColumns = (fun j c => (depthSixADMPGJPrior j c).1) := rfl
    rw [← same, ← admpgjFastColumnUnion_eq]
    exact beq_iff_eq.mp covered

def admpgjRepresentativeSlot (b : Fin 336) (i : Fin 16) : Fin 5376 :=
  ⟨16 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩

abbrev ADMPGJColumnBlock := Vector ADMPGJRowPacket 16

def checkADMPGJColumnBlock (b : Fin 336) (block : ADMPGJColumnBlock) : Bool :=
  (List.finRange 16).all fun i =>
    checkADMPGJRow (depthSixADMPGJRepresentativeRank (admpgjRepresentativeSlot b i)) block[i.val]

theorem depthSixADMPGJ_representative_rows_of_column_blocks (blocks : Fin 336 → ADMPGJColumnBlock)
    (checked : ∀ b, checkADMPGJColumnBlock b (blocks b) = true) (r : Fin 5376) :
    CosetRowSound depthSixADMPGJPosition 20 (depthSixADMPGJRepresentativeRank r) physicalBits := by
  let b : Fin 336 := ⟨r.val / 16, by have := r.isLt; omega⟩
  let i : Fin 16 := ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩
  have eq : admpgjRepresentativeSlot b i = r := Fin.ext (Nat.div_add_mod _ _)
  have row := List.all_eq_true.mp (checked b) i (List.mem_finRange i)
  have sound := checkADMPGJRow_sound row
  rw [← eq]
  exact sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
