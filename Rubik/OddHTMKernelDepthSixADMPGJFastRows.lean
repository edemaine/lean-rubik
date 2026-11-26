module

public import Rubik.OddHTMKernelDepthSixADMPGJColumnRows
public import Rubik.OddHTMKernelCosetMixedLanePoint
public import Rubik.OddHTMKernelFastRepairLanes

/-! Use the verified parity table when checking sparse ADMPGJ lane hints. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo WordCertificate CosetBitmap

def pairedOfLegacyFast (q : DensePhaseTwo) : Coordinates :=
  (q.1, ⟨q.2.1.val / 2, by have := q.2.1.isLt; omega⟩, pairedMiddleFromRank q)

private theorem pairedOfLegacyFast_eq (q : DensePhaseTwo) : pairedOfLegacyFast q = pairedOfLegacy q := by
  simp only [pairedOfLegacyFast, pairedMiddleFromRank_eq, pairedOfLegacy]

def fastADMPGJRepairBits (c : Fin 40320) (records : List Nat) : Nat :=
  rowBits c (records.map fun record => pairedOfLegacyFast (decodePackedCosetRepairWord c record).position)

private theorem fastADMPGJRepairBits_eq (c : Fin 40320) (records : List Nat) :
    fastADMPGJRepairBits c records = depthSixADMPGJRepairBits c records := by
  simp only [fastADMPGJRepairBits, pairedOfLegacyFast_eq, depthSixADMPGJRepairBits,
    CosetSolutionWord.rows, List.map_map, Function.comp_def]

def ADMPGJRowPacket.marksFast (packet : ADMPGJRowPacket) (i : Fin packet.sourceCount)
    (q : DensePhaseTwo) : Bool :=
  let source := packet.source i
  let lane := depthSixADMPGJEntryMiddle source.entry (pairedMiddleFromRank q)
  let image := orbitMiddlePull source.axis source.invert lane
  let edge := routeIndex (depthSixADMPGJColumnShift source.entry).stages q.2.1.val
  let address := routeIndex (phaseRawOrbitRoute source.axis source.invert).stages edge
  let row := depthSixADMPGJPrior source.entry source.anchor
  (row.2.get image).testBit address || row.1.testBit address

private theorem ADMPGJRowPacket.marksFast_eq (packet : ADMPGJRowPacket)
    (i : Fin packet.sourceCount) (q : DensePhaseTwo) : packet.marksFast i q = packet.marks i q := by
  have shared : depthSixADMPGJSharedLanes =
      (fun j c => mergeRawColumns (depthSixADMPGJPrior j c).1 (depthSixADMPGJPrior j c).2) := rfl
  unfold ADMPGJRowPacket.marks
  rw [shared, ← (packet.source i).laneMarkedMixedAt_eq depthSixADMPGJColumnShift
    depthSixADMPGJEntryMiddle depthSixADMPGJPrior q]
  simp only [ADMPGJRowPacket.marksFast, pairedMiddleFromRank_eq, CosetColumnSource.laneMarkedMixedAt]

def checkADMPGJHoleFast (corner : Fin 40320) (packet : ADMPGJRowPacket) (bits : Nat)
    (hole : CosetColumnHole packet.sourceCount) (lane : Fin 12) : Bool :=
  let point := (corner, hole.edge, lane)
  let q := pairedOfLegacyFast point
  bits.testBit (bitIndex q.2.1 q.2.2) || (hole.sources[lane.val]).any fun i => packet.marksFast i point

private theorem checkADMPGJHoleFast_eq (corner : Fin 40320) (packet : ADMPGJRowPacket) (bits : Nat)
    (hole : CosetColumnHole packet.sourceCount) (lane : Fin 12) :
    checkADMPGJHoleFast corner packet bits hole lane = checkCosetColumnHoleAt bits packet.marks corner hole lane := by
  simp only [checkADMPGJHoleFast, checkCosetColumnHoleAt, pairedOfLegacyFast_eq, ADMPGJRowPacket.marksFast_eq]

def checkADMPGJRowFast (corner : Fin 40320) (packet : ADMPGJRowPacket) : Bool :=
  let geometry := (List.finRange packet.sourceCount).all fun i =>
    (packet.source i).checkPacked recordedCornerRankTable depthSixADMPGJEntryCorners corner
  let columns := admpgjFastColumnUnion packet.columnSources
  let covered := (columns ||| rawColumnHoleMask (packet.holes.map CosetColumnHole.edge)) == rawFullColumns
  let repairs := checkADMPGJRepairRow corner packet.repairs
  let bits := fastADMPGJRepairBits corner packet.repairs
  let lanes := packet.holes.all fun hole => (List.finRange 12).all (checkADMPGJHoleFast corner packet bits hole)
  geometry && covered && repairs && lanes

theorem checkADMPGJRowFast_eq (corner : Fin 40320) (packet : ADMPGJRowPacket) :
    checkADMPGJRowFast corner packet = checkADMPGJRow corner packet := by
  have each (hole : CosetColumnHole packet.sourceCount) :
      checkADMPGJHoleFast corner packet (depthSixADMPGJRepairBits corner packet.repairs) hole =
        checkCosetColumnHoleAt (depthSixADMPGJRepairBits corner packet.repairs) packet.marks corner hole :=
    funext (checkADMPGJHoleFast_eq corner packet _ hole)
  simp only [checkADMPGJRowFast, checkADMPGJRow, fastADMPGJRepairBits_eq, checkCosetColumnHoles, each]

def checkADMPGJColumnBlockFast (b : Fin 336) (block : ADMPGJColumnBlock) : Bool :=
  (List.finRange 16).all fun i =>
    checkADMPGJRowFast (depthSixADMPGJRepresentativeRank (admpgjRepresentativeSlot b i)) block[i.val]

theorem checkADMPGJColumnBlockFast_eq (b : Fin 336) (block : ADMPGJColumnBlock) :
    checkADMPGJColumnBlockFast b block = checkADMPGJColumnBlock b block := by
  simp only [checkADMPGJColumnBlockFast, checkADMPGJColumnBlock, checkADMPGJRowFast_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
